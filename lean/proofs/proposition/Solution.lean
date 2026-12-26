import Target

open SimpleGraph

private lemma mod_succ_eq_iff {m a b : ℕ} (ha : a < m) (hb : b < m) :
    (a + 1) % m = b ↔ (a + 1 = b ∨ (a + 1 = m ∧ b = 0)) := by
  by_cases h : a + 1 < m
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : a + 1 = m := by omega
    rw [this, Nat.mod_self]; omega

private lemma two_lt_edist_of_no_short_path {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (hn2 : ∀ w, ¬ (G.Adj u w ∧ G.Adj w v)) :
    (2 : ℕ∞) < G.edist u v := by
  by_contra h
  push Not at h
  have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  rw [← hp] at h
  have hlen : p.length ≤ 2 := by exact_mod_cast h
  cases p with
  | nil => exact hne rfl
  | cons hadj1 p1 =>
    cases p1 with
    | nil => exact hnadj hadj1
    | cons hadj2 p2 =>
      cases p2 with
      | nil => exact hn2 _ ⟨hadj1, hadj2⟩
      | cons _ p3 =>
        simp [Walk.length] at hlen

private lemma walk_induce_length {V : Type*} {G : SimpleGraph V} {s : Set V}
    {u v : V} (p : G.Walk u v) (hp : ∀ w ∈ p.support, w ∈ s) :
    (p.induce s hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [Walk.induce, Walk.length_cons]
    exact congrArg Nat.succ (ih _)

private lemma induce_edist_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) (u v : {x : V // G.connectedComponentMk x = C}) :
    (G.induce {x : V | G.connectedComponentMk x = C}).edist u v = G.edist u.1 v.1 := by
  apply le_antisymm
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    refine sInf_le ⟨p.induce {x : V | G.connectedComponentMk x = C} (fun w hw => ?_), ?_⟩
    · have hr : G.Reachable u.1 w := (p.takeUntil w hw).reachable
      exact (ConnectedComponent.eq.mpr hr.symm).trans u.2
    · exact congrArg Nat.cast (walk_induce_length p _)
  · rw [SimpleGraph.edist_eq_sInf, SimpleGraph.edist_eq_sInf]
    apply le_sInf
    rintro d ⟨p, rfl⟩
    exact sInf_le ⟨p.map (Embedding.induce _).toHom, congrArg Nat.cast (Walk.length_map _ _)⟩

private lemma degree_induce_component {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.ConnectedComponent)
    [Fintype {x : V // G.connectedComponentMk x = C}]
    (u : {x : V // G.connectedComponentMk x = C})
    [Fintype ((G.induce {x : V | G.connectedComponentMk x = C}).neighborSet u)] :
    (G.induce {x : V | G.connectedComponentMk x = C}).degree u = G.degree u.1 := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro w1 _ w2 _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    have hC : G.connectedComponentMk w = C :=
      (ConnectedComponent.eq.mpr hw.reachable.symm).trans u.2
    exact ⟨⟨w, hC⟩, by rw [mem_neighborFinset]; exact hw, rfl⟩

private lemma connected_induce_component {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (C : G.ConnectedComponent) :
    (G.induce {x : V | G.connectedComponentMk x = C}).Connected := by
  have hne : Nonempty {x : V // G.connectedComponentMk x = C} := by
    obtain ⟨x, rfl⟩ := C.exists_rep
    exact ⟨⟨x, rfl⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) hne
  have hr : G.Reachable u.1 v.1 := ConnectedComponent.eq.mp (u.2.trans v.2.symm)
  obtain ⟨p⟩ := hr
  refine ⟨p.induce {x : V | G.connectedComponentMk x = C} (fun w hw => ?_)⟩
  have hrw : G.Reachable u.1 w := (p.takeUntil w hw).reachable
  exact (ConnectedComponent.eq.mpr hrw.symm).trans u.2


private lemma one_lt_edist_of_not_adj {V : Type*} (G : SimpleGraph V) {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    (1 : ℕ∞) < G.edist u v := by
  by_contra h
  push Not at h
  have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  rw [← hp] at h
  have hlen : p.length ≤ 1 := by exact_mod_cast h
  cases p with
  | nil => exact hne rfl
  | cons hadj1 p1 =>
    cases p1 with
    | nil => exact hnadj hadj1
    | cons _ _ => simp [Walk.length] at hlen

private lemma color_of_card_le_five {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hcard : Fintype.card V ≤ 5) :
    ∃ c : V → Fin 4, ∀ u v, u ≠ v → c u = c v →
      (if c u = 0 then (1 : ℕ∞) else if c u = 3 then 4 else 2) < G.edist u v := by
  by_cases h4 : Fintype.card V ≤ 4
  · let e := Fintype.equivFin V
    refine ⟨fun v => ⟨(e v).1, lt_of_lt_of_le (e v).2 h4⟩, fun u v hne hceq => ?_⟩
    exfalso
    apply hne
    apply e.injective
    ext
    have hv : (⟨(e u).1, lt_of_lt_of_le (e u).2 h4⟩ : Fin 4).val =
        (⟨(e v).1, lt_of_lt_of_le (e v).2 h4⟩ : Fin 4).val := congrArg Fin.val hceq
    exact hv
  · have h5 : Fintype.card V = 5 := by omega
    have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v0⟩ := hneV
    have hlt_univ : (insert v0 (G.neighborFinset v0)).card < (Finset.univ : Finset V).card := by
      have h1 := Finset.card_insert_le v0 (G.neighborFinset v0)
      have h2 := hdeg3 v0
      rw [SimpleGraph.degree] at h2
      rw [Finset.card_univ, h5]
      omega
    obtain ⟨v1, _, hv1_nmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hv10 : v1 ≠ v0 := fun h => hv1_nmem (h.symm ▸ Finset.mem_insert_self v0 _)
    have hnad01 : ¬ G.Adj v0 v1 := fun h =>
      hv1_nmem (Finset.mem_insert_of_mem ((mem_neighborFinset G v0 v1).mpr h))
    let rest := {x : V // x ≠ v0 ∧ x ≠ v1}
    have hcard_rest : Fintype.card rest = 3 := by
      have hsub : (Finset.univ.filter (fun x : V => x ≠ v0 ∧ x ≠ v1)) =
          (Finset.univ : Finset V) \ ({v0, v1} : Finset V) := by
        ext x; simp
      have hcr : Fintype.card rest = (Finset.univ.filter (fun x : V => x ≠ v0 ∧ x ≠ v1)).card :=
        Fintype.card_subtype _
      rw [hcr, hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h5,
        Finset.card_pair hv10.symm]
    let er : rest ≃ Fin 3 := (Fintype.equivFin rest).trans (finCongr hcard_rest)
    let c : V → Fin 4 := fun x =>
      if h : x ≠ v0 ∧ x ≠ v1 then ⟨(er ⟨x, h⟩).val + 1, by omega⟩ else 0
    refine ⟨c, fun u v huv hceq => ?_⟩
    by_cases hu : u ≠ v0 ∧ u ≠ v1
    · by_cases hv : v ≠ v0 ∧ v ≠ v1
      · exfalso
        have hcu : c u = ⟨(er ⟨u, hu⟩).val + 1, by omega⟩ := by simp [c, hu]
        have hcv : c v = ⟨(er ⟨v, hv⟩).val + 1, by omega⟩ := by simp [c, hv]
        rw [hcu, hcv] at hceq
        have hval : (er ⟨u, hu⟩).val = (er ⟨v, hv⟩).val := by
          have := congrArg Fin.val hceq; dsimp at this; omega
        have heq : (⟨u, hu⟩ : rest) = ⟨v, hv⟩ := er.injective (Fin.ext hval)
        exact huv (congrArg Subtype.val heq)
      · exfalso
        have hcu : c u = ⟨(er ⟨u, hu⟩).val + 1, by omega⟩ := by simp [c, hu]
        have hcv : c v = 0 := by simp [c, hv]
        rw [hcu, hcv] at hceq
        have := congrArg Fin.val hceq; dsimp at this; omega
    · by_cases hv : v ≠ v0 ∧ v ≠ v1
      · exfalso
        have hcu : c u = 0 := by simp [c, hu]
        have hcv : c v = ⟨(er ⟨v, hv⟩).val + 1, by omega⟩ := by simp [c, hv]
        rw [hcu, hcv] at hceq
        have := congrArg Fin.val hceq; dsimp at this; omega
      · have hcu : c u = 0 := by simp [c, hu]
        rw [hcu]
        simp only [↓reduceIte]
        have hu' : u = v0 ∨ u = v1 := by tauto
        have hv' : v = v0 ∨ v = v1 := by tauto
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
        · exact absurd rfl huv
        · exact one_lt_edist_of_not_adj G hv10.symm hnad01
        · rw [SimpleGraph.edist_comm]; exact one_lt_edist_of_not_adj G hv10.symm hnad01
        · exact absurd rfl huv

private lemma all_mem_of_closed_adj {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (S : Finset V) (hne : S.Nonempty) (hclosed : ∀ u ∈ S, ∀ w, G.Adj u w → w ∈ S) :
    ∀ v : V, v ∈ S := by
  obtain ⟨u0, hu0⟩ := hne
  intro v
  obtain ⟨p⟩ := hconn u0 v
  have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ S → b ∈ S := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hclosed _ ha _ hadj)
  exact hwalk p hu0

private lemma neighborFinset_eq_pair_of_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (hdeg : G.degree v ≤ 2) (hab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    G.neighborFinset v = {a, b} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Finset V).card = 2 := Finset.card_pair hab
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hdeg)).symm

private lemma neighborFinset_eq_triple_of_deg_eq_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v a b c : V}
    (hdeg : G.degree v = 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact le_of_eq hdeg)).symm

private lemma deg_le_two_of_other_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    {v u w : V} (hv : G.degree v = 3) (hu : G.Adj v u) (hw : G.Adj v w)
    (hu3 : G.degree u = 3) (hne : w ≠ u) : G.degree w ≤ 2 := by
  have hw3 : G.degree w ≠ 3 := by
    intro hw3
    have hsub : ({u, w} : Finset V) ⊆ (G.neighborFinset v).filter (fun x => G.degree x = 3) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter, mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact ⟨hu, hu3⟩
      · exact ⟨hw, hw3⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne.symm] at hc
    have hle := hsat1 v hv
    omega
  have := hdeg3 w
  omega

private lemma card_le_four_of_diamond {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    {u v y1 y2 : V} (huv : G.Adj u v) (hu3 : G.degree u = 3) (hv3 : G.degree v = 3)
    (hy12 : y1 ≠ y2) (huy1 : G.Adj u y1) (hvy1 : G.Adj v y1)
    (huy2 : G.Adj u y2) (hvy2 : G.Adj v y2) : Fintype.card V ≤ 4 := by
  have hvy1_ne : y1 ≠ v := fun h => G.ne_of_adj hvy1 h.symm
  have hvy2_ne : y2 ≠ v := fun h => G.ne_of_adj hvy2 h.symm
  have huy1_ne : y1 ≠ u := fun h => G.ne_of_adj huy1 h.symm
  have huy2_ne : y2 ≠ u := fun h => G.ne_of_adj huy2 h.symm
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hnu : G.neighborFinset u = {v, y1, y2} :=
    neighborFinset_eq_triple_of_deg_eq_three G hu3 hvy1_ne.symm hvy2_ne.symm hy12 huv huy1 huy2
  have hnv : G.neighborFinset v = {u, y1, y2} :=
    neighborFinset_eq_triple_of_deg_eq_three G hv3 huy1_ne.symm huy2_ne.symm hy12 huv.symm hvy1 hvy2
  have hdy1 : G.degree y1 ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv huy1 hv3 hvy1_ne
  have hdy2 : G.degree y2 ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv huy2 hv3 hvy2_ne
  have hny1 : G.neighborFinset y1 = {u, v} :=
    neighborFinset_eq_pair_of_deg_le_two G hdy1 huv_ne huy1.symm hvy1.symm
  have hny2 : G.neighborFinset y2 = {u, v} :=
    neighborFinset_eq_pair_of_deg_le_two G hdy2 huv_ne huy2.symm hvy2.symm
  let S : Finset V := {u, v, y1, y2}
  have hall : ∀ x : V, x ∈ S := all_mem_of_closed_adj G hconn S ⟨u, by simp [S]⟩ (by
    intro x hx w hxw
    have hwm : w ∈ G.neighborFinset x := (mem_neighborFinset G x w).mpr hxw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · rw [hnu] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto
    · rw [hnv] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto
    · rw [hny1] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto
    · rw [hny2] at hwm; simp only [Finset.mem_insert, Finset.mem_singleton] at hwm; tauto)
  have hsub : (Finset.univ : Finset V) ⊆ S := fun x _ => hall x
  have hc := Finset.card_le_card hsub
  rw [Finset.card_univ] at hc
  have hS4 : S.card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
    simp
  exact le_trans hc hS4


private lemma color_barbell {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (htri : ∀ v, G.degree v = 3 → ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)
    {u v : V} (huv : G.Adj u v) (hu3 : G.degree u = 3) (hv3 : G.degree v = 3)
    (hnoc : ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)) :
    ∃ c : V → Fin 4, ∀ p q, p ≠ q → c p = c q →
      (if c p = 0 then (1 : ℕ∞) else if c p = 3 then 4 else 2) < G.edist p q := by
  obtain ⟨x, y, hux, hxy, hyu⟩ := htri u hu3
  obtain ⟨a, b, hva, hab, hbv⟩ := htri v hv3
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hxv : x ≠ v := fun h => hnoc y ⟨hyu.symm, h ▸ hxy⟩
  have hyv : y ≠ v := fun h => hnoc x ⟨hux, h ▸ hxy.symm⟩
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have huy_ne : u ≠ y := G.ne_of_adj hyu.symm
  have hau : a ≠ u := fun h => hnoc b ⟨h ▸ hab, hbv.symm⟩
  have hbu : b ≠ u := fun h => hnoc a ⟨h ▸ hab.symm, hva⟩
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hva_ne : v ≠ a := G.ne_of_adj hva
  have hvb_ne : v ≠ b := G.ne_of_adj hbv.symm
  have hnu : G.neighborFinset u = {v, x, y} :=
    neighborFinset_eq_triple_of_deg_eq_three G hu3 hxv.symm hyv.symm hxy_ne huv hux hyu.symm
  have hnv : G.neighborFinset v = {u, a, b} :=
    neighborFinset_eq_triple_of_deg_eq_three G hv3 hau.symm hbu.symm hab_ne huv.symm hva hbv.symm
  have hdx : G.degree x ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv hux hv3 hxv
  have hdy : G.degree y ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hu3 huv hyu.symm hv3 hyv
  have hda : G.degree a ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 huv.symm hva hu3 hau
  have hdb : G.degree b ≤ 2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 huv.symm hbv.symm hu3 hbu
  have hnx : G.neighborFinset x = {u, y} :=
    neighborFinset_eq_pair_of_deg_le_two G hdx huy_ne hux.symm hxy
  have hny : G.neighborFinset y = {u, x} :=
    neighborFinset_eq_pair_of_deg_le_two G hdy hux_ne hyu hxy.symm
  have hna : G.neighborFinset a = {v, b} :=
    neighborFinset_eq_pair_of_deg_le_two G hda hvb_ne hva.symm hab
  have hnb : G.neighborFinset b = {v, a} :=
    neighborFinset_eq_pair_of_deg_le_two G hdb hva_ne hbv hab.symm
  have hxa : x ≠ a := fun h => hnoc x ⟨hux, h ▸ hva⟩
  have hxb : x ≠ b := fun h => hnoc x ⟨hux, h ▸ hbv.symm⟩
  have hya : y ≠ a := fun h => hnoc y ⟨hyu.symm, h ▸ hva⟩
  have hyb : y ≠ b := fun h => hnoc y ⟨hyu.symm, h ▸ hbv.symm⟩
  let S : Finset V := {u, x, y, v, a, b}
  have hall : ∀ w : V, w ∈ S := all_mem_of_closed_adj G hconn S ⟨u, by simp [S]⟩ (by
    intro w hw z hwz
    have hzm : z ∈ G.neighborFinset w := (mem_neighborFinset G w z).mpr hwz
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hnu] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hnx] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hny] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hnv] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hna] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto
    · rw [hnb] at hzm; simp only [Finset.mem_insert, Finset.mem_singleton] at hzm; tauto)
  let c : V → Fin 4 := fun w =>
    if w = x then 0
    else if w = y then 1
    else if w = u then 2
    else if w = v then 3
    else if w = a then 0
    else 1
  refine ⟨c, fun p q hpq hceq => ?_⟩
  have hpm : p ∈ S := hall p
  have hqm : q ∈ S := hall q
  have hnb_mem : ∀ w z, G.Adj w z ↔ z ∈ G.neighborFinset w := fun w z => (mem_neighborFinset G w z).symm
  have h_xa_dist : (1 : ℕ∞) < G.edist x a := by
    refine one_lt_edist_of_not_adj G hxa ?_
    rw [hnb_mem, hnx]; simp [hau, hya.symm]
  have h_yb_dist : (2 : ℕ∞) < G.edist y b := by
    refine two_lt_edist_of_no_short_path G hyb ?_ ?_
    · rw [hnb_mem, hny]; simp [hbu, hxb.symm]
    · rintro w ⟨h1, h2⟩
      rw [hnb_mem, hny] at h1
      rw [hnb_mem] at h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl
      · rw [hnu] at h2; simp [hvb_ne.symm, hxb.symm, hyb.symm] at h2
      · rw [hnx] at h2; simp [hbu, hyb.symm] at h2
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hpm hqm
  rcases hpm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hqm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [c, hux_ne, huy_ne, hau, hbu, huv_ne.symm, hxv.symm, hyv.symm, hxy_ne.symm,
      hab_ne.symm, hva_ne.symm, hvb_ne.symm, hxa.symm, hxb.symm, hya.symm,
      hyb.symm, ↓reduceIte] at hceq ⊢
  all_goals first | exact absurd rfl hpq | exact absurd hceq (by decide) | exact h_xa_dist | exact h_yb_dist | (rw [SimpleGraph.edist_comm]; exact h_xa_dist) | (rw [SimpleGraph.edist_comm]; exact h_yb_dist)

private lemma connected_deg_le_two_path_or_cycle {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    (hdeg : ∀ w : W, H.degree w ≤ 2) :
    (∃ e : Fin (Fintype.card W) ≃ W,
      ∀ i j : Fin (Fintype.card W),
        H.Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∨
    (∃ (_hm : 3 ≤ Fintype.card W) (e : Fin (Fintype.card W) ≃ W),
      ∀ i j : Fin (Fintype.card W),
        H.Adj (e i) (e j) ↔
          (i.val + 1) % Fintype.card W = j.val ∨ (j.val + 1) % Fintype.card W = i.val) := by
  let IsPath (L : List W) : Prop :=
    L ≠ [] ∧ L.Nodup ∧ ∀ i (hi : i + 1 < L.length), H.Adj (L[i]'(by omega)) (L[i + 1]'hi)
  have hP : ∃ k, ∃ L : List W, L.length = k ∧ IsPath L := by
    obtain ⟨w⟩ := hconn.nonempty
    exact ⟨1, [w], rfl, by simp, by simp, fun i hi => by simp at hi⟩
  have hB : ∀ k, (∃ L : List W, L.length = k ∧ IsPath L) → k ≤ Fintype.card W := by
    rintro k ⟨L, rfl, _, hnd, _⟩
    simpa [List.toFinset_card_of_nodup hnd] using Finset.card_le_univ L.toFinset
  classical
  let P : ℕ → Prop := fun k => ∃ L : List W, L.length = k ∧ IsPath L
  let m := Nat.findGreatest P (Fintype.card W)
  have hm_spec : P m := by
    obtain ⟨k0, hk0⟩ := hP
    exact Nat.findGreatest_spec (hB k0 hk0) hk0
  have hm_max : ∀ k, P k → k ≤ m := fun k hk => Nat.le_findGreatest (hB k hk) hk
  obtain ⟨L, hLlen, hLne, hLnd, hL_adj_consec⟩ := hm_spec
  have hLpos : 0 < L.length := List.length_pos_of_ne_nil hLne
  have hL_internal_nb : ∀ i (hi0 : 0 < i) (hi1 : i + 1 < L.length) (w : W),
      H.Adj (L[i]'(by omega)) w → w = L[i - 1]'(by omega) ∨ w = L[i + 1]'hi1 := by
    intro i hi0 hi1 w hw
    have h1 : H.Adj (L[i]'(by omega)) (L[i - 1]'(by omega)) := by
      have := hL_adj_consec (i - 1) (by omega)
      have heq : i - 1 + 1 = i := by omega
      simpa [heq] using this.symm
    have h2 : H.Adj (L[i]'(by omega)) (L[i + 1]'hi1) := hL_adj_consec i hi1
    have hne12 : L[i - 1]'(by omega) ≠ L[i + 1]'hi1 := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hLnd).mp heq
      omega
    have hsub : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W) ⊆
        H.neighborFinset (L[i]'(by omega)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    have hcard_eq : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W).card =
        (H.neighborFinset (L[i]'(by omega))).card := by
      have hc2 : ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W).card = 2 :=
        Finset.card_pair hne12
      have hle : (H.neighborFinset (L[i]'(by omega))).card ≤ 2 := hdeg _
      have hge : 2 ≤ (H.neighborFinset (L[i]'(by omega))).card := by
        rw [← hc2]; exact Finset.card_le_card hsub
      omega
    have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    have hwm : w ∈ ({L[i - 1]'(by omega), L[i + 1]'hi1} : Finset W) := by
      rw [heq_set, mem_neighborFinset]; exact hw
    simpa using hwm
  have hL_closed : ∀ u ∈ L, ∀ w, H.Adj u w → w ∈ L := by
    intro u hu w hw
    by_contra hwn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    by_cases hi0 : i = 0
    · subst hi0
      have hP' : P (L.length + 1) := by
        refine ⟨w :: L, by simp, by simp, List.nodup_cons.mpr ⟨hwn, hLnd⟩, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using hw.symm
        | succ j' =>
          simp only [List.length_cons] at hj
          simpa using hL_adj_consec j' (by omega)
      have := hm_max (L.length + 1) hP'
      omega
    · by_cases hi1 : i + 1 = L.length
      · have hP' : P (L.length + 1) := by
          refine ⟨L ++ [w], by simp, by simp, ?_, ?_⟩
          · rw [List.nodup_append]
            exact ⟨hLnd, List.nodup_singleton w, fun x hx y hy => by
              simp only [List.mem_singleton] at hy; subst hy; exact fun h => hwn (h ▸ hx)⟩
          · intro j hj
            simp only [List.length_append, List.length_singleton] at hj
            by_cases hj1 : j + 1 < L.length
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hj1]
              exact hL_adj_consec j hj1
            · have hjeq : j = i := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hidx : j + 1 - L.length = 0 := by omega
              simp only [hidx, List.getElem_singleton]
              convert hw using 2
        have := hm_max (L.length + 1) hP'
        omega
      · rcases hL_internal_nb i (by omega) (by omega) w hw with rfl | rfl
        · exact hwn (List.getElem_mem _)
        · exact hwn (List.getElem_mem _)
  have hL_all : ∀ w : W, w ∈ L := by
    intro w
    obtain ⟨p⟩ := hconn (L[0]'hLpos) w
    have : ∀ {a b : W} (q : H.Walk a b), a ∈ L → b ∈ L := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => intro ha; exact ih (hL_closed _ ha _ hadj)
    exact this p (List.getElem_mem hLpos)
  have hm_eq : L.length = Fintype.card W := by
    have hset : L.toFinset = Finset.univ := by
      ext w; simp [hL_all w]
    rw [← Finset.card_univ, ← hset, List.toFinset_card_of_nodup hLnd]
  let e : Fin (Fintype.card W) ≃ W :=
    { toFun := fun i => L[i.val]'(by omega)
      invFun := fun w => ⟨L.idxOf w, by rw [← hm_eq]; exact List.idxOf_lt_length_of_mem (hL_all w)⟩
      left_inv := fun i => by
        ext; simp [List.Nodup.idxOf_getElem hLnd]
      right_inv := fun w => by
        simp [List.getElem_idxOf (List.idxOf_lt_length_of_mem (hL_all w))] }
  have he_apply : ∀ i : Fin (Fintype.card W), e i = L[i.val]'(by omega) := fun _ => rfl
  by_cases hcyc : 3 ≤ Fintype.card W ∧ H.Adj (e ⟨0, by omega⟩) (e ⟨Fintype.card W - 1, by omega⟩)
  · right
    refine ⟨hcyc.1, e, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne_ij : i ≠ j := fun h => H.ne_of_adj hadj (congrArg e h)
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · left; rw [hi0, hj1]; exact Nat.mod_eq_of_lt (by omega)
        · by_cases hjm : j.val = Fintype.card W - 1
          · right; rw [hjm]; have : Fintype.card W - 1 + 1 = Fintype.card W := by omega
            simp [this, hi0]
          · exfalso
            have hj0 : j.val ≠ 0 := fun h => hne_ij (Fin.ext (hi0.trans h.symm))
            have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
            rcases this with h | h
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      · by_cases him : i.val + 1 = L.length
        · by_cases hj0 : j.val = 0
          · left; have : i.val + 1 = Fintype.card W := by omega
            simp [this, hj0]
          · by_cases hjm : j.val + 1 = i.val
            · right; rw [Nat.mod_eq_of_lt (by omega)]; exact hjm
            · exfalso
              have hj_ne : j.val ≠ i.val := fun h => hne_ij (Fin.ext h.symm)
              have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
              rcases this with h | h
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        · have := hL_internal_nb i.val (by omega) (by omega) (e j) hadj
          rcases this with h | h
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h
            right; rw [Nat.mod_eq_of_lt (by omega)]; omega
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h
            left; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · by_cases hi : i.val + 1 = Fintype.card W
        · have hj0 : j.val = 0 := by simpa [hi] using h.symm
          have hi' : i = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hj0)
          convert hcyc.2.symm using 2
        · have hj : j.val = i.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          rw [he_apply, he_apply]
          have := hL_adj_consec i.val (by omega)
          convert this using 2
      · by_cases hj : j.val + 1 = Fintype.card W
        · have hi0 : i.val = 0 := by simpa [hj] using h.symm
          have hj' : j = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hi0)
          exact (congrArg (fun a => H.Adj (e a) (e j)) hi').mpr
            ((congrArg (fun b => H.Adj (e ⟨0, by omega⟩) (e b)) hj').mpr hcyc.2)
        · have hi : i.val = j.val + 1 := by
            rw [Nat.mod_eq_of_lt (by omega)] at h; exact h.symm
          rw [he_apply, he_apply]
          have := (hL_adj_consec j.val (by omega)).symm
          convert this using 2
  · left
    refine ⟨e, fun i j => ?_⟩
    constructor
    · intro hadj
      have hne_ij : i ≠ j := fun h => H.ne_of_adj hadj (congrArg e h)
      by_cases hi0 : i.val = 0
      · by_cases hj1 : j.val = 1
        · left; omega
        · exfalso
          have hj0 : j.val ≠ 0 := fun h => hne_ij (Fin.ext (hi0.trans h.symm))
          by_cases hjm : j.val + 1 = L.length
          · apply hcyc
            refine ⟨by omega, ?_⟩
            have hi' : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hi0)
            have hj' : j = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
            rwa [← hi', ← hj']
          · have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
            rcases this with h | h
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
            · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
      · by_cases him : i.val + 1 = L.length
        · by_cases hjm : j.val + 1 = i.val
          · right; exact hjm
          · exfalso
            have hj_ne : j.val ≠ i.val := fun h => hne_ij (Fin.ext h.symm)
            by_cases hj0 : j.val = 0
            · apply hcyc
              refine ⟨by omega, ?_⟩
              have hj' : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; exact hj0)
              have hi' : i = ⟨Fintype.card W - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [← hj', ← hi']; exact hadj.symm
            · have := hL_internal_nb j.val (by omega) (by omega) (e i) hadj.symm
              rcases this with h | h
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
              · have := (List.Nodup.getElem_inj_iff hLnd).mp h; omega
        · have := hL_internal_nb i.val (by omega) (by omega) (e j) hadj
          rcases this with h | h
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h; right; omega
          · have hij := (List.Nodup.getElem_inj_iff hLnd).mp h; left; omega
    · rintro (h | h)
      · rw [he_apply, he_apply]
        have := hL_adj_consec i.val (by omega)
        convert this using 2
        exact h.symm
      · rw [he_apply, he_apply]
        have := (hL_adj_consec j.val (by omega)).symm
        convert this using 2
        exact h.symm


private def isInlineApex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  G.degree y = 2 ∧ ∃ u v, u ≠ v ∧ G.Adj y u ∧ G.Adj y v ∧ G.Adj u v ∧
    G.degree u = 3 ∧ G.degree v = 3

private def isLeafApex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  G.degree y = 2 ∧ ∃ v x, G.Adj y v ∧ G.Adj y x ∧ G.Adj v x ∧
    G.degree v = 3 ∧ G.degree x = 2

private def isApex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) : Prop :=
  isInlineApex G y ∨ isLeafApex G y

private lemma not_apex_of_deg_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 3) :
    ¬ isApex G v := by
  rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega

private lemma not_inline_and_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {y : V} :
    ¬ (isInlineApex G y ∧ isLeafApex G y) := by
  rintro ⟨⟨hdy, u, v, huv, hyu, hyv, _, hu3, hv3⟩, ⟨_, w, x, hyw, hyx, hwx, _, hx2⟩⟩
  have hny : G.neighborFinset y = {u, v} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy) huv hyu hyv
  have hxm : x ∈ G.neighborFinset y := (mem_neighborFinset G y x).mpr hyx
  rw [hny] at hxm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with rfl | rfl <;> omega

private lemma inline_unique_of_shared_nb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    {y1 y2 w : V} (h1 : isInlineApex G y1) (h2 : isInlineApex G y2)
    (hw1 : G.Adj y1 w) (hw2 : G.Adj y2 w) : y1 = y2 := by
  rcases h1 with ⟨hd1, u1, v1, hne1, hy1u1, hy1v1, hu1v1, hdu1, hdv1⟩
  rcases h2 with ⟨hd2, u2, v2, hne2, hy2u2, hy2v2, hu2v2, hdu2, hdv2⟩
  have hn1 : G.neighborFinset y1 = {u1, v1} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd1) hne1 hy1u1 hy1v1
  have hn2 : G.neighborFinset y2 = {u2, v2} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd2) hne2 hy2u2 hy2v2
  have hw1m : w ∈ ({u1, v1} : Finset V) := by rw [← hn1, mem_neighborFinset]; exact hw1
  have hw2m : w ∈ ({u2, v2} : Finset V) := by rw [← hn2, mem_neighborFinset]; exact hw2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw1m hw2m
  have hdeg3_uniq : ∀ a b c : V, G.degree a = 3 → G.Adj a b → G.Adj a c →
      G.degree b = 3 → G.degree c = 3 → b = c := by
    intro a b c ha hab hac hb hc
    by_contra hbc
    have hsub : ({b, c} : Finset V) ⊆ (G.neighborFinset a).filter (fun z => G.degree z = 3) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter, mem_neighborFinset]
      rcases hz with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hbc] at hle
    have := hsat1 a ha
    omega
  rcases hw1m with hw1e | hw1e <;> rcases hw2m with hw2e | hw2e
  · have h_eq : u2 = u1 := hw2e.symm.trans hw1e; subst h_eq
    have : v1 = v2 := hdeg3_uniq u2 v1 v2 hdu1 hu1v1 hu2v2 hdv1 hdv2
    subst this; exact hnodiam u2 v1 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2u2.symm hy2v2.symm
  · have h_eq : v2 = u1 := hw2e.symm.trans hw1e; subst h_eq
    have : v1 = u2 := hdeg3_uniq v2 v1 u2 hdu1 hu1v1 hu2v2.symm hdv1 hdu2
    subst this; exact hnodiam v2 v1 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2v2.symm hy2u2.symm
  · have h_eq : u2 = v1 := hw2e.symm.trans hw1e; subst h_eq
    have : u1 = v2 := hdeg3_uniq u2 u1 v2 hdv1 hu1v1.symm hu2v2 hdu1 hdv2
    subst this; exact hnodiam u1 u2 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2v2.symm hy2u2.symm
  · have h_eq : v2 = v1 := hw2e.symm.trans hw1e; subst h_eq
    have : u1 = u2 := hdeg3_uniq v2 u1 u2 hdv1 hu1v1.symm hu2v2.symm hdu1 hdu2
    subst this; exact hnodiam u1 v2 hu1v1 hdu1 hdv1 y1 y2 hy1u1.symm hy1v1.symm hy2u2.symm hy2v2.symm

private lemma leaf_partner_info {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    {y v x : V} (hdy : G.degree y = 2) (hyv : G.Adj y v) (hyx : G.Adj y x) (hvx : G.Adj v x)
    (hv3 : G.degree v = 3) (hx2 : G.degree x = 2) :
    G.neighborFinset y = {v, x} ∧ G.neighborFinset x = {v, y} ∧ isLeafApex G x ∧
    ∀ z, G.Adj v z → z ≠ x → z ≠ y → G.degree z ≤ 2 ∧ ¬ isApex G z := by
  have hvx_ne : v ≠ x := G.ne_of_adj hvx
  have hvy_ne : v ≠ y := G.ne_of_adj hyv.symm
  have hny : G.neighborFinset y = {v, x} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy) hvx_ne hyv hyx
  have hnx : G.neighborFinset x = {v, y} :=
    neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hx2) hvy_ne hvx.symm hyx.symm
  have hxleaf : isLeafApex G x := ⟨hx2, v, y, hvx.symm, hyx.symm, hyv.symm, hv3, hdy⟩
  refine ⟨hny, hnx, hxleaf, fun z hvz hzx hzy => ?_⟩
  have hnv : G.neighborFinset v = {x, y, z} :=
    neighborFinset_eq_triple_of_deg_eq_three G hv3 (G.ne_of_adj hyx).symm hzx.symm hzy.symm hvx hyv.symm hvz
  have hdz2 : G.degree z ≤ 2 := by
    have hdz3 : G.degree z ≠ 3 := by
      intro hz3
      obtain ⟨w, hvw, hzw⟩ := hnobarb v z hvz hv3 hz3
      have hwm : w ∈ G.neighborFinset v := (mem_neighborFinset G v w).mpr hvw
      rw [hnv] at hwm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
      rcases hwm with hwe | hwe | hwe
      · rw [hwe] at hzw
        have hzm : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hzw.symm
        rw [hnx] at hzm; simp [(G.ne_of_adj hvz).symm, hzy] at hzm
      · rw [hwe] at hzw
        have hzm : z ∈ G.neighborFinset y := (mem_neighborFinset G y z).mpr hzw.symm
        rw [hny] at hzm; simp [(G.ne_of_adj hvz).symm, hzx] at hzm
      · rw [hwe] at hzw; exact G.ne_of_adj hzw rfl
    have := hdeg3 z; omega
  have hznap : ¬ isApex G z := by
    rintro (⟨hdz, a, b, hab, hza, hzb, hab_adj, ha3, hb3⟩ | ⟨hdz, w, t, hzw, hzt, hwt, hw3, ht2⟩)
    · have hnz : G.neighborFinset z = {a, b} :=
        neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdz) hab hza hzb
      have hvm : v ∈ ({a, b} : Finset V) := by rw [← hnz, mem_neighborFinset]; exact hvz.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with hve | hve
      · rw [← hve] at hab_adj
        have hbm : b ∈ G.neighborFinset v := (mem_neighborFinset G v b).mpr hab_adj
        rw [hnv] at hbm; simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
        rcases hbm with rfl | rfl | rfl <;> omega
      · rw [← hve] at hab_adj
        have ham : a ∈ G.neighborFinset v := (mem_neighborFinset G v a).mpr hab_adj.symm
        rw [hnv] at ham; simp only [Finset.mem_insert, Finset.mem_singleton] at ham
        rcases ham with rfl | rfl | rfl <;> omega
    · have hnz : G.neighborFinset z = {w, t} :=
        neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdz) (G.ne_of_adj hwt) hzw hzt
      have hvm : v ∈ ({w, t} : Finset V) := by rw [← hnz, mem_neighborFinset]; exact hvz.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvm
      rcases hvm with hve | hve
      · rw [← hve] at hwt
        have htm : t ∈ G.neighborFinset v := (mem_neighborFinset G v t).mpr hwt
        rw [hnv] at htm; simp only [Finset.mem_insert, Finset.mem_singleton] at htm
        rcases htm with hte | hte | hte
        · rw [hte] at hzt
          have hzm : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hzt.symm
          rw [hnx] at hzm; simp [(G.ne_of_adj hvz).symm, hzy] at hzm
        · rw [hte] at hzt
          have hzm : z ∈ G.neighborFinset y := (mem_neighborFinset G y z).mpr hzt.symm
          rw [hny] at hzm; simp [(G.ne_of_adj hvz).symm, hzx] at hzm
        · rw [hte] at hzt; exact G.ne_of_adj hzt rfl
      · rw [hve] at hv3; omega
  exact ⟨hdz2, hznap⟩

private lemma spine_deg_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (htri : ∀ v, G.degree v = 3 → ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    (v : {x : V // ¬ isApex G x}) :
    (G.induce {x : V | ¬ isApex G x}).degree v ≤ 2 := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  have hle_filter : H.degree v ≤ ((G.neighborFinset v.1).filter (fun w => ¬ isApex G w)).card := by
    rw [SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, mem_neighborFinset] at hw
      rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset]
      exact ⟨hw, w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
  by_cases hv3 : G.degree v.1 = 3
  · obtain ⟨x, y, hvx, hxy, hyv⟩ := htri v.1 hv3
    have hdx_or : G.degree x = 3 ∨ G.degree y = 3 ∨ (G.degree x ≤ 2 ∧ G.degree y ≤ 2) := by
      have hx := hdeg3 x; have hy := hdeg3 y; omega
    have hsub_deg : ∀ a, G.Adj v.1 a → isApex G a →
        ((G.neighborFinset v.1).filter (fun w => ¬ isApex G w)).card ≤ 2 := by
      intro a hva hap
      have hss : (G.neighborFinset v.1).filter (fun w => ¬ isApex G w) ⊂ G.neighborFinset v.1 := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
        intro heq
        have ham : a ∈ G.neighborFinset v.1 := (mem_neighborFinset G v.1 a).mpr hva
        rw [← heq, Finset.mem_filter] at ham
        exact ham.2 hap
      have hlt := Finset.card_lt_card hss
      rw [← SimpleGraph.degree, hv3] at hlt
      omega
    rcases hdx_or with hx3 | hy3 | ⟨hx2, hy2⟩
    · have hdy2 : G.degree y ≤ 2 :=
        deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 hvx hyv.symm hx3 (G.ne_of_adj hxy).symm
      have hdy_eq : G.degree y = 2 := by
        have hny := neighborFinset_eq_pair_of_deg_le_two G hdy2 (G.ne_of_adj hvx) hyv hxy.symm
        rw [SimpleGraph.degree, hny, Finset.card_pair (G.ne_of_adj hvx)]
      have hyap : isApex G y := Or.inl ⟨hdy_eq, v.1, x, G.ne_of_adj hvx, hyv, hxy.symm, hvx, hv3, hx3⟩
      exact le_trans hle_filter (hsub_deg y hyv.symm hyap)
    · have hdx2 : G.degree x ≤ 2 :=
        deg_le_two_of_other_deg_three G hdeg3 hsat1 hv3 hyv.symm hvx hy3 (G.ne_of_adj hxy)
      have hdx_eq : G.degree x = 2 := by
        have hnx := neighborFinset_eq_pair_of_deg_le_two G hdx2 (G.ne_of_adj hyv.symm) hvx.symm hxy
        rw [SimpleGraph.degree, hnx, Finset.card_pair (G.ne_of_adj hyv.symm)]
      have hxap : isApex G x := Or.inl ⟨hdx_eq, v.1, y, G.ne_of_adj hyv.symm, hvx.symm, hxy, hyv.symm, hv3, hy3⟩
      exact le_trans hle_filter (hsub_deg x hvx hxap)
    · have hdx_eq : G.degree x = 2 := by
        have hnx := neighborFinset_eq_pair_of_deg_le_two G hx2 (G.ne_of_adj hyv.symm) hvx.symm hxy
        rw [SimpleGraph.degree, hnx, Finset.card_pair (G.ne_of_adj hyv.symm)]
      have hdy_eq : G.degree y = 2 := by
        have hny := neighborFinset_eq_pair_of_deg_le_two G hy2 (G.ne_of_adj hvx) hyv hxy.symm
        rw [SimpleGraph.degree, hny, Finset.card_pair (G.ne_of_adj hvx)]
      have hxap : isApex G x := Or.inr ⟨hdx_eq, v.1, y, hvx.symm, hxy, hyv.symm, hv3, hdy_eq⟩
      exact le_trans hle_filter (hsub_deg x hvx hxap)
  · have hv2 : G.degree v.1 ≤ 2 := by have := hdeg3 v.1; omega
    exact le_trans hle_filter (le_trans (Finset.card_filter_le _ _) hv2)

private lemma spine_deg_le_one_of_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    {y v x : V} (hdy : G.degree y = 2) (hyv : G.Adj y v) (hyx : G.Adj y x) (hvx : G.Adj v x)
    (hv3 : G.degree v = 3) (hx2 : G.degree x = 2)
    (hvsp : ¬ isApex G v) :
    (G.induce {w : V | ¬ isApex G w}).degree ⟨v, hvsp⟩ ≤ 1 := by
  classical
  let H := G.induce {w : V | ¬ isApex G w}
  have hle : H.degree ⟨v, hvsp⟩ ≤ ((G.neighborFinset v).filter (fun w => ¬ isApex G w)).card := by
    rw [SimpleGraph.degree]
    refine Finset.card_le_card_of_injOn (fun w => w.1) ?_ ?_
    · intro w hw
      rw [Finset.mem_coe, mem_neighborFinset] at hw
      rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset]
      exact ⟨hw, w.2⟩
    · intro w1 _ w2 _ h; exact Subtype.ext h
  have ⟨_, _, hxleaf, _⟩ := leaf_partner_info G hdeg3 hnobarb hdy hyv hyx hvx hv3 hx2
  have hyleaf : isLeafApex G y := ⟨hdy, v, x, hyv, hyx, hvx, hv3, hx2⟩
  have hsub : (G.neighborFinset v).filter (fun w => ¬ isApex G w) ⊆
      (G.neighborFinset v) \ {x, y} := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hw.1, ?_⟩
    rintro (rfl | rfl)
    · exact hw.2 (Or.inr hxleaf)
    · exact hw.2 (Or.inr hyleaf)
  have hxy_sub : ({x, y} : Finset V) ⊆ G.neighborFinset v := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact hvx
    · exact hyv.symm
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hxy_sub, ← SimpleGraph.degree, hv3, Finset.card_pair (G.ne_of_adj hyx).symm] at hc
  dsimp only [H] at hle
  omega

private lemma spine_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    (G.induce {x : V | ¬ isApex G x}).Connected := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  have hne : Nonempty {x : V // ¬ isApex G x} := by
    obtain ⟨v0⟩ := hconn.nonempty
    by_cases hv0 : isApex G v0
    · rcases hv0 with ⟨_, u, _, _, _, _, _, hu3, _⟩ | ⟨_, u, _, _, _, _, hu3, _⟩
      · exact ⟨⟨u, not_apex_of_deg_three G hu3⟩⟩
      · exact ⟨⟨u, not_apex_of_deg_three G hu3⟩⟩
    · exact ⟨⟨v0, hv0⟩⟩
  have hrep_ex : ∀ w : V, ∃ r : {x : V // ¬ isApex G x},
      (¬ isApex G w → r.1 = w) ∧
      (∀ u, G.Adj w u → ¬ isApex G u → r.1 = u ∨ G.Adj r.1 u) ∧
      (isLeafApex G w → G.Adj w r.1 ∧ G.degree r.1 = 3) := by
    intro w
    by_cases hw : isApex G w
    · rcases hw with ⟨hdw, u, v, huv, hwu, hwv, huv_adj, hu3, hv3⟩ | ⟨hdw, v, x, hwv, hwx, hvx, hv3, hx2⟩
      · refine ⟨⟨u, not_apex_of_deg_three G hu3⟩, fun h => absurd (Or.inl ⟨hdw, u, v, huv, hwu, hwv, huv_adj, hu3, hv3⟩) h, ?_, ?_⟩
        · intro z hwz _
          have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) huv hwu hwv
          have hzm : z ∈ ({u, v} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · left; rfl
          · right; exact huv_adj
        · intro hleaf
          exact absurd ⟨⟨hdw, u, v, huv, hwu, hwv, huv_adj, hu3, hv3⟩, hleaf⟩ (not_inline_and_leaf G)
      · refine ⟨⟨v, not_apex_of_deg_three G hv3⟩, fun h => absurd (Or.inr ⟨hdw, v, x, hwv, hwx, hvx, hv3, hx2⟩) h, ?_, ?_⟩
        · intro z hwz hzsp
          have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj hvx) hwv hwx
          have hzm : z ∈ ({v, x} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
          rcases hzm with rfl | rfl
          · left; rfl
          · exfalso; exact hzsp (Or.inr ⟨hx2, v, w, hvx.symm, hwx.symm, hwv.symm, hv3, hdw⟩)
        · intro _; exact ⟨hwv, hv3⟩
    · refine ⟨⟨w, hw⟩, fun _ => rfl, fun u hwu _ => Or.inr hwu, fun h => absurd (Or.inr h) hw⟩
  choose rep hrep_sp hrep_adj hrep_leaf using hrep_ex
  have hedge : ∀ a b : V, G.Adj a b → H.Reachable (rep a) (rep b) := by
    intro a b hab
    by_cases ha : isApex G a
    · by_cases hb : isApex G b
      · rcases ha with ⟨hda, u, v, huv, hau, hav, _, hu3, hv3⟩ | ⟨hda, v, x, hav, hax, hvx, hv3, hx2⟩
        · exfalso
          have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hda) huv hau hav
          have hbm : b ∈ ({u, v} : Finset V) := by rw [← hna, mem_neighborFinset]; exact hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
          rcases hbm with rfl | rfl
          · exact not_apex_of_deg_three G hu3 hb
          · exact not_apex_of_deg_three G hv3 hb
        · have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hda) (G.ne_of_adj hvx) hav hax
          have hbm : b ∈ ({v, x} : Finset V) := by rw [← hna, mem_neighborFinset]; exact hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at hbm
          rcases hbm with rfl | rfl
          · exact absurd hb (not_apex_of_deg_three G hv3)
          · have hleaf_a : isLeafApex G a := ⟨hda, v, b, hav, hax, hvx, hv3, hx2⟩
            have hleaf_b : isLeafApex G b := ⟨hx2, v, a, hvx.symm, hax.symm, hav.symm, hv3, hda⟩
            have h1 := hrep_leaf a hleaf_a
            have h2 := hrep_leaf b hleaf_b
            have hra_eq : (rep a).1 = v := by
              have hm : (rep a).1 ∈ ({v, b} : Finset V) := by rw [← hna, mem_neighborFinset]; exact h1.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h
              · exact h
              · exfalso; rw [h] at h1; omega
            have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hx2) (G.ne_of_adj hav.symm) hvx.symm hax.symm
            have hrb_eq : (rep b).1 = v := by
              have hm : (rep b).1 ∈ ({v, a} : Finset V) := by rw [← hnb, mem_neighborFinset]; exact h2.1
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm
              rcases hm with h | h
              · exact h
              · exfalso; rw [h] at h2; omega
            have : rep a = rep b := Subtype.ext (hra_eq.trans hrb_eq.symm)
            rw [this]
      · have hrb : (rep b).1 = b := hrep_sp b hb
        rcases hrep_adj a b hab hb with h | h
        · have : rep a = rep b := Subtype.ext (h.trans hrb.symm); rw [this]
        · exact SimpleGraph.Adj.reachable (show H.Adj (rep a) (rep b) by change G.Adj (rep a).1 (rep b).1; rw [hrb]; exact h)
    · by_cases hb : isApex G b
      · have hra : (rep a).1 = a := hrep_sp a ha
        rcases hrep_adj b a hab.symm ha with h | h
        · have : rep a = rep b := Subtype.ext (hra.trans h.symm); rw [this]
        · exact (SimpleGraph.Adj.reachable (show H.Adj (rep b) (rep a) by change G.Adj (rep b).1 (rep a).1; rw [hra]; exact h)).symm
      · have hra : (rep a).1 = a := hrep_sp a ha
        have hrb : (rep b).1 = b := hrep_sp b hb
        exact SimpleGraph.Adj.reachable (show H.Adj (rep a) (rep b) by change G.Adj (rep a).1 (rep b).1; rw [hra, hrb]; exact hab)
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) hne
  obtain ⟨p⟩ := hconn u.1 v.1
  have hwalk : ∀ {a b : V} (q : G.Walk a b), H.Reachable (rep a) (rep b) := by
    intro a b q
    induction q with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hedge _ _ hadj).trans ih
  have hu : rep u.1 = u := Subtype.ext (hrep_sp u.1 u.2)
  have hv : rep v.1 = v := Subtype.ext (hrep_sp v.1 v.2)
  rw [← hu, ← hv]
  exact hwalk p

private lemma no_short_path_spine_spine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : {x : V // ¬ isApex G x}} (hne : u ≠ v)
    (hnadj : ¬ (G.induce {x : V | ¬ isApex G x}).Adj u v)
    (hn2 : ∀ w : {x : V // ¬ isApex G x},
      ¬ ((G.induce {x : V | ¬ isApex G x}).Adj u w ∧ (G.induce {x : V | ¬ isApex G x}).Adj w v)) :
    (2 : ℕ∞) < G.edist u.1 v.1 := by
  refine two_lt_edist_of_no_short_path G (fun h => hne (Subtype.ext h)) hnadj ?_
  rintro w ⟨huw, hwv⟩
  by_cases hw : isApex G w
  · rcases hw with ⟨hdw, a, b, hab, hwa, hwb, hab_adj, _, _⟩ | ⟨hdw, a, x, hwa, hwx, hax, ha3, hx2⟩
    · have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) hab hwa hwb
      have hum : u.1 ∈ ({a, b} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact huw.symm
      have hvm : v.1 ∈ ({a, b} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hum hvm
      rcases hum with hu | hu <;> rcases hvm with hv | hv
      · exact hne (Subtype.ext (hu.trans hv.symm))
      · exact hnadj (show G.Adj u.1 v.1 by rw [hu, hv]; exact hab_adj)
      · exact hnadj (show G.Adj u.1 v.1 by rw [hu, hv]; exact hab_adj.symm)
      · exact hne (Subtype.ext (hu.trans hv.symm))
    · have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj hax) hwa hwx
      have hxap : isApex G x := Or.inr ⟨hx2, a, w, hax.symm, hwx.symm, hwa.symm, ha3, hdw⟩
      have hum : u.1 ∈ ({a, x} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact huw.symm
      have hvm : v.1 ∈ ({a, x} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hum hvm
      rcases hum with hu | hu <;> rcases hvm with hv | hv
      · exact hne (Subtype.ext (hu.trans hv.symm))
      · exact v.2 (hv ▸ hxap)
      · exact u.2 (hu ▸ hxap)
      · exact u.2 (hu ▸ hxap)
  · exact hn2 ⟨w, hw⟩ ⟨huw, hwv⟩

private lemma no_short_path_inline_inline {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    {y1 y2 : V} (hne : y1 ≠ y2) (h1 : isInlineApex G y1) (h2 : isInlineApex G y2) :
    (2 : ℕ∞) < G.edist y1 y2 := by
  refine two_lt_edist_of_no_short_path G hne ?_ ?_
  · intro hadj
    rcases h1 with ⟨hd1, u1, v1, hne1, hy1u1, hy1v1, _, hdu1, hdv1⟩
    have hn1 := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd1) hne1 hy1u1 hy1v1
    have hm : y2 ∈ ({u1, v1} : Finset V) := by rw [← hn1, mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    have hd2 := h2.1
    rcases hm with rfl | rfl <;> omega
  · rintro w ⟨h1w, h2w⟩
    exact hne (inline_unique_of_shared_nb G hsat1 hnodiam h1 h2 h1w h2w.symm)

private lemma no_short_path_inline_spine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {y : V} {u v z : {x : V // ¬ isApex G x}}
    (hdy : G.degree y = 2) (huv : u ≠ v) (hyu : G.Adj y u.1) (hyv : G.Adj y v.1)
    (hyap : isApex G y)
    (hzu : z ≠ u) (hzv : z ≠ v)
    (hnau : ¬ G.Adj u.1 z.1) (hnav : ¬ G.Adj v.1 z.1) :
    (2 : ℕ∞) < G.edist y z.1 := by
  have hny := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy) (fun h => huv (Subtype.ext h)) hyu hyv
  refine two_lt_edist_of_no_short_path G (fun h => z.2 (h ▸ hyap)) ?_ ?_
  · intro hadj
    have hm : z.1 ∈ ({u.1, v.1} : Finset V) := by rw [← hny, mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hzu (Subtype.ext h)
    · exact hzv (Subtype.ext h)
  · rintro w ⟨hyw, hwz⟩
    have hm : w ∈ ({u.1, v.1} : Finset V) := by rw [← hny, mem_neighborFinset]; exact hyw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hnau hwz
    · exact hnav hwz


private lemma natAbs_sub_le_walk_length {V : Type*} {G : SimpleGraph V} (f : V → ℤ)
    (hf : ∀ a b, G.Adj a b → (f a - f b).natAbs ≤ 1)
    {u v : V} (p : G.Walk u v) : (f u - f v).natAbs ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have h1 := hf a b hadj
    have htri : (f a - f c).natAbs ≤ (f a - f b).natAbs + (f b - f c).natAbs := by
      simpa [sub_add_sub_cancel] using Int.natAbs_add_le (f a - f b) (f b - f c)
    simp only [Walk.length_cons]
    omega

private def cycDist (m a b : ℕ) : ℕ :=
  min (max a b - min a b) (m - (max a b - min a b))

private lemma cycDist_self (m a : ℕ) : cycDist m a a = 0 := by
  simp [cycDist]

private lemma cycDist_comm (m a b : ℕ) : cycDist m a b = cycDist m b a := by
  simp [cycDist, max_comm, min_comm]

private lemma cycDist_triangle {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) :
    cycDist m a c ≤ cycDist m a b + cycDist m b c := by
  unfold cycDist
  omega

private lemma cycDist_le_walk_length {V : Type*} {G : SimpleGraph V} {m : ℕ} (f : V → ℕ)
    (hfm : ∀ x, f x < m)
    (hf : ∀ a b, G.Adj a b → cycDist m (f a) (f b) ≤ 1)
    {u v : V} (p : G.Walk u v) : cycDist m (f u) (f v) ≤ p.length := by
  induction p with
  | nil => simp [cycDist_self]
  | @cons a b c hadj q ih =>
    have h1 := hf a b hadj
    have htri := cycDist_triangle (hfm a) (hfm b) (hfm c)
    simp only [Walk.length_cons]
    omega

private lemma edist_gt_four_of_walk_ge_five {V : Type*} (G : SimpleGraph V) {u v : V}
    (hwalk : ∀ p : G.Walk u v, 5 ≤ p.length) :
    (4 : ℕ∞) < G.edist u v := by
  by_contra h
  push Not at h
  have hne_top : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h
  obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
  rw [← hp] at h
  have hlen : p.length ≤ 4 := by exact_mod_cast h
  have h5 := hwalk p
  omega

private lemma walk_peel_both {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) (p : G.Walk u v) :
    ∃ a b, G.Adj u a ∧ G.Adj b v ∧ ∃ q : G.Walk a b, q.length + 2 = p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h1 p1 =>
    cases p1 with
    | nil => exact absurd h1 hnadj
    | cons h2 p2 =>
      generalize hrev_eq : (Walk.cons h2 p2).reverse = r
      cases r with
      | nil =>
        exfalso
        have hlen : (Walk.cons h2 p2).reverse.length = (Walk.cons h2 p2).length := Walk.length_reverse _
        rw [hrev_eq] at hlen
        simp at hlen
      | cons hlast qrev =>
        refine ⟨_, _, h1, hlast.symm, qrev.reverse, ?_⟩
        have hlen1 : qrev.reverse.length = qrev.length := Walk.length_reverse _
        have hlen2 : (Walk.cons hlast qrev).length = (Walk.cons h2 p2).length := by
          rw [← hrev_eq, Walk.length_reverse]
        simp only [Walk.length_cons] at hlen2 ⊢
        omega

private lemma walk_peel_left {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (p : G.Walk u v) :
    ∃ a, G.Adj u a ∧ ∃ q : G.Walk a v, q.length + 1 = p.length := by
  cases p with
  | nil => exact absurd rfl hne
  | cons h1 q => exact ⟨_, h1, q, rfl⟩

private def other12 (x : Fin 3) : Fin 3 := if x = 1 then 2 else 1

private lemma other12_ne_zero (x : Fin 3) : other12 x ≠ 0 := by
  fin_cases x <;> decide

private lemma other12_ne_self {x : Fin 3} (hx : x ≠ 0) : other12 x ≠ x := by
  fin_cases x <;> simp_all [other12]

private def spineCol (inl : ℕ → Bool) (startOne : Bool) : ℕ → Fin 3
  | 0 => if startOne then 1 else 0
  | 1 => if inl 0 then 2 else if startOne then 0 else 1
  | n + 2 =>
    let prev := spineCol inl startOne (n + 1)
    let pprev := spineCol inl startOne n
    if inl (n + 1) then
      if prev = 0 then other12 pprev else other12 prev
    else
      if prev = 0 then other12 pprev else 0

private lemma spineCol_step (inl : ℕ → Bool) (startOne : Bool) (n : ℕ) :
    spineCol inl startOne (n + 2) =
      if inl (n + 1) then
        if spineCol inl startOne (n + 1) = 0 then other12 (spineCol inl startOne n)
        else other12 (spineCol inl startOne (n + 1))
      else
        if spineCol inl startOne (n + 1) = 0 then other12 (spineCol inl startOne n) else 0 :=
  rfl

private lemma spineCol_adj_zero (inl : ℕ → Bool) (startOne : Bool) :
    ∀ i, spineCol inl startOne i = 0 → spineCol inl startOne (i + 1) ≠ 0
  | 0, h => by
    simp only [spineCol] at h ⊢
    cases hst : startOne <;> simp_all
    cases hi0 : inl 0 <;> simp
  | n + 1, h => by
    rw [spineCol_step, h]
    simp only [↓reduceIte]
    split_ifs <;> exact other12_ne_zero _

private lemma spineCol_inl_succ_ne_zero (inl : ℕ → Bool) (startOne : Bool) :
    ∀ i, inl i = true → spineCol inl startOne (i + 1) ≠ 0
  | 0, h => by simp [spineCol, h]
  | n + 1, h => by
    rw [spineCol_step, h]
    simp only [↓reduceIte]
    split_ifs <;> exact other12_ne_zero _

private lemma spineCol_adj_ne (inl : ℕ → Bool) (startOne : Bool)
    :
    ∀ i, spineCol inl startOne i ≠ 0 → spineCol inl startOne (i + 1) ≠ spineCol inl startOne i
  | 0, h => by
    simp only [spineCol] at h ⊢
    cases hst : startOne <;> simp_all
    cases hi0 : inl 0 <;> decide
  | n + 1, h => by
    rw [spineCol_step]
    simp only [h, ↓reduceIte]
    split_ifs
    · exact other12_ne_self h
    · exact h.symm

private lemma spineCol_dist2_ne (inl : ℕ → Bool) (startOne : Bool)
    (hinl_sep : ∀ k, inl k = true → inl (k + 1) = false)
        (hstart1 : inl 1 = true → startOne = false) :
    ∀ i, spineCol inl startOne i ≠ 0 → spineCol inl startOne (i + 2) ≠ spineCol inl startOne i
  | 0, h => by
    have hst : startOne = true := by
      cases hs : startOne <;> simp_all [spineCol]
    have hi1 : inl 1 = false := by
      cases h1 : inl 1
      · rfl
      · exfalso; have := hstart1 h1; rw [hst] at this; exact Bool.noConfusion this
    rw [spineCol_step]
    simp only [spineCol, hst, hi1, Bool.false_eq_true, ↓reduceIte]
    cases hi0 : inl 0 <;> decide
  | n + 1, h => by
    rw [spineCol_step]
    by_cases hprev : spineCol inl startOne (n + 2) = 0
    · simp only [hprev, ↓reduceIte]
      split_ifs <;> exact other12_ne_self h
    · simp only [hprev, ↓reduceIte]
      by_cases hi2 : inl (n + 2) = true
      · exfalso
        have hi1 : inl (n + 1) = false := by
          cases h1 : inl (n + 1)
          · rfl
          · exfalso; have := hinl_sep (n + 1) h1; rw [hi2] at this; exact Bool.noConfusion this
        apply hprev
        rw [spineCol_step]
        simp only [hi1, Bool.false_eq_true, h, ↓reduceIte]
      · simp only [hi2, Bool.false_eq_true, ↓reduceIte]
        exact h.symm

private lemma spineCol_no_three_gap3 (inl : ℕ → Bool) (startOne : Bool)
    (hinl_sep : ∀ k, inl k = true → inl (k + 1) = false ∧ inl (k + 2) = false)
    {i : ℕ} (hi : inl i = true) :
    spineCol inl startOne (i + 3) ≠ 0 := by
  have h1 : spineCol inl startOne (i + 1) ≠ 0 := spineCol_inl_succ_ne_zero inl startOne i hi
  have ⟨hsep1, _⟩ := hinl_sep i hi
  have h2 : spineCol inl startOne (i + 2) = 0 := by
    rw [spineCol_step]
    simp only [hsep1, Bool.false_eq_true, h1, ↓reduceIte]
  exact spineCol_adj_zero inl startOne (i + 2) h2


private lemma color_connected_of_spine_path {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hcard5 : 5 < Fintype.card V)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    {m : ℕ} (e : Fin m ≃ {x : V // ¬ isApex G x})
    (hpath : ∀ i j : Fin m,
      (G.induce {x : V | ¬ isApex G x}).Adj (e i) (e j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ c : V → Fin 4, ∀ p q, p ≠ q → c p = c q →
      (if c p = 0 then (1 : ℕ∞) else if c p = 3 then 4 else 2) < G.edist p q := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  have hm3 : 3 ≤ m := by
    by_contra hm_lt
    push Not at hm_lt
    have hall_sub : ∀ w : V, w ∈ (Finset.univ : Finset (Fin m)).image (fun i => (e i).1) ∨
        ∃ i : Fin m, w ∈ G.neighborFinset (e i).1 := by
      intro w
      by_cases hw : isApex G w
      · right
        rcases hw with ⟨_, u, _, _, hwu, _, _, hu3, _⟩ | ⟨_, u, _, hwu, _, _, hu3, _⟩
        · refine ⟨e.symm ⟨u, not_apex_of_deg_three G hu3⟩, ?_⟩
          rw [Equiv.apply_symm_apply, mem_neighborFinset]; exact hwu.symm
        · refine ⟨e.symm ⟨u, not_apex_of_deg_three G hu3⟩, ?_⟩
          rw [Equiv.apply_symm_apply, mem_neighborFinset]; exact hwu.symm
      · left
        exact Finset.mem_image.mpr ⟨e.symm ⟨w, hw⟩, Finset.mem_univ _, by simp⟩
    interval_cases m
    · have : Fintype.card V = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun w => ?_⟩
        rcases hall_sub w with h | ⟨i, _⟩
        · simp at h
        · exact Fin.elim0 i
      omega
    · let v0 := (e ⟨0, by omega⟩).1
      have hsub : (Finset.univ : Finset V) ⊆ insert v0 (G.neighborFinset v0) := by
        intro w _
        rcases hall_sub w with h | ⟨i, hi⟩
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at h
          obtain ⟨i, rfl⟩ := h
          have : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
          rw [this]; exact Finset.mem_insert_self _ _
        · have : i = ⟨0, by omega⟩ := Subsingleton.elim _ _
          rw [this] at hi; exact Finset.mem_insert_of_mem hi
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ] at hc
      have h1 := Finset.card_insert_le v0 (G.neighborFinset v0)
      have h2 := hdeg3 v0
      rw [SimpleGraph.degree] at h2
      omega
    · let v0 := (e ⟨0, by omega⟩).1
      let v1 := (e ⟨1, by omega⟩).1
      have h01 : G.Adj v0 v1 := (hpath ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)
      have hsub : (Finset.univ : Finset V) ⊆
          ({v0, v1} : Finset V) ∪ (G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0}) := by
        intro w _
        by_cases hw0 : w = v0
        · rw [hw0]; simp
        · by_cases hw1 : w = v1
          · rw [hw1]; simp
          · rcases hall_sub w with h | ⟨i, hi⟩
            · simp only [Finset.mem_image, Finset.mem_univ, true_and] at h
              obtain ⟨i, rfl⟩ := h
              fin_cases i
              · exact absurd rfl hw0
              · exact absurd rfl hw1
            · fin_cases i
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, by simp [hw1]⟩))
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, by simp [hw0]⟩)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ] at hc
      have hv1m : ({v1} : Finset V) ⊆ G.neighborFinset v0 := by
        intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; rw [mem_neighborFinset]; exact h01
      have hv0m : ({v0} : Finset V) ⊆ G.neighborFinset v1 := by
        intro x hx; simp only [Finset.mem_singleton] at hx; subst hx; rw [mem_neighborFinset]; exact h01.symm
      have hd0_le := hdeg3 v0
      have hd1_le := hdeg3 v1
      by_cases hboth3 : G.degree v0 = 3 ∧ G.degree v1 = 3
      · obtain ⟨w, hw0, hw1⟩ := hnobarb v0 v1 h01 hboth3.1 hboth3.2
        have hw_inter : w ∈ (G.neighborFinset v0 \ {v1}) ∩ (G.neighborFinset v1 \ {v0}) := by
          rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_singleton,
            mem_neighborFinset, mem_neighborFinset]
          exact ⟨⟨hw0, (G.ne_of_adj hw1).symm⟩, ⟨hw1, (G.ne_of_adj hw0).symm⟩⟩
        have hinter_pos : 1 ≤ ((G.neighborFinset v0 \ {v1}) ∩ (G.neighborFinset v1 \ {v0})).card :=
          Finset.card_pos.mpr ⟨w, hw_inter⟩
        have hu1 := Finset.card_union_add_card_inter (G.neighborFinset v0 \ {v1}) (G.neighborFinset v1 \ {v0})
        have hsub2 : ({v0, v1} : Finset V) ∪ (G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0}) =
            ({v0, v1} : Finset V) ∪ ((G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0})) :=
          Finset.union_assoc _ _ _
        rw [hsub2] at hc
        have hu2 := Finset.card_union_le ({v0, v1} : Finset V) ((G.neighborFinset v0 \ {v1}) ∪ (G.neighborFinset v1 \ {v0}))
        have hc0 : (G.neighborFinset v0 \ {v1}).card = 2 := by
          rw [Finset.card_sdiff_of_subset hv1m, ← SimpleGraph.degree, hboth3.1]; simp
        have hc1 : (G.neighborFinset v1 \ {v0}).card = 2 := by
          rw [Finset.card_sdiff_of_subset hv0m, ← SimpleGraph.degree, hboth3.2]; simp
        have hc01 : ({v0, v1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      · have hu1 := Finset.card_union_le ({v0, v1} : Finset V) (G.neighborFinset v0 \ {v1})
        have hu2 := Finset.card_union_le (({v0, v1} : Finset V) ∪ (G.neighborFinset v0 \ {v1})) (G.neighborFinset v1 \ {v0})
        have hc0 : (G.neighborFinset v0 \ {v1}).card = G.degree v0 - 1 := by
          rw [Finset.card_sdiff_of_subset hv1m, ← SimpleGraph.degree]; simp
        have hc1 : (G.neighborFinset v1 \ {v0}).card = G.degree v1 - 1 := by
          rw [Finset.card_sdiff_of_subset hv0m, ← SimpleGraph.degree]; simp
        have hc01 : ({v0, v1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
  -- Spine adjacency & inline/leaf properties
  have hspine_adj : ∀ i j : Fin m, G.Adj (e i).1 (e j).1 ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
    fun i j => hpath i j
  have hdeg_spine_of_inl : ∀ (k : ℕ) (hk : k + 1 < m) (w : V),
      isInlineApex G w → G.Adj w (e ⟨k, by omega⟩).1 → G.Adj w (e ⟨k + 1, hk⟩).1 →
      G.degree (e ⟨k, by omega⟩).1 = 3 ∧ G.degree (e ⟨k + 1, hk⟩).1 = 3 := by
    intro k hk w hw hwk hwk1
    rcases hw with ⟨hdw, u, v, huv, hwu, hwv, _, hu3, hv3⟩
    have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) huv hwu hwv
    have hmk : (e ⟨k, by omega⟩).1 ∈ ({u, v} : Finset V) := by
      rw [← hnw, mem_neighborFinset]; exact hwk
    have hmk1 : (e ⟨k + 1, hk⟩).1 ∈ ({u, v} : Finset V) := by
      rw [← hnw, mem_neighborFinset]; exact hwk1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmk hmk1
    rcases hmk with h0 | h0 <;> rcases hmk1 with h1 | h1
    · exfalso; have := congrArg Fin.val (e.injective (Subtype.ext (h0.trans h1.symm))); dsimp at this; omega
    · rw [h0, h1]; exact ⟨hu3, hv3⟩
    · rw [h0, h1]; exact ⟨hv3, hu3⟩
    · exfalso; have := congrArg Fin.val (e.injective (Subtype.ext (h0.trans h1.symm))); dsimp at this; omega
  -- For any inline apex w, its two neighbors are e i and e (i+1) for a unique i with i + 1 < m
  have hinline_idx : ∀ w, isInlineApex G w →
      ∃ (i : ℕ) (hi : i + 1 < m),
        G.Adj w (e ⟨i, by omega⟩).1 ∧ G.Adj w (e ⟨i + 1, hi⟩).1 := by
    intro w hw
    rcases hw with ⟨_, u, v, _, hwu, hwv, huv, hu3, hv3⟩
    let i := e.symm ⟨u, not_apex_of_deg_three G hu3⟩
    let j := e.symm ⟨v, not_apex_of_deg_three G hv3⟩
    have hei : (e i).1 = u := congrArg Subtype.val (e.apply_symm_apply _)
    have hej : (e j).1 = v := congrArg Subtype.val (e.apply_symm_apply _)
    have hij : i.val + 1 = j.val ∨ j.val + 1 = i.val :=
      (hspine_adj i j).mp (by rw [hei, hej]; exact huv)
    rcases hij with h | h
    · have hi1 : i.val + 1 < m := by omega
      have hfi : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
      have hfj : (⟨i.val + 1, hi1⟩ : Fin m) = j := Fin.ext h
      exact ⟨i.val, hi1, by rw [hfi, hei]; exact hwu, by rw [hfj, hej]; exact hwv⟩
    · have hj1 : j.val + 1 < m := by omega
      have hfj : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
      have hfi : (⟨j.val + 1, hj1⟩ : Fin m) = i := Fin.ext h
      exact ⟨j.val, hj1, by rw [hfj, hej]; exact hwv, by rw [hfi, hei]; exact hwu⟩
  have hinline_idx_unique : ∀ w, isInlineApex G w →
      ∀ (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m),
        G.Adj w (e ⟨i, by omega⟩).1 → G.Adj w (e ⟨i + 1, hi⟩).1 →
        G.Adj w (e ⟨j, by omega⟩).1 → G.Adj w (e ⟨j + 1, hj⟩).1 → i = j := by
    intro w hw i j hi hj hwi hwi1 hwj hwj1
    have hdw : G.degree w = 2 := hw.1
    have hne : (e ⟨i, by omega⟩).1 ≠ (e ⟨i + 1, hi⟩).1 := by
      intro heq; have := e.injective (Subtype.ext heq); simp at this
    have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) hne hwi hwi1
    have hmj : (e ⟨j, by omega⟩).1 ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
      rw [← hnw, mem_neighborFinset]; exact hwj
    have hmj1 : (e ⟨j + 1, hj⟩).1 ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
      rw [← hnw, mem_neighborFinset]; exact hwj1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmj hmj1
    rcases hmj with h1 | h1 <;> rcases hmj1 with h2 | h2
    · have := congrArg Fin.val (e.injective (Subtype.ext h1)); dsimp at this; omega
    · have := congrArg Fin.val (e.injective (Subtype.ext h1)); dsimp at this; omega
    · have h1' := congrArg Fin.val (e.injective (Subtype.ext h1))
      have h2' := congrArg Fin.val (e.injective (Subtype.ext h2))
      dsimp at h1' h2'; omega
    · have := congrArg Fin.val (e.injective (Subtype.ext h2)); dsimp at this; omega
  -- Inline predicate
  let inl : ℕ → Bool := fun k =>
    decide (∃ (hk : k + 1 < m) (w : V),
      isInlineApex G w ∧ G.Adj w (e ⟨k, by omega⟩).1 ∧ G.Adj w (e ⟨k + 1, hk⟩).1)
  have hinl_iff : ∀ k, inl k = true ↔
      ∃ (hk : k + 1 < m) (w : V),
        isInlineApex G w ∧ G.Adj w (e ⟨k, by omega⟩).1 ∧ G.Adj w (e ⟨k + 1, hk⟩).1 := by
    intro k; simp [inl]
  have hinl_sep : ∀ k, inl k = true → inl (k + 1) = false ∧ inl (k + 2) = false := by
    intro k hk
    obtain ⟨hk1, w, hw, hwk, hwk1⟩ := (hinl_iff k).mp hk
    have ⟨hdk, hdk1⟩ := hdeg_spine_of_inl k hk1 w hw hwk hwk1
    have hadj_kk1 : G.Adj (e ⟨k, by omega⟩).1 (e ⟨k + 1, hk1⟩).1 :=
      (hspine_adj ⟨k, by omega⟩ ⟨k + 1, hk1⟩).mpr (Or.inl rfl)
    constructor
    · cases h1 : inl (k + 1)
      · rfl
      · exfalso
        obtain ⟨hk2, w', hw', hwk1', hwk2'⟩ := (hinl_iff (k + 1)).mp h1
        have ⟨_, hdk2⟩ := hdeg_spine_of_inl (k + 1) hk2 w' hw' hwk1' hwk2'
        have hadj_12 : G.Adj (e ⟨k + 1, hk1⟩).1 (e ⟨k + 1 + 1, hk2⟩).1 :=
          (hspine_adj ⟨k + 1, hk1⟩ ⟨k + 1 + 1, hk2⟩).mpr (Or.inl rfl)
        have hne02 : (e ⟨k + 1 + 1, hk2⟩).1 ≠ (e ⟨k, by omega⟩).1 := by
          intro heq; have := congrArg Fin.val (e.injective (Subtype.ext heq)); dsimp at this; omega
        have hd2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hdk1 hadj_kk1.symm hadj_12 hdk hne02
        omega
    · cases h2 : inl (k + 2)
      · rfl
      · exfalso
        obtain ⟨hk3, w', hw', hwk2', hwk3'⟩ := (hinl_iff (k + 2)).mp h2
        have ⟨hdk2, _⟩ := hdeg_spine_of_inl (k + 2) hk3 w' hw' hwk2' hwk3'
        have hadj_12 : G.Adj (e ⟨k + 1, hk1⟩).1 (e ⟨k + 2, by omega⟩).1 :=
          (hspine_adj ⟨k + 1, hk1⟩ ⟨k + 2, by omega⟩).mpr (Or.inl rfl)
        have hne02 : (e ⟨k + 2, by omega⟩).1 ≠ (e ⟨k, by omega⟩).1 := by
          intro heq; have := congrArg Fin.val (e.injective (Subtype.ext heq)); dsimp at this; omega
        have hd2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hdk1 hadj_kk1.symm hadj_12 hdk hne02
        have hsame : (⟨k + 2, by omega⟩ : Fin m) = ⟨k + 2, by omega⟩ := rfl
        rw [show (⟨k + 2, by omega⟩ : Fin m) = ⟨k + 2, by omega⟩ from rfl] at hd2
        omega
  -- Leaf apex properties: every leaf apex attaches to e 0 or e (m - 1)
  have hleaf_end : ∀ w, isLeafApex G w →
      (G.Adj w (e ⟨0, by omega⟩).1 ∧ ∀ j : Fin m, G.Adj w (e j).1 → j.val = 0) ∨
      (G.Adj w (e ⟨m - 1, by omega⟩).1 ∧ ∀ j : Fin m, G.Adj w (e j).1 → j.val = m - 1) := by
    intro w hw
    rcases hw with ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
    have hu_nax : ¬ isApex G u := not_apex_of_deg_three G hu3
    let i := e.symm ⟨u, hu_nax⟩
    have hei : (e i).1 = u := congrArg Subtype.val (e.apply_symm_apply _)
    have hHdeg : H.degree (e i) ≤ 1 := by
      have := spine_deg_le_one_of_leaf G hdeg3 hnobarb hdw hwu hwy huy hu3 hdy
      have heieq : e i = ⟨u, hu_nax⟩ := Subtype.ext hei
      rw [heieq]; exact this hu_nax
    have hi_end : i.val = 0 ∨ i.val = m - 1 := by
      by_contra hnot
      push Not at hnot
      have h1 : 0 < i.val := Nat.pos_of_ne_zero hnot.1
      have h2 : i.val + 1 < m := by omega
      let ip : Fin m := ⟨i.val - 1, by omega⟩
      let inx : Fin m := ⟨i.val + 1, h2⟩
      have hadj1 : H.Adj (e i) (e ip) := (hpath i ip).mpr (Or.inr (Nat.sub_add_cancel h1))
      have hadj2 : H.Adj (e i) (e inx) := (hpath i inx).mpr (Or.inl rfl)
      have hne_pn : e ip ≠ e inx := fun heq => by
        have := congrArg Fin.val (e.injective heq); dsimp [ip, inx] at this; omega
      have hsub : ({e ip, e inx} : Finset {x : V // ¬ isApex G x}) ⊆ H.neighborFinset (e i) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_neighborFinset H _ _).mpr hadj1
        · exact (mem_neighborFinset H _ _).mpr hadj2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne_pn, ← SimpleGraph.degree] at hc
      omega
    have huniq : ∀ j : Fin m, G.Adj w (e j).1 → j.val = i.val := by
      intro j hwj
      have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj huy) hwu hwy
      have hmj : (e j).1 ∈ ({u, y} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmj
      rcases hmj with hj | hj
      · have : j = i := e.injective (Subtype.ext (hj.trans hei.symm))
        exact congrArg Fin.val this
      · exfalso
        have hy_leaf : isLeafApex G y := ⟨hdy, u, w, huy.symm, hwy.symm, hwu.symm, hu3, hdw⟩
        exact (e j).2 (hj ▸ Or.inr hy_leaf)
    rcases hi_end with hi0 | him
    · left
      have : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [this] at hei
      exact ⟨hei.symm ▸ hwu, fun j hj => (huniq j hj).trans hi0⟩
    · right
      have : i = ⟨m - 1, by omega⟩ := Fin.ext him
      rw [this] at hei
      exact ⟨hei.symm ▸ hwu, fun j hj => (huniq j hj).trans him⟩
  let leaf0 : Bool := decide (∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨0, by omega⟩).1)
  have hleaf0_iff : leaf0 = true ↔ ∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨0, by omega⟩).1 := by
    simp [leaf0]
  have hleaf0_deg3 : leaf0 = true → G.degree (e ⟨0, by omega⟩).1 = 3 := by
    intro h
    obtain ⟨w, hw, hw0⟩ := hleaf0_iff.mp h
    rcases hw with ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
    have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj huy) hwu hwy
    have hm0 : (e ⟨0, by omega⟩).1 ∈ ({u, y} : Finset V) := by
      rw [← hnw, mem_neighborFinset]; exact hw0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
    rcases hm0 with h0 | h0
    · rw [h0]; exact hu3
    · exfalso
      have hy_leaf : isLeafApex G y := ⟨hdy, u, w, huy.symm, hwy.symm, hwu.symm, hu3, hdw⟩
      exact (e ⟨0, by omega⟩).2 (h0 ▸ Or.inr hy_leaf)
  have hleafLast_deg3 : (∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨m - 1, by omega⟩).1) →
      G.degree (e ⟨m - 1, by omega⟩).1 = 3 := by
    rintro ⟨w, hw, hwm⟩
    rcases hw with ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
    have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj huy) hwu hwy
    have hmm : (e ⟨m - 1, by omega⟩).1 ∈ ({u, y} : Finset V) := by
      rw [← hnw, mem_neighborFinset]; exact hwm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmm
    rcases hmm with h0 | h0
    · rw [h0]; exact hu3
    · exfalso
      have hy_leaf : isLeafApex G y := ⟨hdy, u, w, huy.symm, hwy.symm, hwu.symm, hu3, hdw⟩
      exact (e ⟨m - 1, by omega⟩).2 (h0 ▸ Or.inr hy_leaf)
  -- Compatibility of leaf0 and inl 1: if inl 1 = true then leaf0 || inl 0 = false
  have hstart1 : inl 1 = true → (leaf0 || inl 0) = false := by
    intro h1
    obtain ⟨hm2, w, hw, hw1, hw2⟩ := (hinl_iff 1).mp h1
    have ⟨hd1, hd2⟩ := hdeg_spine_of_inl 1 hm2 w hw hw1 hw2
    have h01 : G.Adj (e ⟨1, by omega⟩).1 (e ⟨0, by omega⟩).1 :=
      (hspine_adj ⟨1, by omega⟩ ⟨0, by omega⟩).mpr (Or.inr rfl)
    have h12 : G.Adj (e ⟨1, by omega⟩).1 (e ⟨2, hm2⟩).1 :=
      (hspine_adj ⟨1, by omega⟩ ⟨2, hm2⟩).mpr (Or.inl rfl)
    have hne02 : (e ⟨0, by omega⟩).1 ≠ (e ⟨2, hm2⟩).1 := by
      intro heq; have := congrArg Fin.val (e.injective (Subtype.ext heq)); dsimp at this; omega
    have hd0 : G.degree (e ⟨0, by omega⟩).1 ≤ 2 :=
      deg_le_two_of_other_deg_three G hdeg3 hsat1 hd1 h12 h01 hd2 hne02
    have hlf : leaf0 = false := by
      cases hl : leaf0
      · rfl
      · exfalso; have := hleaf0_deg3 hl; omega
    have hi0 : inl 0 = false := by
      cases h0 : inl 0
      · rfl
      · exfalso
        obtain ⟨hm1, w0, hw0, hw0a, hw0b⟩ := (hinl_iff 0).mp h0
        have ⟨hd0', _⟩ := hdeg_spine_of_inl 0 hm1 w0 hw0 hw0a hw0b
        omega
    simp [hlf, hi0]
  -- Also if leaf0 = true then inl 0 = false
  have hleaf0_not_inl0 : leaf0 = true → inl 0 = false := by
    intro hl
    cases h0 : inl 0
    · rfl
    · exfalso
      obtain ⟨w, hw, hw0⟩ := hleaf0_iff.mp hl
      obtain ⟨hm1, w', hw', hw0', hw1'⟩ := (hinl_iff 0).mp h0
      have ⟨hd0, hd1⟩ := hdeg_spine_of_inl 0 hm1 w' hw' hw0' hw1'
      -- w is a leaf apex at e 0, so H.degree (e 0) <= 1, fine; wait: e 0 has 2 leaf apices + e 1 = 3 neighbors, so w' cannot be a 4th neighbor!
      rcases hw with ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
      have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj huy) hwu hwy
      have hm0 : (e ⟨0, by omega⟩).1 ∈ ({u, y} : Finset V) := by
        rw [← hnw, mem_neighborFinset]; exact hw0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
      have hu_eq : u = (e ⟨0, by omega⟩).1 := by
        rcases hm0 with h | h
        · exact h.symm
        · exfalso
          exact (e ⟨0, by omega⟩).2 (h ▸ Or.inr (⟨hdy, u, w, huy.symm, hwy.symm, hwu.symm, hu3, hdw⟩ : isLeafApex G y))
      have h01 : G.Adj u (e ⟨1, hm1⟩).1 := hu_eq ▸ (hspine_adj ⟨0, by omega⟩ ⟨1, hm1⟩).mpr (Or.inl rfl)
      have hw_lf : isLeafApex G w := ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
      have hy_lf : isLeafApex G y := ⟨hdy, u, w, huy.symm, hwy.symm, hwu.symm, hu3, hdw⟩
      have hne_w1 : w ≠ (e ⟨1, hm1⟩).1 := fun h => (e ⟨1, hm1⟩).2 (h ▸ Or.inr hw_lf)
      have hne_y1 : y ≠ (e ⟨1, hm1⟩).1 := fun h => (e ⟨1, hm1⟩).2 (h ▸ Or.inr hy_lf)
      have hnu := neighborFinset_eq_triple_of_deg_eq_three G hu3 hne_w1.symm hne_y1.symm (G.ne_of_adj hwy) h01 hwu.symm huy
      have hmw' : w' ∈ ({(e ⟨1, hm1⟩).1, w, y} : Finset V) := by
        rw [← hnu, mem_neighborFinset]; exact hu_eq ▸ hw0'.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmw'
      rcases hmw' with h | h | h
      · exact (e ⟨1, hm1⟩).2 (h ▸ Or.inl hw')
      · exact not_inline_and_leaf G ⟨hw', h ▸ hw_lf⟩
      · exact not_inline_and_leaf G ⟨hw', h ▸ hy_lf⟩
  -- LeafLast forbids inl (m - 2) and inl (m - 3)
  have hleafLast_not_inl : (∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨m - 1, by omega⟩).1) →
      inl (m - 2) = false ∧ inl (m - 3) = false := by
    intro hll
    have hdm1 : G.degree (e ⟨m - 1, by omega⟩).1 = 3 := hleafLast_deg3 hll
    have h_m2_m1 : G.Adj (e ⟨m - 2, by omega⟩).1 (e ⟨m - 1, by omega⟩).1 :=
      (hspine_adj ⟨m - 2, by omega⟩ ⟨m - 1, by omega⟩).mpr (Or.inl (by dsimp; omega))
    -- First show deg (e (m - 2)) <= 2!
    have hdm2 : G.degree (e ⟨m - 2, by omega⟩).1 ≤ 2 := by
      by_contra hgt
      push Not at hgt
      have h3 : G.degree (e ⟨m - 2, by omega⟩).1 = 3 := by have := hdeg3 (e ⟨m - 2, by omega⟩).1; omega
      obtain ⟨w, hw, hwm⟩ := hll
      rcases hw with ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
      have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) (G.ne_of_adj huy) hwu hwy
      have hmm : (e ⟨m - 1, by omega⟩).1 ∈ ({u, y} : Finset V) := by
        rw [← hnw, mem_neighborFinset]; exact hwm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmm
      have hu_eq : u = (e ⟨m - 1, by omega⟩).1 := by
        rcases hmm with h | h
        · exact h.symm
        · exfalso; exact (e ⟨m - 1, by omega⟩).2 (h ▸ Or.inr (⟨hdy, u, w, huy.symm, hwy.symm, hwu.symm, hu3, hdw⟩ : isLeafApex G y))
      obtain ⟨z, hz1, hz2⟩ := hnobarb (e ⟨m - 2, by omega⟩).1 (e ⟨m - 1, by omega⟩).1 h_m2_m1 h3 hdm1
      have hw_lf : isLeafApex G w := ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
      have hy_lf : isLeafApex G y := ⟨hdy, u, w, huy.symm, hwy.symm, hwu.symm, hu3, hdw⟩
      have hne_w : w ≠ (e ⟨m - 2, by omega⟩).1 := fun h => (e ⟨m - 2, by omega⟩).2 (h ▸ Or.inr hw_lf)
      have hne_y : y ≠ (e ⟨m - 2, by omega⟩).1 := fun h => (e ⟨m - 2, by omega⟩).2 (h ▸ Or.inr hy_lf)
      have hnu := neighborFinset_eq_triple_of_deg_eq_three G hu3 hne_w.symm hne_y.symm (G.ne_of_adj hwy) (hu_eq ▸ h_m2_m1.symm) hwu.symm huy
      have hmz : z ∈ ({(e ⟨m - 2, by omega⟩).1, w, y} : Finset V) := by
        rw [← hnu, mem_neighborFinset]; exact hu_eq ▸ hz2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmz
      rcases hmz with rfl | rfl | rfl
      · exact G.ne_of_adj hz1 rfl
      · have hm2' : (e ⟨m - 2, by omega⟩).1 ∈ ({u, y} : Finset V) := by
          rw [← hnw, mem_neighborFinset]; exact hz1.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
        rcases hm2' with h | h
        · have := congrArg Fin.val (e.injective (Subtype.ext (h.trans hu_eq))); dsimp at this; omega
        · exact hne_y h.symm
      · have hny' := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdy) (G.ne_of_adj hwu.symm) huy.symm hwy.symm
        have hm2' : (e ⟨m - 2, by omega⟩).1 ∈ ({u, w} : Finset V) := by
          rw [← hny', mem_neighborFinset]; exact hz1.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm2'
        rcases hm2' with h | h
        · have := congrArg Fin.val (e.injective (Subtype.ext (h.trans hu_eq))); dsimp at this; omega
        · exact hne_w h.symm
    constructor
    · cases h : inl (m - 2)
      · rfl
      · exfalso
        obtain ⟨hm', w, hw, hw1, hw2⟩ := (hinl_iff (m - 2)).mp h
        have ⟨hd', _⟩ := hdeg_spine_of_inl (m - 2) hm' w hw hw1 hw2
        omega
    · cases h : inl (m - 3)
      · rfl
      · exfalso
        obtain ⟨hm', w, hw, hw1, hw2⟩ := (hinl_iff (m - 3)).mp h
        have ⟨_, hd'⟩ := hdeg_spine_of_inl (m - 3) hm' w hw hw1 hw2
        have hidx : (⟨m - 3 + 1, hm'⟩ : Fin m) = ⟨m - 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hd'
        omega
  -- Define sc and the coloring c : V → Fin 4
  let sc : ℕ → Fin 3 := spineCol inl (leaf0 || inl 0)
  let pick0 : V → Prop := fun x =>
    ∃ h : ∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨0, by omega⟩).1, x = Classical.choose h
  let pickLast : V → Prop := fun x =>
    ∃ h : ∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨m - 1, by omega⟩).1, x = Classical.choose h
  let fin3To4 : Fin 3 → Fin 4 := fun x => ⟨x.val, by omega⟩
  let c : V → Fin 4 := fun x =>
    if hx : ¬ isApex G x then
      fin3To4 (sc (e.symm ⟨x, hx⟩).val)
    else if hin : isInlineApex G x then
      if sc (Classical.choose (hinline_idx x hin)) = 0 then 3 else 0
    else
      if G.Adj x (e ⟨0, by omega⟩).1 then
        if pick0 x then 0 else 2
      else
        if sc (m - 1) = 0 then
          if pickLast x then fin3To4 (other12 (sc (m - 2))) else 3
        else
          if pickLast x then 0 else fin3To4 (other12 (sc (m - 1)))
  -- Helper lemmas for c on each vertex type
  have hc_spine : ∀ i : Fin m, c (e i).1 = fin3To4 (sc i.val) := by
    intro i
    simp [c, (e i).2]
  have hc_inline : ∀ (w : V) (hw : isInlineApex G w) (i : ℕ) (hi : i + 1 < m),
      G.Adj w (e ⟨i, by omega⟩).1 → G.Adj w (e ⟨i + 1, hi⟩).1 →
      c w = if sc i = 0 then 3 else 0 := by
    intro w hw i hi hwi hwi1
    have hna : ¬ (¬ isApex G w) := fun h => h (Or.inl hw)
    simp only [c, hna, hw, ↓reduceDIte]
    have hspec := Classical.choose_spec (hinline_idx w hw)
    obtain ⟨hchi, h1, h2⟩ := hspec
    have heq : Classical.choose (hinline_idx w hw) = i :=
      hinline_idx_unique w hw _ i hchi hi h1 h2 hwi hwi1
    rw [heq]
  have hc_leaf0 : ∀ (w : V), isLeafApex G w → G.Adj w (e ⟨0, by omega⟩).1 →
      c w = if pick0 w then 0 else 2 := by
    intro w hw hw0
    have hna : ¬ (¬ isApex G w) := fun h => h (Or.inr hw)
    have hni : ¬ isInlineApex G w := fun hi => not_inline_and_leaf G ⟨hi, hw⟩
    simp only [c, hna, hni, hw0, ↓reduceDIte, ↓reduceIte]
  have hc_leafLast : ∀ (w : V), isLeafApex G w → G.Adj w (e ⟨m - 1, by omega⟩).1 →
      c w = if sc (m - 1) = 0 then
        if pickLast w then fin3To4 (other12 (sc (m - 2))) else 3
      else
        if pickLast w then 0 else fin3To4 (other12 (sc (m - 1))) := by
    intro w hw hwm
    have hna : ¬ (¬ isApex G w) := fun h => h (Or.inr hw)
    have hni : ¬ isInlineApex G w := fun hi => not_inline_and_leaf G ⟨hi, hw⟩
    have hn0 : ¬ G.Adj w (e ⟨0, by omega⟩).1 := by
      intro h0
      rcases hleaf_end w hw with ⟨_, hu⟩ | ⟨_, hu⟩
      · have := hu ⟨m - 1, by omega⟩ hwm; dsimp at this; omega
      · have := hu ⟨0, by omega⟩ h0; dsimp at this; omega
    simp only [c, hna, hni, hn0, ↓reduceDIte, ↓reduceIte]
  -- Two distinct leaf apices at the same endpoint cannot both satisfy pick0 / pickLast, and cannot both fail it!
  have hleaf_pair0 : ∀ w1 w2, isLeafApex G w1 → isLeafApex G w2 →
      G.Adj w1 (e ⟨0, by omega⟩).1 → G.Adj w2 (e ⟨0, by omega⟩).1 → w1 ≠ w2 →
      (pick0 w1 ↔ ¬ pick0 w2) := by
    intro w1 w2 hw1 hw2 h1 h2 hne
    have hex : ∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨0, by omega⟩).1 := ⟨w1, hw1, h1⟩
    let w0 := Classical.choose hex
    have hw0_spec : isLeafApex G w0 ∧ G.Adj w0 (e ⟨0, by omega⟩).1 := Classical.choose_spec hex
    rcases hw0_spec.1 with ⟨hd0, u0, y0, h0u, h0y, huy, hu03, hdy0⟩
    have hnw0 := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd0) (G.ne_of_adj huy) h0u h0y
    have hm0 : (e ⟨0, by omega⟩).1 ∈ ({u0, y0} : Finset V) := by
      rw [← hnw0, mem_neighborFinset]; exact hw0_spec.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
    have hu0_eq : u0 = (e ⟨0, by omega⟩).1 := by
      rcases hm0 with h | h
      · exact h.symm
      · exfalso; exact (e ⟨0, by omega⟩).2 (h ▸ Or.inr (⟨hdy0, u0, w0, huy.symm, h0y.symm, h0u.symm, hu03, hd0⟩ : isLeafApex G y0))
    have h01 : G.Adj u0 (e ⟨1, by omega⟩).1 := hu0_eq ▸ (hspine_adj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl rfl)
    have hy0_lf : isLeafApex G y0 := ⟨hdy0, u0, w0, huy.symm, h0y.symm, h0u.symm, hu03, hd0⟩
    have hne_w01 : w0 ≠ (e ⟨1, by omega⟩).1 := fun h => (e ⟨1, by omega⟩).2 (h ▸ Or.inr hw0_spec.1)
    have hne_y01 : y0 ≠ (e ⟨1, by omega⟩).1 := fun h => (e ⟨1, by omega⟩).2 (h ▸ Or.inr hy0_lf)
    have hnu := neighborFinset_eq_triple_of_deg_eq_three G hu03 hne_w01.symm hne_y01.symm (G.ne_of_adj h0y) h01 h0u.symm huy
    have h_only : ∀ w, isLeafApex G w → G.Adj w (e ⟨0, by omega⟩).1 → w = w0 ∨ w = y0 := by
      intro w hw hwa
      have hmw : w ∈ ({(e ⟨1, by omega⟩).1, w0, y0} : Finset V) := by
        rw [← hnu, mem_neighborFinset]; exact hu0_eq ▸ hwa.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmw
      rcases hmw with rfl | rfl | rfl
      · exact absurd (Or.inr hw) (e ⟨1, by omega⟩).2
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1' := h_only w1 hw1 h1
    have h2' := h_only w2 hw2 h2
    constructor
    · rintro ⟨_, rfl⟩ ⟨_, h2eq⟩
      exact hne h2eq.symm
    · intro hnp2
      refine ⟨hex, ?_⟩
      rcases h1' with rfl | rfl
      · rfl
      · rcases h2' with rfl | rfl
        · exfalso; exact hnp2 ⟨hex, rfl⟩
        · exact absurd rfl hne
  have hleaf_pairLast : ∀ w1 w2, isLeafApex G w1 → isLeafApex G w2 →
      G.Adj w1 (e ⟨m - 1, by omega⟩).1 → G.Adj w2 (e ⟨m - 1, by omega⟩).1 → w1 ≠ w2 →
      (pickLast w1 ↔ ¬ pickLast w2) := by
    intro w1 w2 hw1 hw2 h1 h2 hne
    have hex : ∃ w : V, isLeafApex G w ∧ G.Adj w (e ⟨m - 1, by omega⟩).1 := ⟨w1, hw1, h1⟩
    let w0 := Classical.choose hex
    have hw0_spec : isLeafApex G w0 ∧ G.Adj w0 (e ⟨m - 1, by omega⟩).1 := Classical.choose_spec hex
    rcases hw0_spec.1 with ⟨hd0, u0, y0, h0u, h0y, huy, hu03, hdy0⟩
    have hnw0 := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hd0) (G.ne_of_adj huy) h0u h0y
    have hmm : (e ⟨m - 1, by omega⟩).1 ∈ ({u0, y0} : Finset V) := by
      rw [← hnw0, mem_neighborFinset]; exact hw0_spec.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmm
    have hu0_eq : u0 = (e ⟨m - 1, by omega⟩).1 := by
      rcases hmm with h | h
      · exact h.symm
      · exfalso; exact (e ⟨m - 1, by omega⟩).2 (h ▸ Or.inr (⟨hdy0, u0, w0, huy.symm, h0y.symm, h0u.symm, hu03, hd0⟩ : isLeafApex G y0))
    have h_m2 : G.Adj u0 (e ⟨m - 2, by omega⟩).1 :=
      hu0_eq ▸ (hspine_adj ⟨m - 1, by omega⟩ ⟨m - 2, by omega⟩).mpr (Or.inr (by dsimp; omega))
    have hy0_lf : isLeafApex G y0 := ⟨hdy0, u0, w0, huy.symm, h0y.symm, h0u.symm, hu03, hd0⟩
    have hne_w0 : w0 ≠ (e ⟨m - 2, by omega⟩).1 := fun h => (e ⟨m - 2, by omega⟩).2 (h ▸ Or.inr hw0_spec.1)
    have hne_y0 : y0 ≠ (e ⟨m - 2, by omega⟩).1 := fun h => (e ⟨m - 2, by omega⟩).2 (h ▸ Or.inr hy0_lf)
    have hnu := neighborFinset_eq_triple_of_deg_eq_three G hu03 hne_w0.symm hne_y0.symm (G.ne_of_adj h0y) h_m2 h0u.symm huy
    have h_only : ∀ w, isLeafApex G w → G.Adj w (e ⟨m - 1, by omega⟩).1 → w = w0 ∨ w = y0 := by
      intro w hw hwa
      have hmw : w ∈ ({(e ⟨m - 2, by omega⟩).1, w0, y0} : Finset V) := by
        rw [← hnu, mem_neighborFinset]; exact hu0_eq ▸ hwa.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmw
      rcases hmw with rfl | rfl | rfl
      · exact absurd (Or.inr hw) (e ⟨m - 2, by omega⟩).2
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h1' := h_only w1 hw1 h1
    have h2' := h_only w2 hw2 h2
    constructor
    · rintro ⟨_, rfl⟩ ⟨_, h2eq⟩
      exact hne h2eq.symm
    · intro hnp2
      refine ⟨hex, ?_⟩
      rcases h1' with rfl | rfl
      · rfl
      · rcases h2' with rfl | rfl
        · exfalso; exact hnp2 ⟨hex, rfl⟩
        · exact absurd rfl hne
  -- 1-Lipschitz potential pos : V → ℤ for distance > 4 checks!
  let pos : V → ℤ := fun x =>
    if hx : ¬ isApex G x then
      ((e.symm ⟨x, hx⟩).val : ℤ)
    else if hin : isInlineApex G x then
      ((Classical.choose (hinline_idx x hin) : ℕ) : ℤ)
    else if G.Adj x (e ⟨0, by omega⟩).1 then
      -1
    else
      (m : ℤ)
  have hpos_spine : ∀ i : Fin m, pos (e i).1 = (i.val : ℤ) := by
    intro i; simp [pos, (e i).2]
  have hpos_inline : ∀ (w : V) (hw : isInlineApex G w) (i : ℕ) (hi : i + 1 < m),
      G.Adj w (e ⟨i, by omega⟩).1 → G.Adj w (e ⟨i + 1, hi⟩).1 → pos w = (i : ℤ) := by
    intro w hw i hi h1 h2
    have hna : ¬ (¬ isApex G w) := fun h => h (Or.inl hw)
    simp only [pos, hna, hw, ↓reduceDIte]
    have hspec := Classical.choose_spec (hinline_idx w hw)
    have heq := hinline_idx_unique w hw _ i hspec.1 hi hspec.2.1 hspec.2.2 h1 h2
    rw [heq]
  have hpos_adj : ∀ a b : V, G.Adj a b → (pos a - pos b).natAbs ≤ 1 := by
    have hsym : ∀ a b : V, G.Adj a b →
        (¬ isApex G a → (pos a - pos b).natAbs ≤ 1) ∧
        (isInlineApex G a → (pos a - pos b).natAbs ≤ 1) ∧
        (isLeafApex G a → (pos a - pos b).natAbs ≤ 1) := by
      intro a b hab
      refine ⟨?_, ?_, ?_⟩
      · intro ha
        let ia := e.symm ⟨a, ha⟩
        have hea : (e ia).1 = a := congrArg Subtype.val (e.apply_symm_apply _)
        by_cases hb : ¬ isApex G b
        · let ib := e.symm ⟨b, hb⟩
          have heb : (e ib).1 = b := congrArg Subtype.val (e.apply_symm_apply _)
          have hstep := (hspine_adj ia ib).mp (by rw [hea, heb]; exact hab)
          rw [← hea, ← heb, hpos_spine, hpos_spine]
          omega
        · push Not at hb
          rcases hb with hbin | hblf
          · obtain ⟨i, hi, hbi, hbi1⟩ := hinline_idx b hbin
            have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hbin.1)
              (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hbi hbi1
            have hma : a ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
              rw [← hnb, mem_neighborFinset]; exact hab.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hma
            rw [hpos_inline b hbin i hi hbi hbi1]
            rcases hma with rfl | rfl
            · rw [hpos_spine]; dsimp; omega
            · rw [hpos_spine]; dsimp; omega
          · have hnb : ¬ (¬ isApex G b) := fun h => h (Or.inr hblf)
            have hni : ¬ isInlineApex G b := fun h => not_inline_and_leaf G ⟨h, hblf⟩
            rcases hleaf_end b hblf with ⟨hb0, hu0⟩ | ⟨hbm, hum⟩
            · have hia0 : ia.val = 0 := hu0 ia (hea.symm ▸ hab.symm)
              rw [← hea, hpos_spine, hia0]
              simp only [pos, hnb, hni, hb0, ↓reduceDIte, ↓reduceIte]
              omega
            · have hiam : ia.val = m - 1 := hum ia (hea.symm ▸ hab.symm)
              have hn0 : ¬ G.Adj b (e ⟨0, by omega⟩).1 := fun h0 => by
                have := hum ⟨0, by omega⟩ h0; dsimp at this; omega
              rw [← hea, hpos_spine, hiam]
              simp only [pos, hnb, hni, hn0, ↓reduceDIte, ↓reduceIte]
              omega
      · intro hain
        obtain ⟨i, hi, hai, hai1⟩ := hinline_idx a hain
        have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
          (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hai hai1
        have hmb : b ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
          rw [← hna, mem_neighborFinset]; exact hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
        rw [hpos_inline a hain i hi hai hai1]
        rcases hmb with rfl | rfl
        · rw [hpos_spine]; dsimp; omega
        · rw [hpos_spine]; dsimp; omega
      · intro half
        have hna : ¬ (¬ isApex G a) := fun h => h (Or.inr half)
        have hni : ¬ isInlineApex G a := fun h => not_inline_and_leaf G ⟨h, half⟩
        by_cases hb : ¬ isApex G b
        · let ib := e.symm ⟨b, hb⟩
          have heb : (e ib).1 = b := congrArg Subtype.val (e.apply_symm_apply _)
          rcases hleaf_end a half with ⟨ha0, hu0⟩ | ⟨ham, hum⟩
          · have hib0 : ib.val = 0 := hu0 ib (heb.symm ▸ hab)
            rw [← heb, hpos_spine, hib0]
            simp only [pos, hna, hni, ha0, ↓reduceDIte, ↓reduceIte]
            omega
          · have hibm : ib.val = m - 1 := hum ib (heb.symm ▸ hab)
            have hn0 : ¬ G.Adj a (e ⟨0, by omega⟩).1 := fun h0 => by
              have := hum ⟨0, by omega⟩ h0; dsimp at this; omega
            rw [← heb, hpos_spine, hibm]
            simp only [pos, hna, hni, hn0, ↓reduceDIte, ↓reduceIte]
            omega
        · -- b is also a leaf apex at the same endpoint!
          push Not at hb
          rcases hb with hbin | hblf
          · exfalso
            obtain ⟨i, hi, hbi, hbi1⟩ := hinline_idx b hbin
            have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hbin.1)
              (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hbi hbi1
            have hma : a ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
              rw [← hnb, mem_neighborFinset]; exact hab.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hma
            rcases hma with h | h
            · exact (e ⟨i, by omega⟩).2 (h ▸ Or.inr half)
            · exact (e ⟨i + 1, hi⟩).2 (h ▸ Or.inr half)
          · have hnb : ¬ (¬ isApex G b) := fun h => h (Or.inr hblf)
            have hnib : ¬ isInlineApex G b := fun h => not_inline_and_leaf G ⟨h, hblf⟩
            rcases half with ⟨hda, ua, ya, hau, hay, huy, hua3, hdya⟩
            have hnwa := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hda) (G.ne_of_adj huy) hau hay
            have hmb : b ∈ ({ua, ya} : Finset V) := by rw [← hnwa, mem_neighborFinset]; exact hab
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
            rcases hmb with rfl | rfl
            · exact absurd (Or.inr hblf) (not_apex_of_deg_three G hua3)
            · -- a and b share neighbor ua, so they attach to the same endpoint!
              have hsame : G.Adj a (e ⟨0, by omega⟩).1 ↔ G.Adj b (e ⟨0, by omega⟩).1 := by
                have hu_nax := not_apex_of_deg_three G hua3
                let iu := e.symm ⟨ua, hu_nax⟩
                have heu : (e iu).1 = ua := congrArg Subtype.val (e.apply_symm_apply _)
                rcases hleaf_end a ⟨hda, ua, b, hau, hay, huy, hua3, hdya⟩ with ⟨ha0, hua0⟩ | ⟨ham, huam⟩
                · have hiu0 : iu.val = 0 := hua0 iu (heu.symm ▸ hau)
                  have he0 : ua = (e ⟨0, by omega⟩).1 := by
                    have hiu' : iu = ⟨0, by omega⟩ := Fin.ext hiu0
                    exact heu.symm.trans (congrArg (fun k => (e k).1) hiu')
                  exact ⟨fun _ => he0 ▸ huy.symm, fun _ => ha0⟩
                · have hium : iu.val = m - 1 := huam iu (heu.symm ▸ hau)
                  have hem : ua = (e ⟨m - 1, by omega⟩).1 := by
                    have hiu' : iu = ⟨m - 1, by omega⟩ := Fin.ext hium
                    exact heu.symm.trans (congrArg (fun k => (e k).1) hiu')
                  have hn0a : ¬ G.Adj a (e ⟨0, by omega⟩).1 := fun h => by
                    have := huam ⟨0, by omega⟩ h; dsimp at this; omega
                  have hn0b : ¬ G.Adj b (e ⟨0, by omega⟩).1 := fun h => by
                    rcases hleaf_end b hblf with ⟨_, hub0⟩ | ⟨_, hubm⟩
                    · have := hub0 ⟨m - 1, by omega⟩ (hem ▸ huy.symm); dsimp at this; omega
                    · have := hubm ⟨0, by omega⟩ h; dsimp at this; omega
                  exact ⟨fun h => absurd h hn0a, fun h => absurd h hn0b⟩
              simp only [pos, hna, hni, hnb, hnib, ↓reduceDIte]
              by_cases h0 : G.Adj a (e ⟨0, by omega⟩).1
              · have h0b : G.Adj b (e ⟨0, by omega⟩).1 := hsame.mp h0
                simp only [h0, h0b, ↓reduceIte]; omega
              · have h0b : ¬ G.Adj b (e ⟨0, by omega⟩).1 := fun h => h0 (hsame.mpr h)
                simp only [h0, h0b, ↓reduceIte]; omega
    intro a b hab
    by_cases ha : ¬ isApex G a
    · exact (hsym a b hab).1 ha
    · push Not at ha
      rcases ha with hain | half
      · exact (hsym a b hab).2.1 hain
      · exact (hsym a b hab).2.2 half
  -- Now verify the packing coloring condition for all p ≠ q with c p = c q!
  refine ⟨c, fun p q hpq hceq => ?_⟩
  have hsc_adj0 := spineCol_adj_zero inl (leaf0 || inl 0)
  have hsc_adjne := spineCol_adj_ne inl (leaf0 || inl 0)
  have hsc_d2ne := spineCol_dist2_ne inl (leaf0 || inl 0) (fun k hk => (hinl_sep k hk).1) hstart1
  have hsc_inl_succ := spineCol_inl_succ_ne_zero inl (leaf0 || inl 0)
  have hsc_no3 : ∀ {i}, inl i = true → sc (i + 3) ≠ 0 := fun hi => spineCol_no_three_gap3 inl (leaf0 || inl 0) hinl_sep hi
  -- Helper: check color = 0 -> just need ¬ G.Adj p q!
  by_cases hcp0 : c p = 0
  · rw [hcp0]
    simp only [↓reduceIte]
    refine one_lt_edist_of_not_adj G hpq (fun hadj => ?_)
    have hcq0 : c q = 0 := hceq.symm.trans hcp0
    -- Case split on whether p is spine, inline, or leaf
    by_cases hp : ¬ isApex G p
    · let ip := e.symm ⟨p, hp⟩
      have hep : (e ip).1 = p := congrArg Subtype.val (e.apply_symm_apply _)
      have hsc_p : sc ip.val = 0 := by
        have := hc_spine ip; rw [hep, hcp0] at this
        ext; exact (congrArg Fin.val this).symm
      by_cases hq : ¬ isApex G q
      · let iq := e.symm ⟨q, hq⟩
        have heq : (e iq).1 = q := congrArg Subtype.val (e.apply_symm_apply _)
        have hsc_q : sc iq.val = 0 := by
          have := hc_spine iq; rw [heq, hcq0] at this
          ext; exact (congrArg Fin.val this).symm
        have hstep := (hspine_adj ip iq).mp (by rw [hep, heq]; exact hadj)
        rcases hstep with h | h
        · exact hsc_adj0 ip.val hsc_p (h.symm ▸ hsc_q)
        · exact hsc_adj0 iq.val hsc_q (h.symm ▸ hsc_p)
      · push Not at hq
        rcases hq with hqin | hqlf
        · obtain ⟨i, hi, hqi, hqi1⟩ := hinline_idx q hqin
          have hcq_in := hc_inline q hqin i hi hqi hqi1
          rw [hcq0] at hcq_in
          have hsci_ne0 : sc i ≠ 0 := by
            intro h0; rw [if_pos h0] at hcq_in; exact absurd hcq_in (by decide)
          have hnq := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hqin.1)
            (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hqi hqi1
          have hmp : p ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
            rw [← hnq, mem_neighborFinset]; exact hadj.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmp
          rcases hmp with h | h
          · have h1 : ip.val = i := by
              have := congrArg Fin.val (e.injective (Subtype.ext (hep.trans h))); dsimp at this; exact this
            exact hsci_ne0 (h1 ▸ hsc_p)
          · have h1 : ip.val = i + 1 := by
              have := congrArg Fin.val (e.injective (Subtype.ext (hep.trans h))); dsimp at this; exact this
            have hinli : inl i = true := (hinl_iff i).mpr ⟨hi, q, hqin, hqi, hqi1⟩
            exact hsc_inl_succ i hinli (h1 ▸ hsc_p)
        · rcases hleaf_end q hqlf with ⟨hq0, hu0⟩ | ⟨hqm, hum⟩
          · have hip0 : ip.val = 0 := hu0 ip (hep.symm ▸ hadj.symm)
            have hlf0 : leaf0 = true := hleaf0_iff.mpr ⟨q, hqlf, hq0⟩
            have hsc0 : sc 0 = 1 := by simp [sc, spineCol, hlf0]
            rw [hip0, hsc0] at hsc_p; exact absurd hsc_p (by decide)
          · have hipm : ip.val = m - 1 := hum ip (hep.symm ▸ hadj.symm)
            have hscm0 : sc (m - 1) = 0 := hipm ▸ hsc_p
            have hcq_lf := hc_leafLast q hqlf hqm
            rw [hcq0, if_pos hscm0] at hcq_lf
            split_ifs at hcq_lf
            · have hne0 := other12_ne_zero (sc (m - 2))
              have hv := congrArg Fin.val hcq_lf
              simp [fin3To4] at hv
              exact hne0 (Fin.ext hv.symm)
            · exact absurd hcq_lf (by decide)
    · push Not at hp
      rcases hp with hpin | hplf
      · obtain ⟨i, hi, hpi, hpi1⟩ := hinline_idx p hpin
        have hcp_in := hc_inline p hpin i hi hpi hpi1
        rw [hcp0] at hcp_in
        have hsci_ne0 : sc i ≠ 0 := by
          intro h0; rw [if_pos h0] at hcp_in; exact absurd hcp_in (by decide)
        have hnp := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hpin.1)
          (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hpi hpi1
        have hmq : q ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
          rw [← hnp, mem_neighborFinset]; exact hadj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmq
        rcases hmq with h | h
        · have := hc_spine ⟨i, by omega⟩; rw [← h, hcq0] at this
          exact hsci_ne0 (Fin.ext (congrArg Fin.val this).symm)
        · have := hc_spine ⟨i + 1, hi⟩; rw [← h, hcq0] at this
          have hinli : inl i = true := (hinl_iff i).mpr ⟨hi, p, hpin, hpi, hpi1⟩
          exact hsc_inl_succ i hinli (Fin.ext (congrArg Fin.val this).symm)
      · -- p is a leaf apex with c p = 0
        by_cases hq : ¬ isApex G q
        · let iq := e.symm ⟨q, hq⟩
          have heq : (e iq).1 = q := congrArg Subtype.val (e.apply_symm_apply _)
          have hsc_q : sc iq.val = 0 := by
            have := hc_spine iq; rw [heq, hcq0] at this
            exact Fin.ext (congrArg Fin.val this).symm
          rcases hleaf_end p hplf with ⟨hp0, hu0⟩ | ⟨hpm, hum⟩
          · have hiq0 : iq.val = 0 := hu0 iq (heq.symm ▸ hadj)
            have hlf0 : leaf0 = true := hleaf0_iff.mpr ⟨p, hplf, hp0⟩
            have hsc0 : sc 0 = 1 := by simp [sc, spineCol, hlf0]
            rw [hiq0, hsc0] at hsc_q; exact absurd hsc_q (by decide)
          · have hiqm : iq.val = m - 1 := hum iq (heq.symm ▸ hadj)
            have hscm0 : sc (m - 1) = 0 := hiqm ▸ hsc_q
            have hcp_lf := hc_leafLast p hplf hpm
            rw [hcp0, if_pos hscm0] at hcp_lf
            split_ifs at hcp_lf
            · exact other12_ne_zero (sc (m - 2)) (Fin.ext (congrArg Fin.val hcp_lf).symm)
            · exact absurd hcp_lf (by decide)
        · push Not at hq
          rcases hq with hqin | hqlf
          · obtain ⟨i, hi, hqi, hqi1⟩ := hinline_idx q hqin
            have hnq := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hqin.1)
              (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hqi hqi1
            have hmp : p ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
              rw [← hnq, mem_neighborFinset]; exact hadj.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmp
            rcases hmp with h | h
            · exact (e ⟨i, by omega⟩).2 (h ▸ Or.inr hplf)
            · exact (e ⟨i + 1, hi⟩).2 (h ▸ Or.inr hplf)
          · -- p and q are both leaf apices and adjacent -> same endpoint!
            rcases hleaf_end p hplf with ⟨hp0, hu0⟩ | ⟨hpm, hum⟩
            · rcases hleaf_end q hqlf with ⟨hq0, _⟩ | ⟨hqm, humq⟩
              · have hp_pick : pick0 p := by
                  have := hc_leaf0 p hplf hp0; rw [hcp0] at this
                  by_contra hnp; rw [if_neg hnp] at this; exact absurd this (by decide)
                have hq_pick : pick0 q := by
                  have := hc_leaf0 q hqlf hq0; rw [hcq0] at this
                  by_contra hnq; rw [if_neg hnq] at this; exact absurd this (by decide)
                exact (hleaf_pair0 p q hplf hqlf hp0 hq0 hpq).mp hp_pick hq_pick
              · have h := hpos_adj p q hadj
                have hnp : ¬ (¬ isApex G p) := fun x => x (Or.inr hplf)
                have hnip : ¬ isInlineApex G p := fun x => not_inline_and_leaf G ⟨x, hplf⟩
                have hnq : ¬ (¬ isApex G q) := fun x => x (Or.inr hqlf)
                have hniq : ¬ isInlineApex G q := fun x => not_inline_and_leaf G ⟨x, hqlf⟩
                have hn0q : ¬ G.Adj q (e ⟨0, by omega⟩).1 := fun x => by
                  have := humq ⟨0, by omega⟩ x; dsimp at this; omega
                simp only [pos, hnp, hnip, hnq, hniq, hp0, hn0q, ↓reduceDIte, ↓reduceIte] at h
                omega
            · rcases hleaf_end q hqlf with ⟨hq0, _⟩ | ⟨hqm, _⟩
              · have h := hpos_adj p q hadj
                have hnp : ¬ (¬ isApex G p) := fun x => x (Or.inr hplf)
                have hnip : ¬ isInlineApex G p := fun x => not_inline_and_leaf G ⟨x, hplf⟩
                have hnq : ¬ (¬ isApex G q) := fun x => x (Or.inr hqlf)
                have hniq : ¬ isInlineApex G q := fun x => not_inline_and_leaf G ⟨x, hqlf⟩
                have hn0p : ¬ G.Adj p (e ⟨0, by omega⟩).1 := fun x => by
                  have := hum ⟨0, by omega⟩ x; dsimp at this; omega
                simp only [pos, hnp, hnip, hnq, hniq, hq0, hn0p, ↓reduceDIte, ↓reduceIte] at h
                omega
              · by_cases hscm0 : sc (m - 1) = 0
                · have := hc_leafLast p hplf hpm; rw [hcp0, if_pos hscm0] at this
                  split_ifs at this
                  · exact other12_ne_zero (sc (m - 2)) (Fin.ext (congrArg Fin.val this).symm)
                  · exact absurd this (by decide)
                · have hp_pick : pickLast p := by
                    have := hc_leafLast p hplf hpm; rw [hcp0, if_neg hscm0] at this
                    by_contra hnp; rw [if_neg hnp] at this
                    exact other12_ne_zero (sc (m - 1)) (Fin.ext (congrArg Fin.val this).symm)
                  have hq_pick : pickLast q := by
                    have := hc_leafLast q hqlf hqm; rw [hcq0, if_neg hscm0] at this
                    by_contra hnq; rw [if_neg hnq] at this
                    exact other12_ne_zero (sc (m - 1)) (Fin.ext (congrArg Fin.val this).symm)
                  exact (hleaf_pairLast p q hplf hqlf hpm hqm hpq).mp hp_pick hq_pick
  -- Next: c p = 3 -> prove 4 < G.edist p q using pos!
  · by_cases hcp3 : c p = 3
    · rw [if_neg hcp0, if_pos hcp3]
      have hcq3 : c q = 3 := hceq.symm.trans hcp3
      -- Any vertex with c x = 3 is EITHER an inline apex on (i, i+1) with sc i = 0,
      -- OR the unique non-pickLast leaf apex at m - 1 with sc (m - 1) = 0!
      have hclass3 : ∀ x, c x = 3 →
          (∃ (i : ℕ) (hi : i + 1 < m), isInlineApex G x ∧ G.Adj x (e ⟨i, by omega⟩).1 ∧
            G.Adj x (e ⟨i + 1, hi⟩).1 ∧ sc i = 0) ∨
          (isLeafApex G x ∧ G.Adj x (e ⟨m - 1, by omega⟩).1 ∧ ¬ pickLast x ∧ sc (m - 1) = 0) := by
        intro x hx3
        by_cases hx : ¬ isApex G x
        · exfalso
          let ix := e.symm ⟨x, hx⟩
          have hex : (e ix).1 = x := congrArg Subtype.val (e.apply_symm_apply _)
          have := hc_spine ix; rw [hex, hx3] at this
          have hv := congrArg Fin.val this
          simp [fin3To4] at hv; omega
        · push Not at hx
          rcases hx with hxin | hxlf
          · left
            obtain ⟨i, hi, h1, h2⟩ := hinline_idx x hxin
            have hcx := hc_inline x hxin i hi h1 h2
            rw [hx3] at hcx
            have hsci : sc i = 0 := by
              by_contra hne0; rw [if_neg hne0] at hcx; exact absurd hcx (by decide)
            exact ⟨i, hi, hxin, h1, h2, hsci⟩
          · right
            rcases hleaf_end x hxlf with ⟨hx0, _⟩ | ⟨hxm, _⟩
            · exfalso
              have := hc_leaf0 x hxlf hx0; rw [hx3] at this
              split_ifs at this <;> exact absurd this (by decide)
            · have hcx := hc_leafLast x hxlf hxm; rw [hx3] at hcx
              by_cases hscm0 : sc (m - 1) = 0
              · rw [if_pos hscm0] at hcx
                have hnp : ¬ pickLast x := by
                  intro hp; rw [if_pos hp] at hcx
                  have hv := congrArg Fin.val hcx; simp [fin3To4] at hv; omega
                exact ⟨hxlf, hxm, hnp, hscm0⟩
              · exfalso
                rw [if_neg hscm0] at hcx
                split_ifs at hcx
                · exact absurd hcx (by decide)
                · have hv := congrArg Fin.val hcx; simp [fin3To4] at hv; omega
      have h_in_in : ∀ (a b : V) (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m),
          isInlineApex G a → G.Adj a (e ⟨i, by omega⟩).1 → G.Adj a (e ⟨i + 1, hi⟩).1 → sc i = 0 →
          isInlineApex G b → G.Adj b (e ⟨j, by omega⟩).1 → G.Adj b (e ⟨j + 1, hj⟩).1 → sc j = 0 →
          i < j → (4 : ℕ∞) < G.edist a b := by
        intro a b i j hi hj hain hai hai1 hsci hbin hbj hbj1 hscj hij
        have hinli : inl i = true := (hinl_iff i).mpr ⟨hi, a, hain, hai, hai1⟩
        have hinlj : inl j = true := (hinl_iff j).mpr ⟨hj, b, hbin, hbj, hbj1⟩
        have ⟨hs1, hs2⟩ := hinl_sep i hinli
        have hij3 : i + 3 ≤ j := by
          by_contra hlt
          have hcases : j = i + 1 ∨ j = i + 2 := by omega
          rcases hcases with rfl | rfl
          · rw [hs1] at hinlj; exact Bool.noConfusion hinlj
          · rw [hs2] at hinlj; exact Bool.noConfusion hinlj
        have hij4 : i + 4 ≤ j := by
          by_contra hlt
          have hjeq : j = i + 3 := by omega
          exact hsc_no3 hinli (hjeq ▸ hscj)
        have hab_ne : a ≠ b := fun h => by
          have := hinline_idx_unique a hain i j hi hj hai hai1 (h ▸ hbj) (h ▸ hbj1); omega
        have hab_nadj : ¬ G.Adj a b := by
          intro hadj
          have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
            (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hai hai1
          have hmb : b ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
            rw [← hna, mem_neighborFinset]; exact hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
          rcases hmb with h | h
          · exact (e ⟨i, by omega⟩).2 (h ▸ Or.inl hbin)
          · exact (e ⟨i + 1, hi⟩).2 (h ▸ Or.inl hbin)
        refine edist_gt_four_of_walk_ge_five G (fun w => ?_)
        obtain ⟨u1, v1, hau1, hv1b, q, hqlen⟩ := walk_peel_both hab_ne hab_nadj w
        have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
          (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hai hai1
        have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hbin.1)
          (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hbj hbj1
        have hmu1 : u1 ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
          rw [← hna, mem_neighborFinset]; exact hau1
        have hmv1 : v1 ∈ ({(e ⟨j, by omega⟩).1, (e ⟨j + 1, hj⟩).1} : Finset V) := by
          rw [← hnb, mem_neighborFinset]; exact hv1b.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmu1 hmv1
        have hpot := natAbs_sub_le_walk_length pos hpos_adj q
        have hpu : pos u1 = (i : ℤ) ∨ pos u1 = (i + 1 : ℤ) := by
          rcases hmu1 with hu | hu
          · left; rw [hu, hpos_spine]
          · right; rw [hu, hpos_spine]; push_cast; rfl
        have hpv : pos v1 = (j : ℤ) ∨ pos v1 = (j + 1 : ℤ) := by
          rcases hmv1 with hv | hv
          · left; rw [hv, hpos_spine]
          · right; rw [hv, hpos_spine]; push_cast; rfl
        omega
      have h_in_lf : ∀ (a b : V) (i : ℕ) (hi : i + 1 < m),
          isInlineApex G a → G.Adj a (e ⟨i, by omega⟩).1 → G.Adj a (e ⟨i + 1, hi⟩).1 → sc i = 0 →
          isLeafApex G b → G.Adj b (e ⟨m - 1, by omega⟩).1 → sc (m - 1) = 0 →
          (4 : ℕ∞) < G.edist a b := by
        intro a b i hi hain hai hai1 hsci hblf hbm hscm0
        have hinli : inl i = true := (hinl_iff i).mpr ⟨hi, a, hain, hai, hai1⟩
        have ⟨hnm2, hnm3⟩ := hleafLast_not_inl ⟨b, hblf, hbm⟩
        have hi_le : i + 4 ≤ m := by
          by_contra hlt
          have hcases : i = m - 2 ∨ i = m - 3 := by omega
          rcases hcases with rfl | rfl
          · rw [hnm2] at hinli; exact Bool.noConfusion hinli
          · rw [hnm3] at hinli; exact Bool.noConfusion hinli
        have hi5 : i + 5 ≤ m := by
          by_contra hlt
          have hieq : i + 3 = m - 1 := by omega
          exact hsc_no3 hinli (hieq ▸ hscm0)
        have hab_ne : a ≠ b := fun h => not_inline_and_leaf G ⟨hain, h ▸ hblf⟩
        have hab_nadj : ¬ G.Adj a b := by
          intro hadj
          have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
            (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hai hai1
          have hmb : b ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
            rw [← hna, mem_neighborFinset]; exact hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
          rcases hmb with h | h
          · exact (e ⟨i, by omega⟩).2 (h ▸ Or.inr hblf)
          · exact (e ⟨i + 1, hi⟩).2 (h ▸ Or.inr hblf)
        refine edist_gt_four_of_walk_ge_five G (fun w => ?_)
        obtain ⟨u1, v1, hau1, hv1b, q, hqlen⟩ := walk_peel_both hab_ne hab_nadj w
        have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
          (fun h => by have := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp at this; omega) hai hai1
        have hmu1 : u1 ∈ ({(e ⟨i, by omega⟩).1, (e ⟨i + 1, hi⟩).1} : Finset V) := by
          rw [← hna, mem_neighborFinset]; exact hau1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmu1
        have hpot := natAbs_sub_le_walk_length pos hpos_adj q
        -- pos v1 >= m - 1 (v1 is either e (m - 1) or the leaf partner at m - 1!)
        have hv1_pos : (m : ℤ) - 1 ≤ pos v1 := by
          by_cases hv1 : ¬ isApex G v1
          · let iv := e.symm ⟨v1, hv1⟩
            have hev : (e iv).1 = v1 := congrArg Subtype.val (e.apply_symm_apply _)
            rcases hleaf_end b hblf with ⟨_, hu0⟩ | ⟨_, hum⟩
            · exfalso; have := hu0 ⟨m - 1, by omega⟩ hbm; dsimp at this; omega
            · have hivm : iv.val = m - 1 := hum iv (hev.symm ▸ hv1b.symm)
              rw [← hev, hpos_spine, hivm]; omega
          · have h := hpos_adj v1 b hv1b
            have hnb : ¬ (¬ isApex G b) := fun x => x (Or.inr hblf)
            have hnib : ¬ isInlineApex G b := fun x => not_inline_and_leaf G ⟨x, hblf⟩
            have hn0b : ¬ G.Adj b (e ⟨0, by omega⟩).1 := fun x => by
              rcases hleaf_end b hblf with ⟨_, hu0⟩ | ⟨_, hum⟩
              · have := hu0 ⟨m - 1, by omega⟩ hbm; dsimp at this; omega
              · have := hum ⟨0, by omega⟩ x; dsimp at this; omega
            have hpb : pos b = (m : ℤ) := by simp only [pos, hnb, hnib, hn0b, ↓reduceDIte, ↓reduceIte]
            rw [hpb] at h; omega
        have hpu : pos u1 = (i : ℤ) ∨ pos u1 = (i + 1 : ℤ) := by
          rcases hmu1 with hu | hu
          · left; rw [hu, hpos_spine]
          · right; rw [hu, hpos_spine]; push_cast; rfl
        omega
      rcases hclass3 p hcp3 with ⟨i, hi, hpin, hpi, hpi1, hsci⟩ | ⟨hplf, hpm, hnpp, hscm0⟩
      · rcases hclass3 q hcq3 with ⟨j, hj, hqin, hqj, hqj1, hscj⟩ | ⟨hqlf, hqm, _, hscm0⟩
        · by_cases hij : i = j
          · exfalso
            subst hij
            have ⟨hdi, hdi1⟩ := hdeg_spine_of_inl i hi p hpin hpi hpi1
            have hadj_i := (hspine_adj ⟨i, by omega⟩ ⟨i + 1, hi⟩).mpr (Or.inl rfl)
            exact hpq (hnodiam _ _ hadj_i hdi hdi1 p q hpi.symm hpi1.symm hqj.symm hqj1.symm)
          · rcases lt_or_gt_of_ne hij with hlt | hgt
            · exact h_in_in p q i j hi hj hpin hpi hpi1 hsci hqin hqj hqj1 hscj hlt
            · rw [SimpleGraph.edist_comm]
              exact h_in_in q p j i hj hi hqin hqj hqj1 hscj hpin hpi hpi1 hsci hgt
        · exact h_in_lf p q i hi hpin hpi hpi1 hsci hqlf hqm hscm0
      · rcases hclass3 q hcq3 with ⟨j, hj, hqin, hqj, hqj1, hscj⟩ | ⟨hqlf, hqm, hnpq, _⟩
        · rw [SimpleGraph.edist_comm]
          exact h_in_lf q p j hj hqin hqj hqj1 hscj hplf hpm hscm0
        · exfalso
          exact hnpp ((hleaf_pairLast p q hplf hqlf hpm hqm hpq).mpr hnpq)
    -- Finally: c p ∈ {1, 2}! NO inline apex has color 1 or 2!
    · rw [if_neg hcp0, if_neg hcp3]
      have hcq0 : c q ≠ 0 := hceq ▸ hcp0
      have hcq3 : c q ≠ 3 := hceq ▸ hcp3
      have hnot_in : ∀ x, c x ≠ 0 → c x ≠ 3 → ¬ isInlineApex G x := by
        intro x hx0 hx3 hxin
        obtain ⟨i, hi, h1, h2⟩ := hinline_idx x hxin
        have := hc_inline x hxin i hi h1 h2
        split_ifs at this
        · exact hx3 this
        · exact hx0 this
      have hp_nin : ¬ isInlineApex G p := hnot_in p hcp0 hcp3
      have hq_nin : ¬ isInlineApex G q := hnot_in q hcq0 hcq3
      -- Helper: spine-leaf dist > 2
      have h_sp_lf : ∀ (a b : V), ¬ isApex G a → isLeafApex G b → c a = c b → c a ≠ 0 → c a ≠ 3 →
          (2 : ℕ∞) < G.edist a b := by
        intro a b ha hblf hab_c ha0 ha3
        let ia := e.symm ⟨a, ha⟩
        have hea : (e ia).1 = a := congrArg Subtype.val (e.apply_symm_apply _)
        have hca : c a = fin3To4 (sc ia.val) := by rw [← hea]; exact hc_spine ia
        have hsca_ne0 : sc ia.val ≠ 0 := by
          intro h0; rw [h0] at hca; exact ha0 hca
        refine two_lt_edist_of_no_short_path G (fun h => ha (h ▸ Or.inr hblf)) ?_ ?_
        · intro hadj
          rcases hleaf_end b hblf with ⟨hb0, hu0⟩ | ⟨hbm, hum⟩
          · have hia0 : ia.val = 0 := hu0 ia (hea.symm ▸ hadj.symm)
            have hlf0 : leaf0 = true := hleaf0_iff.mpr ⟨b, hblf, hb0⟩
            have hsc0 : sc 0 = 1 := by simp [sc, spineCol, hlf0]
            have hcb := hc_leaf0 b hblf hb0
            rw [hca, hia0, hsc0, hcb] at hab_c
            simp only [fin3To4] at hab_c; split_ifs at hab_c <;> (have hv := congrArg Fin.val hab_c; dsimp at hv; omega)
          · have hiam : ia.val = m - 1 := hum ia (hea.symm ▸ hadj.symm)
            have hcb := hc_leafLast b hblf hbm
            rw [hca, hiam, hcb] at hab_c
            by_cases hscm0 : sc (m - 1) = 0
            · exact hsca_ne0 (hiam.symm ▸ hscm0)
            · rw [if_neg hscm0] at hab_c
              split_ifs at hab_c
              · exact ha0 (by rw [hca, hiam]; exact hab_c)
              · exact other12_ne_self hscm0 (Fin.ext (congrArg Fin.val hab_c).symm)
        · rintro w ⟨haw, hwb⟩
          -- w is a neighbor of leaf apex b -> either b's spine endpoint u or b's leaf partner y (which is NOT adjacent to a!)
          rcases hblf with ⟨hdb, ub, yb, hbu, hby, huy, hub3, hdyb⟩
          have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdb) (G.ne_of_adj huy) hbu hby
          have hmw : w ∈ ({ub, yb} : Finset V) := by rw [← hnb, mem_neighborFinset]; exact hwb.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmw
          rcases hmw with hwu | hwy
          · -- w = ub (the spine endpoint of b), so a is adjacent to ub on the spine!
            rw [hwu] at haw
            have hub_nax := not_apex_of_deg_three G hub3
            let iub := e.symm ⟨ub, hub_nax⟩
            have heub : (e iub).1 = ub := congrArg Subtype.val (e.apply_symm_apply _)
            have hstep := (hspine_adj ia iub).mp (by rw [hea, heub]; exact haw)
            rcases hleaf_end b ⟨hdb, ub, yb, hbu, hby, huy, hub3, hdyb⟩ with ⟨hb0, hu0⟩ | ⟨hbm, hum⟩
            · have hiub0 : iub.val = 0 := hu0 iub (heub.symm ▸ hbu)
              have hia1 : ia.val = 1 := by omega
              have hlf0 : leaf0 = true := hleaf0_iff.mpr ⟨b, ⟨hdb, ub, yb, hbu, hby, huy, hub3, hdyb⟩, hb0⟩
              have hi0f : inl 0 = false := hleaf0_not_inl0 hlf0
              have hsc1 : sc 1 = 0 := by simp [sc, spineCol, hlf0, hi0f]
              exact hsca_ne0 (hia1.symm ▸ hsc1)
            · have hiubm : iub.val = m - 1 := hum iub (heub.symm ▸ hbu)
              have hiam2 : ia.val = m - 2 := by omega
              have hcb := hc_leafLast b ⟨hdb, ub, yb, hbu, hby, huy, hub3, hdyb⟩ hbm
              rw [hca, hiam2, hcb] at hab_c
              by_cases hscm0 : sc (m - 1) = 0
              · rw [if_pos hscm0] at hab_c
                split_ifs at hab_c
                · exact other12_ne_self (hiam2 ▸ hsca_ne0) (Fin.ext (congrArg Fin.val hab_c).symm)
                · exact ha3 (by rw [hca, hiam2]; exact hab_c)
              · -- Since sc (m - 1) ≠ 0 and inl (m - 2) = false, sc (m - 2) MUST be 0!
                have ⟨hnm2, _⟩ := hleafLast_not_inl ⟨b, ⟨hdb, ub, yb, hbu, hby, huy, hub3, hdyb⟩, hbm⟩
                have hscm2_0 : sc (m - 2) = 0 := by
                  by_contra hne0
                  apply hscm0
                  have hm_eq : m - 1 = (m - 3) + 2 := by omega
                  have hm2_eq : m - 2 = (m - 3) + 1 := by omega
                  change spineCol inl (leaf0 || inl 0) (m - 1) = 0
                  rw [hm_eq, spineCol_step, ← hm2_eq]
                  simp only [hnm2, Bool.false_eq_true, ↓reduceIte]
                  rw [if_neg hne0]
                exact hsca_ne0 (hiam2.symm ▸ hscm2_0)
          · -- w = yb (the leaf partner of b), whose only neighbors are ub and b -> a = ub!
            rw [hwy] at haw
            have hny := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdyb) (G.ne_of_adj hbu.symm) huy.symm hby.symm
            have hma : a ∈ ({ub, b} : Finset V) := by rw [← hny, mem_neighborFinset]; exact haw.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hma
            rcases hma with rfl | rfl
            · -- a = ub, so G.Adj a b, handled identically to the adj case!
              rcases hleaf_end b ⟨hdb, a, yb, hbu, hby, huy, hub3, hdyb⟩ with ⟨hb0, hu0⟩ | ⟨hbm, hum⟩
              · have hia0 : ia.val = 0 := hu0 ia (hea.symm ▸ hbu)
                have hlf0 : leaf0 = true := hleaf0_iff.mpr ⟨b, ⟨hdb, a, yb, hbu, hby, huy, hub3, hdyb⟩, hb0⟩
                have hsc0 : sc 0 = 1 := by simp [sc, spineCol, hlf0]
                have hcb := hc_leaf0 b ⟨hdb, a, yb, hbu, hby, huy, hub3, hdyb⟩ hb0
                rw [hca, hia0, hsc0, hcb] at hab_c
                simp only [fin3To4] at hab_c; split_ifs at hab_c <;> (have hv := congrArg Fin.val hab_c; dsimp at hv; omega)
              · have hiam : ia.val = m - 1 := hum ia (hea.symm ▸ hbu)
                have hcb := hc_leafLast b ⟨hdb, a, yb, hbu, hby, huy, hub3, hdyb⟩ hbm
                rw [hca, hiam, hcb] at hab_c
                by_cases hscm0 : sc (m - 1) = 0
                · exact hsca_ne0 (hiam.symm ▸ hscm0)
                · rw [if_neg hscm0] at hab_c
                  split_ifs at hab_c
                  · exact ha0 (by rw [hca, hiam]; exact hab_c)
                  · exact other12_ne_self hscm0 (Fin.ext (congrArg Fin.val hab_c).symm)
            · exact ha (Or.inr ⟨hdb, ub, yb, hbu, hby, huy, hub3, hdyb⟩)
      by_cases hp : ¬ isApex G p
      · by_cases hq : ¬ isApex G q
        · -- Both spine vertices!
          let ip := e.symm ⟨p, hp⟩
          let iq := e.symm ⟨q, hq⟩
          have hep : (e ip).1 = p := congrArg Subtype.val (e.apply_symm_apply _)
          have heq : (e iq).1 = q := congrArg Subtype.val (e.apply_symm_apply _)
          have hsc_eq : sc ip.val = sc iq.val := by
            have h1 := hc_spine ip; have h2 := hc_spine iq
            rw [hep] at h1; rw [heq] at h2
            rw [h1, h2] at hceq
            have hv := congrArg Fin.val hceq
            exact Fin.ext hv
          have hsc_ne0 : sc ip.val ≠ 0 := by
            intro h0; have h1 := hc_spine ip; rw [hep, h0] at h1; exact hcp0 (by simpa [fin3To4] using h1)
          have hne_i : ip ≠ iq := fun h => hpq (by rw [← hep, ← heq, h])
          have hdist_ge3 : ip.val + 2 < iq.val ∨ iq.val + 2 < ip.val := by
            by_contra hnot
            push Not at hnot
            have hval_ne : ip.val ≠ iq.val := fun h => hne_i (Fin.ext h)
            have hcases : iq.val = ip.val + 1 ∨ ip.val = iq.val + 1 ∨ iq.val = ip.val + 2 ∨ ip.val = iq.val + 2 := by omega
            rcases hcases with h | h | h | h
            · have := hsc_adjne ip.val hsc_ne0; rw [← h] at this; exact this hsc_eq.symm
            · have hne_q : sc iq.val ≠ 0 := fun h0 => hsc_ne0 (hsc_eq.trans h0)
              have := hsc_adjne iq.val hne_q; rw [← h] at this; exact this hsc_eq
            · have := hsc_d2ne ip.val hsc_ne0; rw [← h] at this; exact this hsc_eq.symm
            · have hne_q : sc iq.val ≠ 0 := fun h0 => hsc_ne0 (hsc_eq.trans h0)
              have := hsc_d2ne iq.val hne_q; rw [← h] at this; exact this hsc_eq
          rw [← hep, ← heq]
          refine no_short_path_spine_spine G (fun h => hne_i (e.injective h)) ?_ ?_
          · intro hadj; have := (hspine_adj ip iq).mp hadj; omega
          · rintro z ⟨h1, h2⟩
            let iz := e.symm z
            have hez : e iz = z := e.apply_symm_apply z
            have hz1 := (hspine_adj ip iz).mp (by rw [hez]; exact h1)
            have hz2 := (hspine_adj iz iq).mp (by rw [hez]; exact h2)
            omega
        · have hqlf : isLeafApex G q := by
            push Not at hq; rcases hq with h | h; exact absurd h hq_nin; exact h
          exact h_sp_lf p q hp hqlf hceq hcp0 hcp3
      · have hplf : isLeafApex G p := by
          push Not at hp; rcases hp with h | h; exact absurd h hp_nin; exact h
        by_cases hq : ¬ isApex G q
        · rw [SimpleGraph.edist_comm]
          exact h_sp_lf q p hq hplf hceq.symm hcq0 hcq3
        · have hqlf : isLeafApex G q := by
            push Not at hq; rcases hq with h | h; exact absurd h hq_nin; exact h
          -- Both leaf apices with color ∈ {1, 2} -> must be at OPPOSITE ends (0 and m - 1), and m >= 3 so dist >= 4 > 2!
          have hopp : (G.Adj p (e ⟨0, by omega⟩).1 ∧ G.Adj q (e ⟨m - 1, by omega⟩).1) ∨
              (G.Adj p (e ⟨m - 1, by omega⟩).1 ∧ G.Adj q (e ⟨0, by omega⟩).1) := by
            rcases hleaf_end p hplf with ⟨hp0, _⟩ | ⟨hpm, _⟩ <;>
              rcases hleaf_end q hqlf with ⟨hq0, _⟩ | ⟨hqm, _⟩
            · exfalso
              have hnp : ¬ pick0 p := by
                intro h; have := hc_leaf0 p hplf hp0; rw [if_pos h] at this; exact hcp0 this
              have hnq : ¬ pick0 q := by
                intro h; have := hc_leaf0 q hqlf hq0; rw [if_pos h] at this; exact hcq0 this
              exact hnp ((hleaf_pair0 p q hplf hqlf hp0 hq0 hpq).mpr hnq)
            · exact Or.inl ⟨hp0, hqm⟩
            · exact Or.inr ⟨hpm, hq0⟩
            · exfalso
              by_cases hscm0 : sc (m - 1) = 0
              · have hpp : pickLast p := by
                  by_contra h; have := hc_leafLast p hplf hpm; rw [if_pos hscm0, if_neg h] at this; exact hcp3 this
                have hpq' : pickLast q := by
                  by_contra h; have := hc_leafLast q hqlf hqm; rw [if_pos hscm0, if_neg h] at this; exact hcq3 this
                exact (hleaf_pairLast p q hplf hqlf hpm hqm hpq).mp hpp hpq'
              · have hnp : ¬ pickLast p := by
                  intro h; have := hc_leafLast p hplf hpm; rw [if_neg hscm0, if_pos h] at this; exact hcp0 this
                have hnq : ¬ pickLast q := by
                  intro h; have := hc_leafLast q hqlf hqm; rw [if_neg hscm0, if_pos h] at this; exact hcq0 this
                exact hnp ((hleaf_pairLast p q hplf hqlf hpm hqm hpq).mpr hnq)
          -- Use pos! pos p = -1, pos q = m (or vice versa), so |pos p - pos q| = m + 1 >= 4 > 2!
          by_contra hle
          push Not at hle
          have hne_top : G.edist p q ≠ ⊤ := ne_top_of_le_ne_top (by decide) hle
          obtain ⟨w, hw⟩ := G.exists_walk_of_edist_ne_top hne_top
          rw [← hw] at hle
          have hlen : w.length ≤ 2 := by exact_mod_cast hle
          have hpot := natAbs_sub_le_walk_length pos hpos_adj w
          have hnp : ¬ (¬ isApex G p) := fun x => x (Or.inr hplf)
          have hnq : ¬ (¬ isApex G q) := fun x => x (Or.inr hqlf)
          rcases hopp with ⟨hp0, hqm⟩ | ⟨hpm, hq0⟩
          · have hn0q : ¬ G.Adj q (e ⟨0, by omega⟩).1 := fun x => by
              rcases hleaf_end q hqlf with ⟨_, hu0⟩ | ⟨_, hum⟩
              · have := hu0 ⟨m - 1, by omega⟩ hqm; dsimp at this; omega
              · have := hum ⟨0, by omega⟩ x; dsimp at this; omega
            simp only [pos, hnp, hp_nin, hnq, hq_nin, hp0, hn0q, ↓reduceDIte, ↓reduceIte] at hpot
            omega
          · have hn0p : ¬ G.Adj p (e ⟨0, by omega⟩).1 := fun x => by
              rcases hleaf_end p hplf with ⟨_, hu0⟩ | ⟨_, hum⟩
              · have := hu0 ⟨m - 1, by omega⟩ hpm; dsimp at this; omega
              · have := hum ⟨0, by omega⟩ x; dsimp at this; omega
            simp only [pos, hnp, hp_nin, hnq, hq_nin, hq0, hn0p, ↓reduceDIte, ↓reduceIte] at hpot
            omega



private lemma color_connected_of_spine_cycle_ge6 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    {m : ℕ} (hm6 : 6 ≤ m) (e' : Fin m ≃ {x : V // ¬ isApex G x})
    (hcyc' : ∀ i j : Fin m, G.Adj (e' i).1 (e' j).1 ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val)
    (hno_leaf : ∀ w : V, ¬ isLeafApex G w)
    (w_init : V) (hw_init : isInlineApex G w_init)
    (hw_init0' : G.Adj w_init (e' ⟨0, by omega⟩).1)
    (hw_init1' : G.Adj w_init (e' ⟨1, by omega⟩).1)
    (hdeg_of_inl' : ∀ (a b : Fin m) (w : V), isInlineApex G w →
        G.Adj w (e' a).1 → G.Adj w (e' b).1 → a ≠ b →
        G.degree (e' a).1 = 3 ∧ G.degree (e' b).1 = 3)
    (hinline_not_last : ∀ w, isInlineApex G w →
        ∀ i : Fin m, G.Adj w (e' i).1 → G.Adj w (e' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 →
        i.val = 0 ∨ (3 ≤ i.val ∧ i.val + 2 < m))
    (hinline_idx : ∀ w, isInlineApex G w →
        ∃ (i : ℕ) (hi : i + 1 < m),
          G.Adj w (e' ⟨i, by omega⟩).1 ∧ G.Adj w (e' ⟨i + 1, hi⟩).1)
    (hinline_idx_unique : ∀ w, isInlineApex G w →
        ∀ (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m),
          G.Adj w (e' ⟨i, by omega⟩).1 → G.Adj w (e' ⟨i + 1, hi⟩).1 →
          G.Adj w (e' ⟨j, by omega⟩).1 → G.Adj w (e' ⟨j + 1, hj⟩).1 → i = j) :
    ∃ c : V → Fin 4, ∀ p q, p ≠ q → c p = c q →
      (if c p = 0 then (1 : ℕ∞) else if c p = 3 then 4 else 2) < G.edist p q := by
  classical
  let inl : ℕ → Bool := fun k =>
    decide (∃ (hk : k + 1 < m) (w : V),
      isInlineApex G w ∧ G.Adj w (e' ⟨k, by omega⟩).1 ∧ G.Adj w (e' ⟨k + 1, hk⟩).1)
  have hinl_iff : ∀ k, inl k = true ↔
      ∃ (hk : k + 1 < m) (w : V),
        isInlineApex G w ∧ G.Adj w (e' ⟨k, by omega⟩).1 ∧ G.Adj w (e' ⟨k + 1, hk⟩).1 := by
    intro k; simp [inl]
  have hinl0 : inl 0 = true := (hinl_iff 0).mpr ⟨by omega, w_init, hw_init, hw_init0', hw_init1'⟩
  have hinl_bounds : ∀ k, inl k = true → k = 0 ∨ (3 ≤ k ∧ k + 2 < m) := by
    intro k hk
    obtain ⟨hk1, w, hw, h1, h2⟩ := (hinl_iff k).mp hk
    have h2' : G.Adj w (e' ⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
      have : (⟨(k + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨k + 1, hk1⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hk1])
      rw [this]; exact h2
    exact hinline_not_last w hw ⟨k, by omega⟩ h1 h2'
  have hinl1_f : inl 1 = false := by
    cases h : inl 1
    · rfl
    · exfalso; have := hinl_bounds 1 h; omega
  have hinl2_f : inl 2 = false := by
    cases h : inl 2
    · rfl
    · exfalso; have := hinl_bounds 2 h; omega
  have hinl_m2_f : inl (m - 2) = false := by
    cases h : inl (m - 2)
    · rfl
    · exfalso; have := hinl_bounds (m - 2) h; omega
  have hinl_sep : ∀ k, inl k = true → inl (k + 1) = false ∧ inl (k + 2) = false := by
    intro k hk
    obtain ⟨hk1, w, hw, hwk, hwk1⟩ := (hinl_iff k).mp hk
    have hne_kk1 : (⟨k, by omega⟩ : Fin m) ≠ ⟨k + 1, hk1⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have ⟨hdk, hdk1⟩ := hdeg_of_inl' ⟨k, by omega⟩ ⟨k + 1, hk1⟩ w hw hwk hwk1 hne_kk1
    have hadj_kk1 : G.Adj (e' ⟨k, by omega⟩).1 (e' ⟨k + 1, hk1⟩).1 :=
      (hcyc' ⟨k, by omega⟩ ⟨k + 1, hk1⟩).mpr (Or.inl (Nat.mod_eq_of_lt hk1))
    constructor
    · cases h1 : inl (k + 1)
      · rfl
      · exfalso
        obtain ⟨hk2, w', hw', hwk1', hwk2'⟩ := (hinl_iff (k + 1)).mp h1
        have hne12 : (⟨k + 1, by omega⟩ : Fin m) ≠ ⟨k + 1 + 1, hk2⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have ⟨_, hdk2⟩ := hdeg_of_inl' ⟨k + 1, by omega⟩ ⟨k + 1 + 1, hk2⟩ w' hw' hwk1' hwk2' hne12
        have hadj_12 : G.Adj (e' ⟨k + 1, hk1⟩).1 (e' ⟨k + 1 + 1, hk2⟩).1 :=
          (hcyc' ⟨k + 1, hk1⟩ ⟨k + 1 + 1, hk2⟩).mpr (Or.inl (Nat.mod_eq_of_lt hk2))
        have hne02 : (e' ⟨k + 1 + 1, hk2⟩).1 ≠ (e' ⟨k, by omega⟩).1 := fun h => by
          have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega
        have hd2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hdk1 hadj_kk1.symm hadj_12 hdk hne02
        omega
    · cases h2 : inl (k + 2)
      · rfl
      · exfalso
        obtain ⟨hk3, w', hw', hwk2', hwk3'⟩ := (hinl_iff (k + 2)).mp h2
        have hne23 : (⟨k + 2, by omega⟩ : Fin m) ≠ ⟨k + 2 + 1, hk3⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have ⟨hdk2, _⟩ := hdeg_of_inl' ⟨k + 2, by omega⟩ ⟨k + 2 + 1, hk3⟩ w' hw' hwk2' hwk3' hne23
        have hadj_12 : G.Adj (e' ⟨k + 1, hk1⟩).1 (e' ⟨k + 2, by omega⟩).1 :=
          (hcyc' ⟨k + 1, hk1⟩ ⟨k + 2, by omega⟩).mpr (Or.inl (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
        have hne02 : (e' ⟨k + 2, by omega⟩).1 ≠ (e' ⟨k, by omega⟩).1 := fun h => by
          have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega
        have hd2 := deg_le_two_of_other_deg_three G hdeg3 hsat1 hdk1 hadj_kk1.symm hadj_12 hdk hne02
        omega
  -- Cyclic 1-Lipschitz potential posC : V → ℕ
  let posC : V → ℕ := fun x =>
    if hx : ¬ isApex G x then (e'.symm ⟨x, hx⟩).val
    else if hin : isInlineApex G x then Classical.choose (hinline_idx x hin)
    else 0
  have hposC_lt : ∀ x, posC x < m := by
    intro x
    by_cases hx : ¬ isApex G x
    · simp [posC, hx]
    · push Not at hx
      rcases hx with hxin | hxlf
      · have hna : ¬ (¬ isApex G x) := fun h => h (Or.inl hxin)
        simp only [posC, hna, hxin, ↓reduceDIte]
        have := (Classical.choose_spec (hinline_idx x hxin)).1; omega
      · exact absurd hxlf (hno_leaf x)
  have hposC_sp : ∀ i : Fin m, posC (e' i).1 = i.val := by
    intro i; simp [posC, (e' i).2]
  have hposC_in : ∀ (w : V) (hw : isInlineApex G w) (i : ℕ) (hi : i + 1 < m),
      G.Adj w (e' ⟨i, by omega⟩).1 → G.Adj w (e' ⟨i + 1, hi⟩).1 → posC w = i := by
    intro w hw i hi h1 h2
    have hna : ¬ (¬ isApex G w) := fun h => h (Or.inl hw)
    simp only [posC, hna, hw, ↓reduceDIte]
    have hspec := Classical.choose_spec (hinline_idx w hw)
    exact hinline_idx_unique w hw _ i hspec.1 hi hspec.2.1 hspec.2.2 h1 h2
  have hposC_adj : ∀ a b : V, G.Adj a b → cycDist m (posC a) (posC b) ≤ 1 := by
    have hstep_sp : ∀ i j : Fin m, G.Adj (e' i).1 (e' j).1 → cycDist m i.val j.val ≤ 1 := by
      intro i j hij
      have h := (hcyc' i j).mp hij
      unfold cycDist
      rcases h with h1 | h1
      · have := (mod_succ_eq_iff i.2 j.2).mp h1; omega
      · have := (mod_succ_eq_iff j.2 i.2).mp h1; omega
    intro a b hab
    by_cases ha : ¬ isApex G a
    · let ia := e'.symm ⟨a, ha⟩
      have hea : (e' ia).1 = a := congrArg Subtype.val (e'.apply_symm_apply _)
      by_cases hb : ¬ isApex G b
      · let ib := e'.symm ⟨b, hb⟩
        have heb : (e' ib).1 = b := congrArg Subtype.val (e'.apply_symm_apply _)
        rw [← hea, ← heb, hposC_sp, hposC_sp]
        exact hstep_sp ia ib (by rw [hea, heb]; exact hab)
      · push Not at hb
        rcases hb with hbin | hblf
        · obtain ⟨i, hi, h1, h2⟩ := hinline_idx b hbin
          have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hbin.1)
            (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h1 h2
          have hma : a ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
            rw [← hnb, mem_neighborFinset]; exact hab.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hma
          rw [hposC_in b hbin i hi h1 h2]
          rcases hma with rfl | rfl <;> rw [hposC_sp] <;> unfold cycDist <;> dsimp <;> omega
        · exact absurd hblf (hno_leaf b)
    · push Not at ha
      rcases ha with hain | half
      · obtain ⟨i, hi, h1, h2⟩ := hinline_idx a hain
        have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
          (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h1 h2
        have hmb : b ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
          rw [← hna, mem_neighborFinset]; exact hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
        rw [hposC_in a hain i hi h1 h2]
        rcases hmb with rfl | rfl <;> rw [hposC_sp] <;> unfold cycDist <;> dsimp <;> omega
      · exact absurd half (hno_leaf a)
  -- Define sc and the seam-adjusted coloring c : V → Fin 4!
  let sc : ℕ → Fin 3 := spineCol inl true
  have hsc0 : sc 0 = 1 := by simp [sc, spineCol]
  have hsc1 : sc 1 = 2 := by simp [sc, spineCol, hinl0]
  have hsc2 : sc 2 = 0 := by
    change spineCol inl true (0 + 2) = 0
    rw [spineCol_step, hinl1_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact if_neg (show sc 1 ≠ 0 by rw [hsc1]; decide)
  have hsc3_ne0 : sc 3 ≠ 0 := spineCol_adj_zero inl true 2 hsc2
  have hsc_adj0 := spineCol_adj_zero inl true
  have hsc_adjne := spineCol_adj_ne inl true
  have hsc_d2ne := spineCol_dist2_ne inl true (fun k hk => (hinl_sep k hk).1) (fun h1 => by rw [hinl1_f] at h1; exact Bool.noConfusion h1)
  have hsc_inl_succ := spineCol_inl_succ_ne_zero inl true
  have hsc_no3 : ∀ {i}, inl i = true → sc (i + 3) ≠ 0 := fun hi => spineCol_no_three_gap3 inl true hinl_sep hi
  let fin3To4 : Fin 3 → Fin 4 := fun x => ⟨x.val, by omega⟩
  have fin3To4_inj : ∀ a b : Fin 3, fin3To4 a = fin3To4 b → a = b :=
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
  have fin3To4_eq0 : ∀ a : Fin 3, fin3To4 a = 0 → a = 0 :=
    fun _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
  have fin3To4_eq1 : ∀ a : Fin 3, fin3To4 a = 1 → a = 1 :=
    fun _ h => Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) h)
  have fin3To4_ne3 : ∀ a : Fin 3, fin3To4 a ≠ 3 :=
    fun a h => by have := congrArg (Fin.val : Fin 4 → ℕ) h; dsimp [fin3To4] at this; omega
  -- Define spine color table spCol : ℕ → Fin 4 and apex color table apCol : ℕ → Fin 4
  let seamB1 : Bool := decide (sc (m - 2) = 0 ∧ inl (m - 4) = true ∧ sc (m - 4) = 0 ∧ sc (m - 3) = 1)
  let seamB2 : Bool := decide (sc (m - 2) = 0 ∧ inl (m - 4) = true ∧ sc (m - 4) = 0 ∧ sc (m - 3) ≠ 1)
  let seamB3 : Bool := decide (sc (m - 2) = 0 ∧ ¬ (inl (m - 4) = true ∧ sc (m - 4) = 0))
  let seamC1 : Bool := decide (sc (m - 2) = 1 ∧ inl (m - 3) = true ∧ sc (m - 3) = 0)
  let seamC2 : Bool := decide (sc (m - 2) = 1 ∧ ¬ (inl (m - 3) = true ∧ sc (m - 3) = 0))
  have hB1 : seamB1 = true ↔ sc (m - 2) = 0 ∧ inl (m - 4) = true ∧ sc (m - 4) = 0 ∧ sc (m - 3) = 1 := decide_eq_true_iff
  have hB2 : seamB2 = true ↔ sc (m - 2) = 0 ∧ inl (m - 4) = true ∧ sc (m - 4) = 0 ∧ sc (m - 3) ≠ 1 := decide_eq_true_iff
  have hB3 : seamB3 = true ↔ sc (m - 2) = 0 ∧ ¬ (inl (m - 4) = true ∧ sc (m - 4) = 0) := decide_eq_true_iff
  have hC1 : seamC1 = true ↔ sc (m - 2) = 1 ∧ inl (m - 3) = true ∧ sc (m - 3) = 0 := decide_eq_true_iff
  have hC2 : seamC2 = true ↔ sc (m - 2) = 1 ∧ ¬ (inl (m - 3) = true ∧ sc (m - 3) = 0) := decide_eq_true_iff
  let spCol : ℕ → Fin 4 := fun k =>
    if k = m - 1 then
      if seamB2 then 1 else if seamB3 then 3 else 0
    else if k = m - 2 then
      if seamB1 then 2 else if seamC1 then 3 else fin3To4 (sc (m - 2))
    else if k = 0 then
      if seamB2 then 0 else if seamC2 then 3 else 1
    else
      fin3To4 (sc k)
  let apCol : ℕ → Fin 4 := fun k =>
    if k = 0 ∧ seamB2 then 3
    else if k = m - 3 ∧ seamC1 then 1
    else if sc k = 0 then 3 else 0
  let c : V → Fin 4 := fun x =>
    if hx : ¬ isApex G x then spCol (e'.symm ⟨x, hx⟩).val
    else if hin : isInlineApex G x then apCol (Classical.choose (hinline_idx x hin))
    else 0
  have hc_sp : ∀ i : Fin m, c (e' i).1 = spCol i.val := by
    intro i; simp [c, (e' i).2]
  have hc_in : ∀ (w : V) (hw : isInlineApex G w) (i : ℕ) (hi : i + 1 < m),
      G.Adj w (e' ⟨i, by omega⟩).1 → G.Adj w (e' ⟨i + 1, hi⟩).1 → c w = apCol i := by
    intro w hw i hi h1 h2
    have hna : ¬ (¬ isApex G w) := fun h => h (Or.inl hw)
    simp only [c, hna, hw, ↓reduceDIte]
    have hspec := Classical.choose_spec (hinline_idx w hw)
    rw [hinline_idx_unique w hw _ i hspec.1 hi hspec.2.1 hspec.2.2 h1 h2]
  -- Key facts about spCol and apCol!
  -- Fact 1: If inl k = true and k > 0, then 3 ≤ k ≤ m - 3, so spCol k = sc k (except possibly k = m - 2? No, inl (m - 2) = false!),
  --         and spCol (k + 1) = sc (k + 1) EXCEPT when k = m - 3 and seamC1 = true (where spCol (m - 2) = 3 and apCol (m - 3) = 1)!
  -- Fact 2: spCol 1 = 2, spCol 2 = 0 ALWAYS!
  have hsp1 : spCol 1 = 2 := by simp [spCol, hsc1, fin3To4, show (1 : ℕ) ≠ m - 1 by omega, show (1 : ℕ) ≠ m - 2 by omega]
  have hsp2 : spCol 2 = 0 := by simp [spCol, hsc2, fin3To4, show (2 : ℕ) ≠ m - 1 by omega, show (2 : ℕ) ≠ m - 2 by omega]
  -- Fact 3: No two adjacent spine vertices have color 0, and no two at dist 1 or 2 have the same color ∈ {1, 2}!
  have hsp_adj0 : ∀ i j : Fin m, (i.val + 1) % m = j.val → spCol i.val = 0 → spCol j.val ≠ 0 := by
    intro i j hij h0
    have hcases := (mod_succ_eq_iff i.2 j.2).mp hij
    rcases hcases with hstep | ⟨hilast, hj0⟩
    · -- j = i + 1, i < m - 1
      by_cases hi0 : i.val = 0
      · rw [← hstep, hi0]; simp [hsp1]
      · by_cases him3 : i.val = m - 3
        · -- i = m - 3, j = m - 2
          have hj : j.val = m - 2 := by omega
          rw [him3] at h0; rw [hj]
          have hsci : sc (m - 3) = 0 := by
            simp only [spCol, show m - 3 ≠ m - 1 by omega, show m - 3 ≠ m - 2 by omega,
              show m - 3 ≠ 0 by omega, ↓reduceIte] at h0
            exact fin3To4_eq0 _ h0
          have hscm2_ne0 : sc (m - 2) ≠ 0 := hsc_adj0 (m - 3) hsci |> fun h => by
            rwa [show m - 3 + 1 = m - 2 by omega] at h
          simp only [spCol, seamB1, seamC1, show m - 2 ≠ m - 1 by omega, ↓reduceIte,
            hscm2_ne0, false_and, decide_false, Bool.false_eq_true]
          split_ifs
          · decide
          · intro h; exact hscm2_ne0 (fin3To4_eq0 _ h)
        · by_cases him2 : i.val = m - 2
          · -- i = m - 2, j = m - 1
            have hj : j.val = m - 1 := by omega
            rw [him2] at h0; rw [hj]
            -- If spCol (m - 2) = 0, then seamB1 = false and seamC1 = false and sc (m - 2) = 0!
            have hscm2_0 : sc (m - 2) = 0 := by
              simp only [spCol, show m - 2 ≠ m - 1 by omega, ↓reduceIte] at h0
              split_ifs at h0
              · exact absurd h0 (by decide)
              · exact absurd h0 (by decide)
              · exact fin3To4_eq0 _ h0
            have hnotB1 : seamB1 = false := by
              simp only [spCol, show m - 2 ≠ m - 1 by omega, ↓reduceIte] at h0
              cases hb : seamB1
              · rfl
              · rw [hb] at h0; simp at h0
            -- So either seamB2 = true (spCol (m - 1) = 1) or seamB3 = true (spCol (m - 1) = 3)!
            simp only [spCol, ↓reduceIte]
            by_cases h4 : inl (m - 4) = true ∧ sc (m - 4) = 0
            · have hsc3_ne1 : sc (m - 3) ≠ 1 := by
                intro h1; have : seamB1 = true := hB1.mpr ⟨hscm2_0, h4.1, h4.2, h1⟩
                rw [hnotB1] at this; exact Bool.noConfusion this
              have hb2 : seamB2 = true := hB2.mpr ⟨hscm2_0, h4.1, h4.2, hsc3_ne1⟩
              simp [hb2]
            · have hb2 : seamB2 = false := Bool.eq_false_iff.mpr (fun h => h4 ⟨(hB2.mp h).2.1, (hB2.mp h).2.2.1⟩)
              have hb3 : seamB3 = true := hB3.mpr ⟨hscm2_0, h4⟩
              simp [hb2, hb3]
          · -- Ordinary step: i ∉ {0, m-3, m-2, m-1}, j = i + 1 ∉ {0, m-2, m-1}
            have hsci : sc i.val = 0 := by
              simp only [spCol, show i.val ≠ m - 1 by omega, show i.val ≠ m - 2 by omega,
                hi0, ↓reduceIte] at h0
              exact fin3To4_eq0 _ h0
            have hscj : sc j.val ≠ 0 := hstep ▸ hsc_adj0 i.val hsci
            simp only [spCol, show j.val ≠ m - 1 by omega, show j.val ≠ m - 2 by omega,
              show j.val ≠ 0 by omega, ↓reduceIte]
            intro h; exact hscj (fin3To4_eq0 _ h)
    · -- i = m - 1, j = 0!
      have hi : i.val = m - 1 := by omega
      rw [hi] at h0; rw [hj0]
      -- If spCol (m - 1) = 0, then seamB2 = false! So spCol 0 ∈ {1, 3} ≠ 0!
      have hb2 : seamB2 = false := by
        simp only [spCol, ↓reduceIte] at h0
        cases hb : seamB2
        · rfl
        · rw [hb] at h0; simp at h0
      simp only [spCol, show (0 : ℕ) ≠ m - 1 by omega, show (0 : ℕ) ≠ m - 2 by omega,
        hb2, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> decide
  -- Fact 4: No two adjacent spine vertices share a color in {1, 2}!
  have hsp_adj12 : ∀ i j : Fin m, (i.val + 1) % m = j.val →
      spCol i.val ≠ 0 → spCol i.val ≠ 3 → spCol i.val ≠ spCol j.val := by
    intro i j hij hne0 hne3
    have hcases := (mod_succ_eq_iff i.2 j.2).mp hij
    rcases hcases with hstep | ⟨hilast, hj0⟩
    · by_cases hi0 : i.val = 0
      · -- i = 0, j = 1: spCol 0 ∈ {0, 1, 3}, spCol 1 = 2!
        rw [hi0] at hne0 hne3 ⊢; rw [← hstep, hi0, hsp1]
        simp only [spCol, show (0 : ℕ) ≠ m - 1 by omega, show (0 : ℕ) ≠ m - 2 by omega, ↓reduceIte]
        split_ifs <;> decide
      · by_cases him3 : i.val = m - 3
        · -- i = m - 3, j = m - 2
          have hj : j.val = m - 2 := by omega
          rw [him3] at hne0 hne3 ⊢; rw [hj]
          have hsp_m3 : spCol (m - 3) = fin3To4 (sc (m - 3)) := by
            simp [spCol, show m - 3 ≠ m - 1 by omega, show m - 3 ≠ m - 2 by omega, show m - 3 ≠ 0 by omega]
          rw [hsp_m3] at hne0 hne3 ⊢
          have hsc_ne0 : sc (m - 3) ≠ 0 := fun h => hne0 (by rw [h]; rfl)
          simp only [spCol, show m - 2 ≠ m - 1 by omega, ↓reduceIte]
          by_cases hb1 : seamB1 = true
          · rw [if_pos hb1]
            have h1 : sc (m - 3) = 1 := (hB1.mp hb1).2.2.2
            rw [h1]; intro h; have hv := congrArg (Fin.val : Fin 4 → ℕ) h; dsimp [fin3To4] at hv; omega
          · rw [if_neg hb1]
            by_cases hc1 : seamC1 = true
            · rw [if_pos hc1]; intro h; have := congrArg Fin.val h; simp [fin3To4] at this; omega
            · rw [if_neg hc1]
              have hne := hsc_adjne (m - 3) hsc_ne0
              rw [show m - 3 + 1 = m - 2 by omega] at hne
              intro h; exact hne (fin3To4_inj _ _ h).symm
        · by_cases him2 : i.val = m - 2
          · -- i = m - 2, j = m - 1
            have hj : j.val = m - 1 := by omega
            rw [him2] at hne0 hne3 ⊢; rw [hj]
            -- If spCol (m - 2) ∈ {1, 2}, then either seamB1 = true (so seamB2 = false, seamB3 = false, spCol (m - 1) = 0),
            -- or sc (m - 2) ≠ 0 (so seamB2 = false, seamB3 = false, spCol (m - 1) = 0)!
            have hspm1 : spCol (m - 1) = 0 := by
              simp only [spCol, show m - 2 ≠ m - 1 by omega, ↓reduceIte] at hne0 hne3
              by_cases hb1 : seamB1 = true
              · have h1 := hB1.mp hb1
                have hb2 : seamB2 = false := Bool.eq_false_iff.mpr (fun h => (hB2.mp h).2.2.2 h1.2.2.2)
                have hb3 : seamB3 = false := Bool.eq_false_iff.mpr (fun h => (hB3.mp h).2 ⟨h1.2.1, h1.2.2.1⟩)
                simp [spCol, hb2, hb3]
              · rw [if_neg hb1] at hne0 hne3
                by_cases hc1 : seamC1 = true
                · rw [if_pos hc1] at hne3; exact absurd rfl hne3
                · rw [if_neg hc1] at hne0
                  have hscm2 : sc (m - 2) ≠ 0 := fun h => hne0 (by rw [h]; rfl)
                  have hb2 : seamB2 = false := Bool.eq_false_iff.mpr (fun h => hscm2 (hB2.mp h).1)
                  have hb3 : seamB3 = false := Bool.eq_false_iff.mpr (fun h => hscm2 (hB3.mp h).1)
                  simp [spCol, hb2, hb3]
            rw [hspm1]; exact hne0
          · -- Ordinary i, j = i + 1
            have hspi : spCol i.val = fin3To4 (sc i.val) := by
              simp [spCol, show i.val ≠ m - 1 by omega, show i.val ≠ m - 2 by omega, hi0]
            have hspj : spCol j.val = fin3To4 (sc j.val) := by
              simp [spCol, show j.val ≠ m - 1 by omega, show j.val ≠ m - 2 by omega, show j.val ≠ 0 by omega]
            rw [hspi] at hne0 ⊢; rw [hspj]
            have hsc_ne0 : sc i.val ≠ 0 := fun h => hne0 (by rw [h]; rfl)
            have hne := hsc_adjne i.val hsc_ne0
            rw [hstep] at hne
            intro h; exact hne (fin3To4_inj _ _ h).symm
    · -- i = m - 1, j = 0: if spCol (m - 1) ∈ {1, 2}, then seamB2 = true, so spCol 0 = 0 ≠ spCol (m - 1)!
      have hi : i.val = m - 1 := by omega
      rw [hi] at hne0 hne3 ⊢; rw [hj0]
      have hb2 : seamB2 = true := by
        simp only [spCol, ↓reduceIte] at hne0 hne3
        cases hb : seamB2
        · rw [hb] at hne0 hne3
          cases hb3 : seamB3 <;> simp [hb3] at hne0 hne3
        · rfl
      simp [spCol, show (0 : ℕ) ≠ m - 1 by omega, show (0 : ℕ) ≠ m - 2 by omega, hb2]
  -- Fact 5: No two spine vertices at distance 2 share a color in {1, 2}!
  have hsp_d2_12 : ∀ i j : Fin m, (i.val + 2) % m = j.val →
      spCol i.val ≠ 0 → spCol i.val ≠ 3 → spCol i.val ≠ spCol j.val := by
    intro i j hij hne0 hne3
    by_cases hi_lt : i.val + 2 < m
    · have hj : j.val = i.val + 2 := by rw [← hij, Nat.mod_eq_of_lt hi_lt]
      by_cases hi0 : i.val = 0
      · -- i = 0, j = 2: spCol 2 = 0!
        rw [hj, hi0, hsp2]; rw [hi0] at hne0; exact hne0
      · by_cases him4 : i.val = m - 4
        · -- i = m - 4, j = m - 2
          have hj' : j.val = m - 2 := by omega
          rw [him4] at hne0 hne3 ⊢; rw [hj']
          have hsp_m4 : spCol (m - 4) = fin3To4 (sc (m - 4)) := by
            simp [spCol, show m - 4 ≠ m - 1 by omega, show m - 4 ≠ m - 2 by omega, show m - 4 ≠ 0 by omega]
          rw [hsp_m4] at hne0 hne3 ⊢
          have hsc4 : sc (m - 4) ≠ 0 := fun h => hne0 (by rw [h]; rfl)
          have hb1 : seamB1 = false := Bool.eq_false_iff.mpr (fun h => hsc4 (hB1.mp h).2.2.1)
          simp only [spCol, show m - 2 ≠ m - 1 by omega, hb1, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · intro h; have := congrArg Fin.val h; simp [fin3To4] at this; omega
          · have hne := hsc_d2ne (m - 4) hsc4
            rw [show m - 4 + 2 = m - 2 by omega] at hne
            intro h; exact hne (fin3To4_inj _ _ h).symm
        · by_cases him3 : i.val = m - 3
          · -- i = m - 3, j = m - 1
            have hj' : j.val = m - 1 := by omega
            rw [him3] at hne0 hne3 ⊢; rw [hj']
            have hsp_m3 : spCol (m - 3) = fin3To4 (sc (m - 3)) := by
              simp [spCol, show m - 3 ≠ m - 1 by omega, show m - 3 ≠ m - 2 by omega, show m - 3 ≠ 0 by omega]
            rw [hsp_m3] at hne0 hne3 ⊢
            simp only [spCol, ↓reduceIte]
            by_cases hb2 : seamB2 = true
            · rw [if_pos hb2]
              have hne1 : sc (m - 3) ≠ 1 := (hB2.mp hb2).2.2.2
              intro h; exact hne1 (fin3To4_eq1 _ h)
            · rw [if_neg hb2]
              split_ifs
              · intro h; have := congrArg Fin.val h; simp [fin3To4] at this; omega
              · exact hne0
          · -- Ordinary i, j = i + 2
            have hspi : spCol i.val = fin3To4 (sc i.val) := by
              simp [spCol, show i.val ≠ m - 1 by omega, show i.val ≠ m - 2 by omega, hi0]
            have hspj : spCol j.val = fin3To4 (sc j.val) := by
              simp [spCol, show j.val ≠ m - 1 by omega, show j.val ≠ m - 2 by omega, show j.val ≠ 0 by omega]
            rw [hspi] at hne0 ⊢; rw [hspj]
            have hsci : sc i.val ≠ 0 := fun h => hne0 (by rw [h]; rfl)
            have hne := hsc_d2ne i.val hsci
            rw [← hj] at hne
            intro h; exact hne (fin3To4_inj _ _ h).symm
    · -- Wrap-around: i = m - 2 (j = 0) or i = m - 1 (j = 1)!
      have hwrap : (i.val = m - 2 ∧ j.val = 0) ∨ (i.val = m - 1 ∧ j.val = 1) := by
        by_cases hm2 : i.val = m - 2
        · left; refine ⟨hm2, ?_⟩
          rw [← hij, hm2, show m - 2 + 2 = m by omega, Nat.mod_self]
        · right; have hm1 : i.val = m - 1 := by omega
          refine ⟨hm1, ?_⟩
          rw [← hij, hm1, show m - 1 + 2 = m + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rcases hwrap with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · -- i = m - 2, j = 0!
        rw [hi] at hne0 hne3 ⊢; rw [hj]
        simp only [spCol, show m - 2 ≠ m - 1 by omega, show (0 : ℕ) ≠ m - 1 by omega,
          show (0 : ℕ) ≠ m - 2 by omega, ↓reduceIte] at hne0 hne3 ⊢
        by_cases hb1 : seamB1 = true
        · have h1 := hB1.mp hb1
          have hb2 : seamB2 = false := Bool.eq_false_iff.mpr (fun h => (hB2.mp h).2.2.2 h1.2.2.2)
          have hc2 : seamC2 = false := Bool.eq_false_iff.mpr (fun h => by have := (hC2.mp h).1; rw [h1.1] at this; exact absurd this (by decide))
          simp [hb1, hb2, hc2]
        · rw [if_neg hb1] at hne0 hne3 ⊢
          by_cases hc1 : seamC1 = true
          · rw [if_pos hc1] at hne3; exact absurd rfl hne3
          · rw [if_neg hc1] at hne0 hne3 ⊢
            have hscm2_ne0 : sc (m - 2) ≠ 0 := fun h => hne0 (by rw [h]; rfl)
            have hb2 : seamB2 = false := Bool.eq_false_iff.mpr (fun h => hscm2_ne0 (hB2.mp h).1)
            by_cases hscm2_1 : sc (m - 2) = 1
            · have hc2 : seamC2 = true := hC2.mpr ⟨hscm2_1, fun h => hc1 (hC1.mpr ⟨hscm2_1, h.1, h.2⟩)⟩
              simp only [hb2, hc2, hscm2_1, Bool.false_eq_true, ↓reduceIte]
              exact fin3To4_ne3 1
            · have hscm2_2 : sc (m - 2) = 2 := by
                match h : sc (m - 2) with
                | ⟨0, _⟩ => exact absurd h hscm2_ne0
                | ⟨1, _⟩ => exact absurd h hscm2_1
                | ⟨2, _⟩ => rfl
              have hc2 : seamC2 = false := Bool.eq_false_iff.mpr (fun h => hscm2_1 (hC2.mp h).1)
              simp only [hb2, hc2, hscm2_2, Bool.false_eq_true, ↓reduceIte]
              intro h; have hv := congrArg (Fin.val : Fin 4 → ℕ) h; dsimp [fin3To4] at hv; omega
      · -- i = m - 1, j = 1: spCol 1 = 2, and spCol (m - 1) ∈ {0, 1, 3}!
        rw [hi, hj, hsp1]
        simp only [spCol, ↓reduceIte]
        split_ifs <;> decide
  -- Now verify the packing coloring condition for all p ≠ q with c p = c q!
  refine ⟨c, fun p q hpq hceq => ?_⟩
  -- Helper: any inline apex with c w = 0 is NOT adjacent to any spine vertex with c = 0!
  have hin_sp_0 : ∀ (a b : V), isInlineApex G a → ¬ isApex G b → c a = 0 → c b = 0 → ¬ G.Adj a b := by
    intro a b hain hb hca0 hcb0 hadj
    obtain ⟨i, hi, h1, h2⟩ := hinline_idx a hain
    have hca := hc_in a hain i hi h1 h2; rw [hca0] at hca
    have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
      (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h1 h2
    have hmb : b ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
      rw [← hna, mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
    have hsci_ne0 : sc i ≠ 0 := by
      simp only [apCol] at hca
      split_ifs at hca
      · exact absurd hca (by decide)
      · exact absurd hca (by decide)
      · exact absurd hca (by decide)
      · assumption
    have hnotB2_if0 : i = 0 → seamB2 = false := by
      intro hi0; simp only [apCol, hi0, true_and] at hca
      cases h : seamB2
      · rfl
      · rw [h] at hca; simp at hca
    rcases hmb with h | h
    · have hsp := hc_sp ⟨i, by omega⟩; rw [← h, hcb0] at hsp
      by_cases hi0 : i = 0
      · have hb2 := hnotB2_if0 hi0
        have hsp' : (0 : Fin 4) = spCol 0 := by rwa [← hi0]
        simp only [spCol, show (0 : ℕ) ≠ m - 1 by omega, show (0 : ℕ) ≠ m - 2 by omega,
          hb2, Bool.false_eq_true, ↓reduceIte] at hsp'
        split_ifs at hsp' <;> exact absurd hsp' (by decide)
      · have hi_rng := hinl_bounds i ((hinl_iff i).mpr ⟨hi, a, hain, h1, h2⟩)
        simp only [spCol, show i ≠ m - 1 by omega, show i ≠ m - 2 by omega, hi0, ↓reduceIte] at hsp
        exact hsci_ne0 (fin3To4_eq0 _ hsp.symm)
    · have hsp := hc_sp ⟨i + 1, hi⟩; rw [← h, hcb0] at hsp
      have hsci1 : sc (i + 1) ≠ 0 := hsc_inl_succ i ((hinl_iff i).mpr ⟨hi, a, hain, h1, h2⟩)
      by_cases him3 : i = m - 3
      · have hi1 : i + 1 = m - 2 := by omega
        have hsp' : (0 : Fin 4) = spCol (m - 2) := by rwa [← hi1]
        simp only [spCol, show m - 2 ≠ m - 1 by omega, ↓reduceIte] at hsp'
        split_ifs at hsp'
        · exact absurd hsp' (by decide)
        · exact absurd hsp' (by decide)
        · exact hsci1 (hi1.symm ▸ fin3To4_eq0 _ hsp'.symm)
      · have hi_rng := hinl_bounds i ((hinl_iff i).mpr ⟨hi, a, hain, h1, h2⟩)
        simp only [spCol, show i + 1 ≠ m - 1 by omega, show i + 1 ≠ m - 2 by omega,
          show i + 1 ≠ 0 by omega, ↓reduceIte] at hsp
        exact hsci1 (fin3To4_eq0 _ hsp.symm)
  by_cases hcp0 : c p = 0
  · rw [hcp0]; simp only [↓reduceIte]
    have hcq0 : c q = 0 := hceq.symm.trans hcp0
    refine one_lt_edist_of_not_adj G hpq (fun hadj => ?_)
    by_cases hp : ¬ isApex G p
    · by_cases hq : ¬ isApex G q
      · let ip := e'.symm ⟨p, hp⟩
        let iq := e'.symm ⟨q, hq⟩
        have hep : (e' ip).1 = p := congrArg Subtype.val (e'.apply_symm_apply _)
        have heq : (e' iq).1 = q := congrArg Subtype.val (e'.apply_symm_apply _)
        have h1 := hc_sp ip; rw [hep, hcp0] at h1
        have h2 := hc_sp iq; rw [heq, hcq0] at h2
        rcases (hcyc' ip iq).mp (by rw [hep, heq]; exact hadj) with h | h
        · exact hsp_adj0 ip iq h h1.symm h2.symm
        · exact hsp_adj0 iq ip h h2.symm h1.symm
      · push Not at hq
        rcases hq with hqin | hqlf
        · exact hin_sp_0 q p hqin hp hcq0 hcp0 hadj.symm
        · exact hno_leaf q hqlf
    · push Not at hp
      rcases hp with hpin | hplf
      · by_cases hq : ¬ isApex G q
        · exact hin_sp_0 p q hpin hq hcp0 hcq0 hadj
        · push Not at hq
          rcases hq with hqin | hqlf
          · obtain ⟨i, hi, h1, h2⟩ := hinline_idx p hpin
            have hnp := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hpin.1)
              (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h1 h2
            have hmq : q ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
              rw [← hnp, mem_neighborFinset]; exact hadj
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmq
            rcases hmq with h | h
            · exact (e' ⟨i, by omega⟩).2 (h ▸ Or.inl hqin)
            · exact (e' ⟨i + 1, hi⟩).2 (h ▸ Or.inl hqin)
          · exact hno_leaf q hqlf
      · exact hno_leaf p hplf
  · by_cases hcp3 : c p = 3
    · rw [if_neg hcp0, if_pos hcp3]
      have hcq3 : c q = 3 := hceq.symm.trans hcp3
      -- Classify all vertices with c x = 3!
      -- Either:
      -- (A) Inline apex on (i, i+1) with (i = 0 ∧ seamB2) OR (sc i = 0 ∧ ¬ (i = m - 3 ∧ seamC1))
      -- (B) Spine vertex:
      --     (B-m1) e' (m - 1) with seamB3 = true
      --     (B-m2) e' (m - 2) with seamC1 = true
      --     (B-0)  e' 0       with seamC2 = true
      -- Notice AT MOST ONE spine vertex has color 3 (since seamB3, seamC1, seamC2 are mutually exclusive)!
      have hsp3_unique : ∀ i : Fin m, spCol i.val = 3 →
          (i.val = m - 1 ∧ seamB3 = true) ∨ (i.val = m - 2 ∧ seamC1 = true) ∨ (i.val = 0 ∧ seamC2 = true) := by
        intro i hi3
        by_cases hm1 : i.val = m - 1
        · left; refine ⟨hm1, ?_⟩
          rw [hm1] at hi3; simp only [spCol, ↓reduceIte] at hi3
          cases hb2 : seamB2 <;> simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hi3
          · cases hb3 : seamB3 <;> simp only [hb3, Bool.false_eq_true, ↓reduceIte] at hi3
            · exact absurd hi3 (by decide)
            · rfl
          · exact absurd hi3 (by decide)
        · by_cases hm2 : i.val = m - 2
          · right; left; refine ⟨hm2, ?_⟩
            rw [hm2] at hi3; simp only [spCol, show m - 2 ≠ m - 1 by omega, ↓reduceIte] at hi3
            cases hb1 : seamB1 <;> simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hi3
            · cases hc1 : seamC1 <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hi3
              · exact absurd hi3 (fin3To4_ne3 _)
              · rfl
            · exact absurd hi3 (by decide)
          · by_cases h0 : i.val = 0
            · right; right; refine ⟨h0, ?_⟩
              rw [h0] at hi3; simp only [spCol, show (0 : ℕ) ≠ m - 1 by omega,
                show (0 : ℕ) ≠ m - 2 by omega, ↓reduceIte] at hi3
              cases hb2 : seamB2 <;> simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hi3
              · cases hc2 : seamC2 <;> simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hi3
                · exact absurd hi3 (by decide)
                · rfl
              · exact absurd hi3 (by decide)
            · exfalso
              simp only [spCol, hm1, hm2, h0, ↓reduceIte] at hi3
              exact fin3To4_ne3 _ hi3
      have hap3_info : ∀ i : ℕ, apCol i = 3 →
          (i = 0 ∧ seamB2 = true) ∨ (sc i = 0 ∧ ¬ (i = m - 3 ∧ seamC1 = true)) := by
        intro i hi3
        simp only [apCol] at hi3
        by_cases h0 : i = 0 ∧ seamB2 = true
        · exact Or.inl h0
        · rw [if_neg h0] at hi3
          by_cases hc1 : i = m - 3 ∧ seamC1 = true
          · rw [if_pos hc1] at hi3; exact absurd hi3 (by decide)
          · rw [if_neg hc1] at hi3
            right; refine ⟨?_, hc1⟩
            by_contra hne0; rw [if_neg hne0] at hi3; exact absurd hi3 (by decide)
      -- Helper: distance > 4 between inline apex a (on i, i+1) and spine vertex e' k when cycDist >= 4 from both i and i+1 to k
      have h_in_sp_4 : ∀ (a : V) (i : ℕ) (hi : i + 1 < m) (k : Fin m),
          isInlineApex G a → G.Adj a (e' ⟨i, by omega⟩).1 → G.Adj a (e' ⟨i + 1, hi⟩).1 →
          4 ≤ cycDist m i k.val → 4 ≤ cycDist m (i + 1) k.val →
          (4 : ℕ∞) < G.edist a (e' k).1 := by
        intro a i hi k hain h1 h2 hd1 hd2
        refine edist_gt_four_of_walk_ge_five G (fun w => ?_)
        have hne : a ≠ (e' k).1 := fun h => (e' k).2 (h ▸ Or.inl hain)
        obtain ⟨u1, hau1, q, hqlen⟩ := walk_peel_left hne w
        have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
          (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h1 h2
        have hmu1 : u1 ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
          rw [← hna, mem_neighborFinset]; exact hau1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmu1
        have hpot := cycDist_le_walk_length posC hposC_lt hposC_adj q
        have hpu : posC u1 = i ∨ posC u1 = i + 1 := by
          rcases hmu1 with hu | hu
          · left; rw [hu, hposC_sp]
          · right; rw [hu, hposC_sp]
        rw [hposC_sp] at hpot
        rcases hpu with hpu | hpu <;> rw [hpu] at hpot <;> omega
      -- Helper: distance > 4 between two inline apices a (on i, i+1) and b (on j, j+1) when cycDist >= 3 from {i, i+1} to {j, j+1}
      have h_in_in_4 : ∀ (a b : V) (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m),
          isInlineApex G a → G.Adj a (e' ⟨i, by omega⟩).1 → G.Adj a (e' ⟨i + 1, hi⟩).1 →
          isInlineApex G b → G.Adj b (e' ⟨j, by omega⟩).1 → G.Adj b (e' ⟨j + 1, hj⟩).1 →
          i ≠ j →
          3 ≤ cycDist m i j → 3 ≤ cycDist m i (j + 1) →
          3 ≤ cycDist m (i + 1) j → 3 ≤ cycDist m (i + 1) (j + 1) →
          (4 : ℕ∞) < G.edist a b := by
        intro a b i j hi hj hain h1 h2 hbin h3 h4 hij d1 d2 d3 d4
        have hab_ne : a ≠ b := fun h => hij (hinline_idx_unique a hain i j hi hj h1 h2 (h ▸ h3) (h ▸ h4))
        have hab_nadj : ¬ G.Adj a b := by
          intro hadj
          have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
            (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h1 h2
          have hmb : b ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
            rw [← hna, mem_neighborFinset]; exact hadj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmb
          rcases hmb with h | h
          · exact (e' ⟨i, by omega⟩).2 (h ▸ Or.inl hbin)
          · exact (e' ⟨i + 1, hi⟩).2 (h ▸ Or.inl hbin)
        refine edist_gt_four_of_walk_ge_five G (fun w => ?_)
        obtain ⟨u1, v1, hau1, hv1b, q, hqlen⟩ := walk_peel_both hab_ne hab_nadj w
        have hna := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hain.1)
          (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h1 h2
        have hnb := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hbin.1)
          (fun h => by have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega) h3 h4
        have hmu1 : u1 ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
          rw [← hna, mem_neighborFinset]; exact hau1
        have hmv1 : v1 ∈ ({(e' ⟨j, by omega⟩).1, (e' ⟨j + 1, hj⟩).1} : Finset V) := by
          rw [← hnb, mem_neighborFinset]; exact hv1b.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmu1 hmv1
        have hpot := cycDist_le_walk_length posC hposC_lt hposC_adj q
        have hpu : posC u1 = i ∨ posC u1 = i + 1 := by
          rcases hmu1 with hu | hu
          · left; rw [hu, hposC_sp]
          · right; rw [hu, hposC_sp]
        have hpv : posC v1 = j ∨ posC v1 = j + 1 := by
          rcases hmv1 with hv | hv
          · left; rw [hv, hposC_sp]
          · right; rw [hv, hposC_sp]
        rcases hpu with hpu | hpu <;> rcases hpv with hpv | hpv <;> rw [hpu, hpv] at hpot <;> omega
      -- Check inline-vs-spine when both have color 3!
      have h_in_sp_3_ok : ∀ (a b : V), isInlineApex G a → ¬ isApex G b → c a = 3 → c b = 3 →
          (4 : ℕ∞) < G.edist a b := by
        intro a b hain hb hca3 hcb3
        obtain ⟨i, hi, h1, h2⟩ := hinline_idx a hain
        have hca := hc_in a hain i hi h1 h2; rw [hca3] at hca
        let ib := e'.symm ⟨b, hb⟩
        have heb : (e' ib).1 = b := congrArg Subtype.val (e'.apply_symm_apply _)
        have hcb := hc_sp ib; rw [heb, hcb3] at hcb
        have hinli : inl i = true := (hinl_iff i).mpr ⟨hi, a, hain, h1, h2⟩
        have hi_rng := hinl_bounds i hinli
        have ha_info := hap3_info i hca.symm
        have hb_info := hsp3_unique ib hcb.symm
        -- Note: if seamB2 = true, then seamB3, seamC1, seamC2 are ALL false!
        have hnot_b2 : seamB2 = false := by
          cases h : seamB2
          · rfl
          · exfalso
            have h' := hB2.mp h
            rcases hb_info with ⟨_, h3⟩ | ⟨_, h3⟩ | ⟨_, h3⟩
            · exact (hB3.mp h3).2 ⟨h'.2.1, h'.2.2.1⟩
            · have := (hC1.mp h3).1; rw [h'.1] at this; exact absurd this (by decide)
            · have := (hC2.mp h3).1; rw [h'.1] at this; exact absurd this (by decide)
        have ⟨hsci0, hnot_c1⟩ : sc i = 0 ∧ ¬ (i = m - 3 ∧ seamC1 = true) := by
          rcases ha_info with ⟨_, hb2⟩ | h
          · rw [hnot_b2] at hb2; exact Bool.noConfusion hb2
          · exact h
        -- Since sc 0 = 1 ≠ 0, i ≠ 0, so 3 ≤ i ≤ m - 3!
        have hi_ne0 : i ≠ 0 := fun h => by rw [h, hsc0] at hsci0; exact absurd hsci0 (by decide)
        have hi_ge4 : 4 ≤ i := by
          have : 3 ≤ i := by omega
          by_contra hlt
          have hi3 : i = 3 := by omega
          exact hsc3_ne0 (hi3 ▸ hsci0)
        have hdists : 4 ≤ cycDist m i ib.val ∧ 4 ≤ cycDist m (i + 1) ib.val := by
          rcases hb_info with ⟨hbm1, hb3⟩ | ⟨hbm2, hc1⟩ | ⟨hb0, hc2⟩
          · have hscm2 : sc (m - 2) = 0 := (hB3.mp hb3).1
            have hnot4 : ¬ (inl (m - 4) = true ∧ sc (m - 4) = 0) := (hB3.mp hb3).2
            have hi_ne_m3 : i ≠ m - 3 := fun h =>
              hsc_inl_succ (m - 3) (h ▸ hinli) (by rw [show m - 3 + 1 = m - 2 by omega]; exact hscm2)
            have hi_ne_m4 : i ≠ m - 4 := fun h => hnot4 ⟨h ▸ hinli, h ▸ hsci0⟩
            have hi_ne_m5 : i ≠ m - 5 := fun h =>
              hsc_no3 (h ▸ hinli) (by rw [show m - 5 + 3 = m - 2 by omega]; exact hscm2)
            rw [hbm1]; unfold cycDist; omega
          · have hnm3 : i ≠ m - 3 := fun h => hnot_c1 ⟨h, hc1⟩
            have h3 : inl (m - 3) = true := (hC1.mp hc1).2.1
            have hsc_m3 : sc (m - 3) = 0 := (hC1.mp hc1).2.2
            have hnm4 : i ≠ m - 4 := fun h => by
              have := (hinl_sep (m - 4) (h ▸ hinli)).1
              rw [show m - 4 + 1 = m - 3 by omega, h3] at this; exact Bool.noConfusion this
            have hnm5 : i ≠ m - 5 := fun h => by
              have := (hinl_sep (m - 5) (h ▸ hinli)).2
              rw [show m - 5 + 2 = m - 3 by omega, h3] at this; exact Bool.noConfusion this
            have hnm6 : i ≠ m - 6 := fun h =>
              hsc_no3 (h ▸ hinli) (by rw [show m - 6 + 3 = m - 3 by omega]; exact hsc_m3)
            rw [hbm2]; unfold cycDist; omega
          · have hscm2 : sc (m - 2) = 1 := (hC2.mp hc2).1
            have hnot3 : ¬ (inl (m - 3) = true ∧ sc (m - 3) = 0) := (hC2.mp hc2).2
            have hi_ne_m3 : i ≠ m - 3 := fun h => hnot3 ⟨h ▸ hinli, h ▸ hsci0⟩
            have hi_ne_m4 : i ≠ m - 4 := fun h => by
              have h1' := hsc_inl_succ (m - 4) (h ▸ hinli)
              have hm3_eq : m - 4 + 1 = m - 3 := by omega
              rw [hm3_eq] at h1'
              have hm2_eq : m - 2 = (m - 4) + 2 := by omega
              have hsep := (hinl_sep (m - 4) (h ▸ hinli)).1
              rw [hm3_eq] at hsep
              have h0 : sc (m - 2) = 0 := by
                change spineCol inl true (m - 2) = 0
                rw [hm2_eq, spineCol_step, show m - 4 + 1 = m - 3 by omega]
                simp only [hsep, Bool.false_eq_true, ↓reduceIte]
                exact if_neg h1'
              rw [h0] at hscm2; exact absurd hscm2 (by decide)
            rw [hb0]; unfold cycDist; omega
        rw [← heb]
        exact h_in_sp_4 a i hi ib hain h1 h2 hdists.1 hdists.2
      by_cases hp : ¬ isApex G p
      · by_cases hq : ¬ isApex G q
        · -- Two spine vertices cannot BOTH have color 3!
          exfalso
          let ip := e'.symm ⟨p, hp⟩
          let iq := e'.symm ⟨q, hq⟩
          have hep : (e' ip).1 = p := congrArg Subtype.val (e'.apply_symm_apply _)
          have heq : (e' iq).1 = q := congrArg Subtype.val (e'.apply_symm_apply _)
          have h1 := hc_sp ip; rw [hep, hcp3] at h1
          have h2 := hc_sp iq; rw [heq, hcq3] at h2
          have hne_i : ip.val ≠ iq.val := fun h => hpq (by rw [← hep, ← heq, Fin.ext h])
          rcases hsp3_unique ip h1.symm with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩ <;>
            rcases hsp3_unique iq h2.symm with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩
          · exact hne_i (a.trans b.symm)
          · have h1 := (hB3.mp ha).1; have h2 := (hC1.mp hb).1; rw [h1] at h2; exact absurd h2 (by decide)
          · have h1 := (hB3.mp ha).1; have h2 := (hC2.mp hb).1; rw [h1] at h2; exact absurd h2 (by decide)
          · have h1 := (hC1.mp ha).1; have h2 := (hB3.mp hb).1; rw [h2] at h1; exact absurd h1 (by decide)
          · exact hne_i (a.trans b.symm)
          · exact (hC2.mp hb).2 ⟨(hC1.mp ha).2.1, (hC1.mp ha).2.2⟩
          · have h1 := (hC2.mp ha).1; have h2 := (hB3.mp hb).1; rw [h2] at h1; exact absurd h1 (by decide)
          · exact (hC2.mp ha).2 ⟨(hC1.mp hb).2.1, (hC1.mp hb).2.2⟩
          · exact hne_i (a.trans b.symm)
        · push Not at hq
          rcases hq with hqin | hqlf
          · rw [SimpleGraph.edist_comm]; exact h_in_sp_3_ok q p hqin hp hcq3 hcp3
          · exact absurd hqlf (hno_leaf q)
      · push Not at hp
        rcases hp with hpin | hplf
        · by_cases hq : ¬ isApex G q
          · exact h_in_sp_3_ok p q hpin hq hcp3 hcq3
          · push Not at hq
            rcases hq with hqin | hqlf
            · -- Both inline apices with color 3!
              obtain ⟨i, hi, h1, h2⟩ := hinline_idx p hpin
              obtain ⟨j, hj, h3, h4⟩ := hinline_idx q hqin
              have hcp_in := hc_in p hpin i hi h1 h2; rw [hcp3] at hcp_in
              have hcq_in := hc_in q hqin j hj h3 h4; rw [hcq3] at hcq_in
              have hinli : inl i = true := (hinl_iff i).mpr ⟨hi, p, hpin, h1, h2⟩
              have hinlj : inl j = true := (hinl_iff j).mpr ⟨hj, q, hqin, h3, h4⟩
              have hij_ne : i ≠ j := by
                intro heq; subst heq
                have hne_i : (⟨i, by omega⟩ : Fin m) ≠ ⟨i + 1, hi⟩ := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                have ⟨hdi, hdi1⟩ := hdeg_of_inl' ⟨i, by omega⟩ ⟨i + 1, hi⟩ p hpin h1 h2 hne_i
                have hadj_i := (hcyc' ⟨i, by omega⟩ ⟨i + 1, hi⟩).mpr (Or.inl (Nat.mod_eq_of_lt hi))
                exact hpq (hnodiam _ _ hadj_i hdi hdi1 p q h1.symm h2.symm h3.symm h4.symm)
              -- Helper: if i < j and both have apCol = 3, then i + 4 ≤ j AND j + 4 ≤ i + m!
              have hgap : ∀ (a b : ℕ), inl a = true → inl b = true →
                  apCol a = 3 → apCol b = 3 → a < b → a + 4 ≤ b ∧ b + 4 ≤ a + m := by
                intro a b ha hb hca hcb hab
                have ha_rng := hinl_bounds a ha
                have hb_rng := hinl_bounds b hb
                have ⟨hsa1, hsa2⟩ := hinl_sep a ha
                have hab3 : a + 3 ≤ b := by
                  by_contra hlt
                  have hc : b = a + 1 ∨ b = a + 2 := by omega
                  rcases hc with rfl | rfl
                  · rw [hsa1] at hb; exact Bool.noConfusion hb
                  · rw [hsa2] at hb; exact Bool.noConfusion hb
                have hcb_info := hap3_info b hcb
                have hscb0 : sc b = 0 := by
                  rcases hcb_info with ⟨hb0, _⟩ | ⟨h0, _⟩
                  · omega
                  · exact h0
                have hab4 : a + 4 ≤ b := by
                  by_contra hlt
                  have hbeq : b = a + 3 := by omega
                  exact hsc_no3 ha (hbeq ▸ hscb0)
                have hba4 : b + 4 ≤ a + m := by
                  by_cases ha0 : a = 0
                  · -- a = 0, so seamB2 = true (so inl (m - 4) = true, sc (m - 4) = 0, sc (m - 2) = 0)!
                    -- Hence b ≠ m - 3 (by hsc_inl_succ (m - 3) vs sc (m - 2) = 0)!
                    have hb2 : seamB2 = true := by
                      rcases hap3_info a hca with ⟨_, h⟩ | ⟨h0, _⟩
                      · exact h
                      · rw [ha0, hsc0] at h0; exact absurd h0 (by decide)
                    have hscm2 : sc (m - 2) = 0 := (hB2.mp hb2).1
                    have hb_ne_m3 : b ≠ m - 3 := fun h =>
                      hsc_inl_succ (m - 3) (h ▸ hb) (by rw [show m - 3 + 1 = m - 2 by omega]; exact hscm2)
                    omega
                  · -- a ≥ 4 (since a ≥ 3 and sc 3 ≠ 0!), b ≤ m - 3 -> b + 4 ≤ m + 1 ≤ a + m!
                    have hsca0 : sc a = 0 := by
                      rcases hap3_info a hca with ⟨h0, _⟩ | ⟨h0, _⟩
                      · exact absurd h0 ha0
                      · exact h0
                    have ha4 : 4 ≤ a := by
                      by_contra hlt; have : a = 3 := by omega
                      exact hsc3_ne0 (this ▸ hsca0)
                    omega
                exact ⟨hab4, hba4⟩
              rcases lt_or_gt_of_ne hij_ne with hlt | hgt
              · have ⟨h1', h2'⟩ := hgap i j hinli hinlj hcp_in.symm hcq_in.symm hlt
                refine h_in_in_4 p q i j hi hj hpin h1 h2 hqin h3 h4 hij_ne ?_ ?_ ?_ ?_ <;>
                  (unfold cycDist; omega)
              · have ⟨h1', h2'⟩ := hgap j i hinlj hinli hcq_in.symm hcp_in.symm hgt
                refine h_in_in_4 p q i j hi hj hpin h1 h2 hqin h3 h4 hij_ne ?_ ?_ ?_ ?_ <;>
                  (unfold cycDist; omega)
            · exact absurd hqlf (hno_leaf q)
        · exact absurd hplf (hno_leaf p)
    · -- Finally: c p ∈ {1, 2}!
      -- Note: ONLY inline apex with color ∈ {1, 2} is apex(m - 3, m - 2) when seamC1 = true (color 1)!
      rw [if_neg hcp0, if_neg hcp3]
      have hcq0 : c q ≠ 0 := hceq ▸ hcp0
      have hcq3 : c q ≠ 3 := hceq ▸ hcp3
      have hap12 : ∀ (w : V), isInlineApex G w → c w ≠ 0 → c w ≠ 3 →
          ∃ (hm3' : m - 3 + 1 < m),
            G.Adj w (e' ⟨m - 3, by omega⟩).1 ∧ G.Adj w (e' ⟨m - 3 + 1, hm3'⟩).1 ∧
            seamC1 = true ∧ c w = 1 := by
        intro w hw hw0 hw3
        obtain ⟨i, hi, h1, h2⟩ := hinline_idx w hw
        have hcw := hc_in w hw i hi h1 h2
        simp only [apCol] at hcw
        by_cases h0 : i = 0 ∧ seamB2 = true
        · rw [if_pos h0] at hcw; exact absurd hcw hw3
        · rw [if_neg h0] at hcw
          by_cases hc1 : i = m - 3 ∧ seamC1 = true
          · rw [if_pos hc1] at hcw
            rcases hc1 with ⟨rfl, hc1'⟩
            exact ⟨hi, h1, h2, hc1', hcw⟩
          · rw [if_neg hc1] at hcw
            split_ifs at hcw
            · exact absurd hcw hw3
            · exact absurd hcw hw0
      -- Helper: inline apex at m - 3 (color 1, seamC1 = true) vs any spine vertex with color 1!
      have h_inm3_sp : ∀ (a b : V), isInlineApex G a → ¬ isApex G b → c a = c b → c a ≠ 0 → c a ≠ 3 →
          (2 : ℕ∞) < G.edist a b := by
        intro a b hain hb hab_c ha0 ha3
        obtain ⟨hm3', h1, h2, hc1, hca1⟩ := hap12 a hain ha0 ha3
        let ib := e'.symm ⟨b, hb⟩
        have heb : (e' ib).1 = b := congrArg Subtype.val (e'.apply_symm_apply _)
        have hcb1 : spCol ib.val = 1 := by
          have := hc_sp ib; rw [heb, ← hab_c, hca1] at this; exact this.symm
        -- When seamC1 = true: sc (m - 2) = 1, inl (m - 3) = true, sc (m - 3) = 0, so:
        --   spCol (m - 3) = 0 ≠ 1
        --   spCol (m - 2) = 3 ≠ 1
        --   spCol (m - 1) = 0 ≠ 1
        --   sc (m - 4) = 2 ≠ 1 (because sc (m - 3) = 0 and inl (m - 3) = true -> sc (m - 2) = other12 (sc (m - 4)) = 1 -> sc (m - 4) = 2!)
        --   so spCol (m - 4) = 2 ≠ 1!
        have hsc_m2 : sc (m - 2) = 1 := (hC1.mp hc1).1
        have hinl_m3 : inl (m - 3) = true := (hC1.mp hc1).2.1
        have hsc_m3 : sc (m - 3) = 0 := (hC1.mp hc1).2.2
        have hsc_m4 : sc (m - 4) = 2 := by
          have hstep : sc (m - 2) = other12 (sc (m - 4)) := by
            change spineCol inl true (m - 2) = other12 (sc (m - 4))
            rw [show m - 2 = (m - 4) + 2 by omega, spineCol_step,
              show m - 4 + 1 = m - 3 by omega, hinl_m3]
            simp only [↓reduceIte]
            exact if_pos hsc_m3
          rw [hsc_m2] at hstep
          match h : sc (m - 4) with
          | ⟨0, _⟩ => exfalso; exact hsc_adj0 (m - 4) h (by rw [show m - 4 + 1 = m - 3 by omega]; exact hsc_m3)
          | ⟨1, _⟩ => rw [h] at hstep; simp [other12] at hstep
          | ⟨2, _⟩ => rfl
        have hib_ne_m4 : ib.val ≠ m - 4 := fun h => by
          rw [h] at hcb1
          simp only [spCol, fin3To4, show m - 4 ≠ m - 1 by omega, show m - 4 ≠ m - 2 by omega,
            show m - 4 ≠ 0 by omega, ↓reduceIte, hsc_m4] at hcb1
          have := congrArg Fin.val hcb1; dsimp at this; omega
        have hib_ne_m3 : ib.val ≠ m - 3 := fun h => by
          rw [h] at hcb1
          simp only [spCol, fin3To4, show m - 3 ≠ m - 1 by omega, show m - 3 ≠ m - 2 by omega,
            show m - 3 ≠ 0 by omega, ↓reduceIte, hsc_m3] at hcb1
          have := congrArg Fin.val hcb1; dsimp at this; omega
        have hib_ne_m2 : ib.val ≠ m - 2 := fun h => by
          have hb1 : seamB1 = false := Bool.eq_false_iff.mpr (fun h => by have := (hB1.mp h).1; rw [hsc_m2] at this; exact absurd this (by decide))
          rw [h] at hcb1
          simp only [spCol, show m - 2 ≠ m - 1 by omega, hb1, hc1, Bool.false_eq_true, ↓reduceIte] at hcb1
          exact absurd hcb1 (by decide)
        have hib_ne_m1 : ib.val ≠ m - 1 := fun h => by
          have hb2 : seamB2 = false := Bool.eq_false_iff.mpr (fun h => by have := (hB2.mp h).1; rw [hsc_m2] at this; exact absurd this (by decide))
          have hb3 : seamB3 = false := Bool.eq_false_iff.mpr (fun h => by have := (hB3.mp h).1; rw [hsc_m2] at this; exact absurd this (by decide))
          rw [h] at hcb1
          simp only [spCol, hb2, hb3, Bool.false_eq_true, ↓reduceIte] at hcb1
          exact absurd hcb1 (by decide)
        rw [← heb]
        refine no_short_path_inline_spine G hain.1
          (fun h => by have := congrArg Fin.val (e'.injective h); dsimp at this; omega)
          h1 h2 (Or.inl hain) ?_ ?_ ?_ ?_
        · intro h; exact hib_ne_m3 (congrArg Fin.val (e'.injective h))
        · intro h; have := congrArg Fin.val (e'.injective h); dsimp at this; omega
        · intro hadj
          rcases (hcyc' ⟨m - 3, by omega⟩ ib).mp hadj with h | h
          · dsimp at h; have := (mod_succ_eq_iff (by omega) ib.2).mp h; omega
          · dsimp at h; have := (mod_succ_eq_iff ib.2 (by omega)).mp h; omega
        · intro hadj
          rcases (hcyc' ⟨m - 3 + 1, hm3'⟩ ib).mp hadj with h | h
          · dsimp at h; have := (mod_succ_eq_iff hm3' ib.2).mp h; omega
          · dsimp at h; have := (mod_succ_eq_iff ib.2 hm3').mp h; omega
      by_cases hp : ¬ isApex G p
      · by_cases hq : ¬ isApex G q
        · -- Both spine vertices with color ∈ {1, 2}!
          let ip := e'.symm ⟨p, hp⟩
          let iq := e'.symm ⟨q, hq⟩
          have hep : (e' ip).1 = p := congrArg Subtype.val (e'.apply_symm_apply _)
          have heq : (e' iq).1 = q := congrArg Subtype.val (e'.apply_symm_apply _)
          have hne_i : ip ≠ iq := fun h => hpq (by rw [← hep, ← heq, h])
          have h1 := hc_sp ip; rw [hep] at h1
          have h2 := hc_sp iq; rw [heq] at h2
          have hsp_eq : spCol ip.val = spCol iq.val := h1.symm.trans (hceq.trans h2)
          have hsp_ne0 : spCol ip.val ≠ 0 := h1.symm ▸ hcp0
          have hsp_ne3 : spCol ip.val ≠ 3 := h1.symm ▸ hcp3
          rw [← hep, ← heq]
          refine no_short_path_spine_spine G (fun h => hne_i (e'.injective h)) ?_ ?_
          · intro hadj
            rcases (hcyc' ip iq).mp hadj with h | h
            · exact hsp_adj12 ip iq h hsp_ne0 hsp_ne3 hsp_eq
            · exact hsp_adj12 iq ip h (hsp_eq ▸ hsp_ne0) (hsp_eq ▸ hsp_ne3) hsp_eq.symm
          · rintro z' ⟨h1', h2'⟩
            let z := e'.symm z'
            have hez : e' z = z' := e'.apply_symm_apply z'
            have hz1 := (hcyc' ip z).mp (by rw [hez]; exact h1')
            have hz2 := (hcyc' z iq).mp (by rw [hez]; exact h2')
            rcases hz1 with ha | ha <;> rcases hz2 with hb | hb
            · have hmod : (ip.val + 2) % m = iq.val := by
                rw [show ip.val + 2 = ip.val + 1 + 1 by omega, ← Nat.mod_add_mod, ha, hb]
              exact hsp_d2_12 ip iq hmod hsp_ne0 hsp_ne3 hsp_eq
            · have : ip = iq := by
                have h1'' := (mod_succ_eq_iff ip.2 z.2).mp ha
                have h2'' := (mod_succ_eq_iff iq.2 z.2).mp hb
                exact Fin.ext (by omega)
              exact hne_i this
            · have : ip = iq := by
                have h1'' := (mod_succ_eq_iff z.2 ip.2).mp ha
                have h2'' := (mod_succ_eq_iff z.2 iq.2).mp hb
                exact Fin.ext (by omega)
              exact hne_i this
            · have hmod : (iq.val + 2) % m = ip.val := by
                rw [show iq.val + 2 = iq.val + 1 + 1 by omega, ← Nat.mod_add_mod, hb, ha]
              exact hsp_d2_12 iq ip hmod (hsp_eq ▸ hsp_ne0) (hsp_eq ▸ hsp_ne3) hsp_eq.symm
        · push Not at hq
          rcases hq with hqin | hqlf
          · rw [SimpleGraph.edist_comm]; exact h_inm3_sp q p hqin hp hceq.symm hcq0 hcq3
          · exact absurd hqlf (hno_leaf q)
      · push Not at hp
        rcases hp with hpin | hplf
        · by_cases hq : ¬ isApex G q
          · exact h_inm3_sp p q hpin hq hceq hcp0 hcp3
          · push Not at hq
            rcases hq with hqin | hqlf
            · -- Both inline apices at m - 3 -> unique by hnodiam!
              exfalso
              obtain ⟨hm3', h1, h2, _, _⟩ := hap12 p hpin hcp0 hcp3
              obtain ⟨hm3'', h3, h4, _, _⟩ := hap12 q hqin hcq0 hcq3
              have hne_i : (⟨m - 3, by omega⟩ : Fin m) ≠ ⟨m - 3 + 1, hm3'⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have ⟨hdi, hdi1⟩ := hdeg_of_inl' ⟨m - 3, by omega⟩ ⟨m - 3 + 1, hm3'⟩ p hpin h1 h2 hne_i
              have hadj_i := (hcyc' ⟨m - 3, by omega⟩ ⟨m - 3 + 1, hm3'⟩).mpr (Or.inl (Nat.mod_eq_of_lt hm3'))
              exact hpq (hnodiam _ _ hadj_i hdi hdi1 p q h1.symm h2.symm h3.symm h4.symm)
            · exact absurd hqlf (hno_leaf q)
        · exact absurd hplf (hno_leaf p)

private lemma color_connected_of_spine_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (hcard5 : 5 < Fintype.card V)
    (hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
      ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2)
    (hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 → ∃ w, G.Adj u w ∧ G.Adj v w)
    [DecidablePred (fun x : V => ¬ isApex G x)]
    {m : ℕ} (hm3 : 3 ≤ m) (e : Fin m ≃ {x : V // ¬ isApex G x})
    (hcyc : ∀ i j : Fin m,
      (G.induce {x : V | ¬ isApex G x}).Adj (e i) (e j) ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val) :
    ∃ c : V → Fin 4, ∀ p q, p ≠ q → c p = c q →
      (if c p = 0 then (1 : ℕ∞) else if c p = 3 then 4 else 2) < G.edist p q := by
  classical
  let H := G.induce {x : V | ¬ isApex G x}
  -- No leaf apices exist on a cycle (every spine vertex has H-degree 2)
  have hno_leaf : ∀ w : V, ¬ isLeafApex G w := by
    intro w hw
    rcases hw with ⟨hdw, u, y, hwu, hwy, huy, hu3, hdy⟩
    have hu_nax := not_apex_of_deg_three G hu3
    let i := e.symm ⟨u, hu_nax⟩
    have hei : (e i).1 = u := congrArg Subtype.val (e.apply_symm_apply _)
    have hHdeg : H.degree (e i) ≤ 1 := by
      have := spine_deg_le_one_of_leaf G hdeg3 hnobarb hdw hwu hwy huy hu3 hdy hu_nax
      have heieq : e i = ⟨u, hu_nax⟩ := Subtype.ext hei
      rw [heieq]; exact this
    let inx : Fin m := ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
    let ipr : Fin m := ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hadj1 : H.Adj (e i) (e inx) := (hcyc i inx).mpr (Or.inl rfl)
    have hadj2 : H.Adj (e i) (e ipr) := (hcyc i ipr).mpr (Or.inr (by
      dsimp [ipr]
      have h1 : ((i.val + m - 1) % m + 1) % m = (i.val + m) % m := by
        rw [Nat.mod_add_mod]; congr 1; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]))
    have hne_np : e inx ≠ e ipr := fun heq => by
      have h := congrArg Fin.val (e.injective heq)
      dsimp [inx, ipr] at h
      have h1 := (mod_succ_eq_iff i.2 (Nat.mod_lt _ (by omega))).mp rfl
      have : (i.val + 1) % m ≠ (i.val + m - 1) % m := by
        have hm' : m ≥ 3 := hm3
        by_cases h0 : i.val = 0
        · rw [h0, Nat.mod_eq_of_lt (by omega), show 0 + m - 1 = m - 1 by omega,
            Nat.mod_eq_of_lt (by omega)]; omega
        · by_cases hlast : i.val + 1 = m
          · rw [hlast, Nat.mod_self, show i.val + m - 1 = m + (m - 2) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega), show i.val + m - 1 = m + (i.val - 1) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      exact this h
    have hsub : ({e inx, e ipr} : Finset {x : V // ¬ isApex G x}) ⊆ H.neighborFinset (e i) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset H _ _).mpr hadj1
      · exact (mem_neighborFinset H _ _).mpr hadj2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hne_np, ← SimpleGraph.degree] at hc
    omega
  -- Split on whether any inline apex exists!
  by_cases hex_in : ∃ w : V, isInlineApex G w
  · -- Rotate e so that (e' 0, e' 1) has an inline apex!
    obtain ⟨w0, hw0⟩ := hex_in
    rcases hw0 with ⟨hdw0, u0, v0, huv0_ne, hw0u, hw0v, huv0, hu03, hv03⟩
    let i0 := e.symm ⟨u0, not_apex_of_deg_three G hu03⟩
    let j0 := e.symm ⟨v0, not_apex_of_deg_three G hv03⟩
    have hei0 : (e i0).1 = u0 := congrArg Subtype.val (e.apply_symm_apply _)
    have hej0 : (e j0).1 = v0 := congrArg Subtype.val (e.apply_symm_apply _)
    have hij0 : (i0.val + 1) % m = j0.val ∨ (j0.val + 1) % m = i0.val :=
      (hcyc i0 j0).mp (show G.Adj (e i0).1 (e j0).1 by rw [hei0, hej0]; exact huv0)
    have hrot_base : ∃ (k0 : ℕ) (hk0 : k0 < m) (w : V), isInlineApex G w ∧
          G.Adj w (e ⟨k0, hk0⟩).1 ∧ G.Adj w (e ⟨(k0 + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
      rcases hij0 with h | h
      · refine ⟨i0.val, i0.2, w0, ⟨hdw0, u0, v0, huv0_ne, hw0u, hw0v, huv0, hu03, hv03⟩, ?_, ?_⟩
        · have : (⟨i0.val, i0.2⟩ : Fin m) = i0 := Fin.ext rfl
          rw [this, hei0]; exact hw0u
        · have : (⟨(i0.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j0 := Fin.ext h
          rw [this, hej0]; exact hw0v
      · refine ⟨j0.val, j0.2, w0, ⟨hdw0, u0, v0, huv0_ne, hw0u, hw0v, huv0, hu03, hv03⟩, ?_, ?_⟩
        · have : (⟨j0.val, j0.2⟩ : Fin m) = j0 := Fin.ext rfl
          rw [this, hej0]; exact hw0v
        · have : (⟨(j0.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i0 := Fin.ext h
          rw [this, hei0]; exact hw0u
    obtain ⟨k0, hk0, w_init, hw_init, hw_init0, hw_init1⟩ := hrot_base
    let shift : Fin m ≃ Fin m := {
      toFun := fun i => ⟨(i.val + k0) % m, Nat.mod_lt _ (by omega)⟩
      invFun := fun j => ⟨(j.val + m - k0) % m, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        ext; dsimp
        have h1 : ((i.val + k0) % m + m - k0) % m = (i.val + k0 + m - k0) % m := by
          by_cases h : i.val + k0 < m
          · rw [Nat.mod_eq_of_lt h]
          · have h2 : (i.val + k0) % m = i.val + k0 - m := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [h2]
            have h3 : i.val + k0 - m + m - k0 = i.val := by omega
            have h4 : i.val + k0 + m - k0 = i.val + m := by omega
            rw [h3, h4, Nat.add_mod_right]
        rw [h1, show i.val + k0 + m - k0 = i.val + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      right_inv := fun j => by
        ext; dsimp
        by_cases h : k0 ≤ j.val
        · have h1 : (j.val + m - k0) % m = j.val - k0 := by
            rw [show j.val + m - k0 = (j.val - k0) + m by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, show j.val - k0 + k0 = j.val by omega, Nat.mod_eq_of_lt j.2]
        · have h1 : (j.val + m - k0) % m = j.val + m - k0 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show j.val + m - k0 + k0 = j.val + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.2]
    }
    let e' : Fin m ≃ {x : V // ¬ isApex G x} := shift.trans e
    have hcyc' : ∀ i j : Fin m, G.Adj (e' i).1 (e' j).1 ↔
        (i.val + 1) % m = j.val ∨ (j.val + 1) % m = i.val := by
      intro i j
      change H.Adj (e (shift i)) (e (shift j)) ↔ _
      rw [hcyc (shift i) (shift j)]
      have hstep : ∀ a b : Fin m, ((a.val + k0) % m + 1) % m = (b.val + k0) % m ↔
          (a.val + 1) % m = b.val := by
        intro a b
        have h1 : ((a.val + k0) % m + 1) % m = ((a.val + 1) % m + k0) % m := by
          rw [Nat.mod_add_mod, Nat.mod_add_mod]; congr 1; omega
        rw [h1]
        constructor
        · intro h
          have : shift ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩ = shift b := Fin.ext h
          exact congrArg Fin.val (shift.injective this)
        · intro h; rw [h]
      exact ⟨fun h => h.elim (fun h1 => Or.inl ((hstep i j).mp h1)) (fun h2 => Or.inr ((hstep j i).mp h2)),
             fun h => h.elim (fun h1 => Or.inl ((hstep i j).mpr h1)) (fun h2 => Or.inr ((hstep j i).mpr h2))⟩
    have hw_init0' : G.Adj w_init (e' ⟨0, by omega⟩).1 := by
      have : shift ⟨0, by omega⟩ = ⟨k0, hk0⟩ := by ext; simp [shift, Nat.mod_eq_of_lt hk0]
      change G.Adj w_init (e (shift ⟨0, by omega⟩)).1
      rw [this]; exact hw_init0
    have hw_init1' : G.Adj w_init (e' ⟨1, by omega⟩).1 := by
      have : shift ⟨1, by omega⟩ = ⟨(k0 + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp [shift, Nat.add_comm]
      change G.Adj w_init (e (shift ⟨1, by omega⟩)).1
      rw [this]; exact hw_init1
    -- Helper: degree of endpoints of any inline edge on e'
    have hdeg_of_inl' : ∀ (a b : Fin m) (w : V), isInlineApex G w →
        G.Adj w (e' a).1 → G.Adj w (e' b).1 → a ≠ b →
        G.degree (e' a).1 = 3 ∧ G.degree (e' b).1 = 3 := by
      intro a b w hw hwa hwb hab
      rcases hw with ⟨hdw, u, v, huv, hwu, hwv, _, hu3, hv3⟩
      have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hdw) huv hwu hwv
      have hma : (e' a).1 ∈ ({u, v} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwa
      have hmb : (e' b).1 ∈ ({u, v} : Finset V) := by rw [← hnw, mem_neighborFinset]; exact hwb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hma hmb
      rcases hma with h1 | h1 <;> rcases hmb with h2 | h2
      · exact absurd (e'.injective (Subtype.ext (h1.trans h2.symm))) hab
      · rw [h1, h2]; exact ⟨hu3, hv3⟩
      · rw [h1, h2]; exact ⟨hv3, hu3⟩
      · exact absurd (e'.injective (Subtype.ext (h1.trans h2.symm))) hab
    have hdeg01 : G.degree (e' ⟨0, by omega⟩).1 = 3 ∧ G.degree (e' ⟨1, by omega⟩).1 = 3 :=
      hdeg_of_inl' ⟨0, by omega⟩ ⟨1, by omega⟩ w_init hw_init hw_init0' hw_init1' (by intro h; simp at h)
    have h01_adj : G.Adj (e' ⟨0, by omega⟩).1 (e' ⟨1, by omega⟩).1 :=
      (hcyc' ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
    -- Every inline apex attaches to (i, (i+1)%m) for a unique i < m!
    have hinline_cyc_idx : ∀ w, isInlineApex G w →
        ∃ (i : Fin m), G.Adj w (e' i).1 ∧ G.Adj w (e' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 := by
      intro w hw
      rcases hw with ⟨_, u, v, _, hwu, hwv, huv, hu3, hv3⟩
      let i := e'.symm ⟨u, not_apex_of_deg_three G hu3⟩
      let j := e'.symm ⟨v, not_apex_of_deg_three G hv3⟩
      have hei : (e' i).1 = u := congrArg Subtype.val (e'.apply_symm_apply _)
      have hej : (e' j).1 = v := congrArg Subtype.val (e'.apply_symm_apply _)
      have hij := (hcyc' i j).mp (by rw [hei, hej]; exact huv)
      rcases hij with h | h
      · refine ⟨i, hei.symm ▸ hwu, ?_⟩
        have : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := Fin.ext h
        rw [this, hej]; exact hwv
      · refine ⟨j, hej.symm ▸ hwv, ?_⟩
        have : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := Fin.ext h
        rw [this, hei]; exact hwu
    -- Furthermore, since deg(e' 0) = 3 and deg(e' 1) = 3, deg(e' 2) <= 2 and deg(e' (m - 1)) <= 2!
    have hdeg_2 : G.degree (e' ⟨2, by omega⟩).1 ≤ 2 := by
      have h12 : G.Adj (e' ⟨1, by omega⟩).1 (e' ⟨2, by omega⟩).1 :=
        (hcyc' ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Or.inl (by dsimp; exact Nat.mod_eq_of_lt (by omega)))
      have hne20 : (e' ⟨2, by omega⟩).1 ≠ (e' ⟨0, by omega⟩).1 := fun h => by
        have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega
      exact deg_le_two_of_other_deg_three G hdeg3 hsat1 hdeg01.2 h01_adj.symm h12 hdeg01.1 hne20
    have hdeg_last : G.degree (e' ⟨m - 1, by omega⟩).1 ≤ 2 := by
      have h0last : G.Adj (e' ⟨0, by omega⟩).1 (e' ⟨m - 1, by omega⟩).1 :=
        (hcyc' ⟨0, by omega⟩ ⟨m - 1, by omega⟩).mpr (Or.inr (by
          dsimp; rw [show m - 1 + 1 = m by omega, Nat.mod_self]))
      have hne_last1 : (e' ⟨m - 1, by omega⟩).1 ≠ (e' ⟨1, by omega⟩).1 := fun h => by
        have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega
      exact deg_le_two_of_other_deg_three G hdeg3 hsat1 hdeg01.1 h01_adj h0last hdeg01.2 hne_last1
    -- Therefore NO inline apex can attach to edge (m - 1, 0), (m - 2, m - 1), (1, 2), or (2, 3)!
    have hinline_not_last : ∀ w, isInlineApex G w →
        ∀ i : Fin m, G.Adj w (e' i).1 → G.Adj w (e' ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩).1 →
        i.val = 0 ∨ (3 ≤ i.val ∧ i.val + 2 < m) := by
      intro w hw i h1 h2
      have hne_i : i ≠ ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp at hv
        have := (mod_succ_eq_iff i.2 i.2).mp hv.symm; omega
      have ⟨hdi, hdi1⟩ := hdeg_of_inl' i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ w hw h1 h2 hne_i
      by_cases hi0 : i.val = 0
      · exact Or.inl hi0
      · right
        have hi1 : i.val ≠ 1 := fun h => by
          have : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨2, by omega⟩ :=
            Fin.ext (by dsimp; rw [h, Nat.mod_eq_of_lt (by omega)])
          rw [this] at hdi1; omega
        have hi2 : i.val ≠ 2 := fun h => by
          have : i = ⟨2, by omega⟩ := Fin.ext h
          rw [this] at hdi; omega
        have him1 : i.val ≠ m - 1 := fun h => by
          have : i = ⟨m - 1, by omega⟩ := Fin.ext h
          rw [this] at hdi; omega
        have him2 : i.val ≠ m - 2 := fun h => by
          have : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by dsimp; rw [h, show m - 2 + 1 = m - 1 by omega, Nat.mod_eq_of_lt (by omega)])
          rw [this] at hdi1; omega
        omega
    -- Deduce 5 ≤ m! (If m = 3 or m = 4, only inline apex is w_init, so card V <= m + 1 <= 5!)
    have hm5 : 5 ≤ m := by
      by_contra hlt
      push Not at hlt
      have hall : ∀ x : V, x ∈ insert w_init ((Finset.univ : Finset (Fin m)).image (fun i => (e' i).1)) := by
        intro x
        by_cases hx : ¬ isApex G x
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e'.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
        · push Not at hx
          rcases hx with hxin | hxlf
          · obtain ⟨i, h1, h2⟩ := hinline_cyc_idx x hxin
            have hi := hinline_not_last x hxin i h1 h2
            have hi0 : i.val = 0 := by omega
            have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            have hi1_eq : (⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨1, by omega⟩ :=
              Fin.ext (by dsimp; rw [hi0, Nat.mod_eq_of_lt (by omega)])
            rw [hi_eq] at h1; rw [hi1_eq] at h2
            have hxw : x = w_init :=
              hnodiam _ _ h01_adj hdeg01.1 hdeg01.2 x w_init h1.symm h2.symm hw_init0'.symm hw_init1'.symm
            rw [hxw]; exact Finset.mem_insert_self _ _
          · exact absurd hxlf (hno_leaf x)
      have hsub : (Finset.univ : Finset V) ⊆ insert w_init ((Finset.univ : Finset (Fin m)).image (fun i => (e' i).1)) :=
        fun x _ => hall x
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ] at hc
      have h1 := Finset.card_insert_le w_init ((Finset.univ : Finset (Fin m)).image (fun i => (e' i).1))
      have h2 := Finset.card_image_le (f := fun i : Fin m => (e' i).1) (s := Finset.univ)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    -- Every inline apex has an index i with i + 1 < m!
    have hinline_idx : ∀ w, isInlineApex G w →
        ∃ (i : ℕ) (hi : i + 1 < m),
          G.Adj w (e' ⟨i, by omega⟩).1 ∧ G.Adj w (e' ⟨i + 1, hi⟩).1 := by
      intro w hw
      obtain ⟨i, h1, h2⟩ := hinline_cyc_idx w hw
      have hi_rng := hinline_not_last w hw i h1 h2
      have hi1 : i.val + 1 < m := by omega
      have hfi : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
      have hfi1 : (⟨i.val + 1, hi1⟩ : Fin m) = ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hi1])
      exact ⟨i.val, hi1, hfi.symm ▸ h1, hfi1.symm ▸ h2⟩
    have hinline_idx_unique : ∀ w, isInlineApex G w →
        ∀ (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m),
          G.Adj w (e' ⟨i, by omega⟩).1 → G.Adj w (e' ⟨i + 1, hi⟩).1 →
          G.Adj w (e' ⟨j, by omega⟩).1 → G.Adj w (e' ⟨j + 1, hj⟩).1 → i = j := by
      intro w hw i j hi hj h1 h2 h3 h4
      have hne : (e' ⟨i, by omega⟩).1 ≠ (e' ⟨i + 1, hi⟩).1 := fun h => by
        have := congrArg Fin.val (e'.injective (Subtype.ext h)); dsimp at this; omega
      have hnw := neighborFinset_eq_pair_of_deg_le_two G (le_of_eq hw.1) hne h1 h2
      have hm3' : (e' ⟨j, by omega⟩).1 ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
        rw [← hnw, mem_neighborFinset]; exact h3
      have hm4' : (e' ⟨j + 1, hj⟩).1 ∈ ({(e' ⟨i, by omega⟩).1, (e' ⟨i + 1, hi⟩).1} : Finset V) := by
        rw [← hnw, mem_neighborFinset]; exact h4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm3' hm4'
      rcases hm3' with ha | ha <;> rcases hm4' with hb | hb
      · have := congrArg Fin.val (e'.injective (Subtype.ext ha)); dsimp at this; omega
      · have := congrArg Fin.val (e'.injective (Subtype.ext ha)); dsimp at this; omega
      · have ha' := congrArg Fin.val (e'.injective (Subtype.ext ha))
        have hb' := congrArg Fin.val (e'.injective (Subtype.ext hb))
        dsimp at ha' hb'; omega
      · have := congrArg Fin.val (e'.injective (Subtype.ext hb)); dsimp at this; omega
    -- Subcase m = 5!
    by_cases hm5_eq : m = 5
    · -- Only inline apex is w_init (on edge 0-1). Color spine [0, 1, 0, 2, 3], w_init -> 2!
      let f5 : ℕ → Fin 4 := fun k =>
        if k = 0 then 0 else if k = 1 then 1 else if k = 2 then 0 else if k = 3 then 2 else 3
      have hf5_eq : ∀ a b : Fin 5, a ≠ b → f5 a.val = f5 b.val → (a.val = 0 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 0) := by
        decide
      have hf5_two : ∀ a : Fin 5, f5 a.val = 2 → a.val = 3 := by decide
      let c : V → Fin 4 := fun x =>
        if hx : ¬ isApex G x then f5 (e'.symm ⟨x, hx⟩).val else 2
      refine ⟨c, fun p q hpq hceq => ?_⟩
      have hc_sp : ∀ i : Fin m, c (e' i).1 = f5 i.val := by
        intro i; simp [c, (e' i).2]
      have h_only_ap : ∀ x, isApex G x → x = w_init := by
        intro x hx
        rcases hx with hxin | hxlf
        · obtain ⟨i, hi, h1, h2⟩ := hinline_idx x hxin
          have hrng := hinline_not_last x hxin ⟨i, by omega⟩ h1 (by
            have : (⟨(i + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i + 1, hi⟩ :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hi])
            rw [this]; exact h2)
          have hi0 : i = 0 := by dsimp at hrng; omega
          subst hi0
          exact hnodiam _ _ h01_adj hdeg01.1 hdeg01.2 x w_init h1.symm h2.symm hw_init0'.symm hw_init1'.symm
        · exact absurd hxlf (hno_leaf x)
      by_cases hp : ¬ isApex G p
      · let ip := e'.symm ⟨p, hp⟩
        have hep : (e' ip).1 = p := congrArg Subtype.val (e'.apply_symm_apply _)
        by_cases hq : ¬ isApex G q
        · let iq := e'.symm ⟨q, hq⟩
          have heq : (e' iq).1 = q := congrArg Subtype.val (e'.apply_symm_apply _)
          have hne_i : ip ≠ iq := fun h => hpq (by rw [← hep, ← heq, h])
          have hcp := hc_sp ip; rw [hep] at hcp
          have hcq := hc_sp iq; rw [heq] at hcq
          have hval_ne : ip.val ≠ iq.val := fun h => hne_i (Fin.ext h)
          have hip5 : ip.val < 5 := by omega
          have hiq5 : iq.val < 5 := by omega
          have hpair02 : (ip.val = 0 ∧ iq.val = 2) ∨ (ip.val = 2 ∧ iq.val = 0) :=
            hf5_eq ⟨ip.val, hip5⟩ ⟨iq.val, hiq5⟩ (fun h => hval_ne (congrArg (Fin.val : Fin 5 → ℕ) h)) (hcp.symm.trans (hceq.trans hcq))
          have hcp0 : c p = 0 := by
            rw [hcp]; rcases hpair02 with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h, f5]
          rw [hcp0]; simp only [↓reduceIte]
          refine one_lt_edist_of_not_adj G hpq (fun hadj => ?_)
          have hstep := (hcyc' ip iq).mp (by rw [hep, heq]; exact hadj)
          rcases hpair02 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [h1, h2, hm5_eq] at hstep <;> omega
        · -- p spine, q = w_init (c q = 2 -> ip.val = 3)
          have hqw : q = w_init := h_only_ap q (Classical.not_not.mp hq)
          have hcq2 : c q = 2 := dif_neg hq
          have hcp2 : c p = 2 := hceq.trans hcq2
          rw [hcp2]; change (2 : ℕ∞) < _
          have hcp := hc_sp ip; rw [hep, hcp2] at hcp
          have hip5 : ip.val < 5 := by omega
          have hip3 : ip.val = 3 := hf5_two ⟨ip.val, hip5⟩ hcp.symm
          rw [hqw, ← hep, SimpleGraph.edist_comm]
          refine no_short_path_inline_spine G hw_init.1
            (fun h => by have := congrArg Fin.val (e'.injective h); dsimp at this; omega)
            hw_init0' hw_init1' (Or.inl hw_init) ?_ ?_ ?_ ?_
          · intro h; have := congrArg Fin.val (e'.injective h); dsimp at this; omega
          · intro h; have := congrArg Fin.val (e'.injective h); dsimp at this; omega
          · intro hadj; have := (hcyc' ⟨0, by omega⟩ ip).mp hadj
            dsimp at this; rw [hip3, hm5_eq] at this; omega
          · intro hadj; have := (hcyc' ⟨1, by omega⟩ ip).mp hadj
            dsimp at this; rw [hip3, hm5_eq] at this; omega
      · -- p = w_init
        have hpw : p = w_init := h_only_ap p (Classical.not_not.mp hp)
        by_cases hq : ¬ isApex G q
        · let iq := e'.symm ⟨q, hq⟩
          have heq : (e' iq).1 = q := congrArg Subtype.val (e'.apply_symm_apply _)
          have hcp2 : c p = 2 := dif_neg hp
          have hcq2 : c q = 2 := hceq.symm.trans hcp2
          rw [hcp2]; change (2 : ℕ∞) < _
          have hcq := hc_sp iq; rw [heq, hcq2] at hcq
          have hiq5 : iq.val < 5 := by omega
          have hiq3 : iq.val = 3 := hf5_two ⟨iq.val, hiq5⟩ hcq.symm
          rw [hpw, ← heq]
          refine no_short_path_inline_spine G hw_init.1
            (fun h => by have := congrArg Fin.val (e'.injective h); dsimp at this; omega)
            hw_init0' hw_init1' (Or.inl hw_init) ?_ ?_ ?_ ?_
          · intro h; have := congrArg Fin.val (e'.injective h); dsimp at this; omega
          · intro h; have := congrArg Fin.val (e'.injective h); dsimp at this; omega
          · intro hadj; have := (hcyc' ⟨0, by omega⟩ iq).mp hadj
            dsimp at this; rw [hiq3, hm5_eq] at this; omega
          · intro hadj; have := (hcyc' ⟨1, by omega⟩ iq).mp hadj
            dsimp at this; rw [hiq3, hm5_eq] at this; omega
        · exfalso; exact hpq (hpw.trans (h_only_ap q (Classical.not_not.mp hq)).symm)
    -- Main cycle case: m ≥ 6 and (e' 0, e' 1) is inline!
    · exact color_connected_of_spine_cycle_ge6 G hdeg3 hsat1 hnodiam (by omega) e' hcyc' hno_leaf
        w_init hw_init hw_init0' hw_init1' hdeg_of_inl' hinline_not_last hinline_idx hinline_idx_unique
  · -- Case 1: NO inline apex exists! Every vertex is on the cycle, so m = card V ≥ 6!
    have hno_ap : ∀ x : V, ¬ isApex G x := fun x hx =>
      hx.elim (fun h => hex_in ⟨x, h⟩) (fun h => hno_leaf x h)
    have hm6 : 6 ≤ m := by
      have hcard_eq : Fintype.card V = m := by
        have h1 : Fintype.card {x : V // ¬ isApex G x} = m := by
          rw [← Fintype.card_fin m]; exact Fintype.card_congr e.symm
        have h2 : Fintype.card {x : V // ¬ isApex G x} = Fintype.card V :=
          Fintype.card_congr (Equiv.subtypeUnivEquiv hno_ap)
        omega
      omega
    let sp : ℕ → Fin 4 := fun k =>
      if m % 3 = 0 then ⟨k % 3, by omega⟩
      else if m % 3 = 1 then if k = m - 1 then 3 else ⟨k % 3, by omega⟩
      else if k = m - 1 then 3 else if k = m - 2 then 0 else ⟨k % 3, by omega⟩
    let c : V → Fin 4 := fun x => sp (e.symm ⟨x, hno_ap x⟩).val
    refine ⟨c, fun p q hpq hceq => ?_⟩
    let ip := e.symm ⟨p, hno_ap p⟩
    let iq := e.symm ⟨q, hno_ap q⟩
    have hep : (e ip).1 = p := congrArg Subtype.val (e.apply_symm_apply _)
    have heq : (e iq).1 = q := congrArg Subtype.val (e.apply_symm_apply _)
    have hne_i : ip ≠ iq := fun h => hpq (by rw [← hep, ← heq, h])
    have hval_ne : ip.val ≠ iq.val := fun h => hne_i (Fin.ext h)
    have hcp_eq : c p = sp ip.val := rfl
    have hcq_eq : c q = sp iq.val := rfl
    have hsp_eq : sp ip.val = sp iq.val := hceq
    -- Color 3 is used at most once (only at m - 1)!
    have hne3 : sp ip.val ≠ 3 := by
      intro h3
      have h3q : sp iq.val = 3 := hsp_eq.symm.trans h3
      have his_last : ∀ k, sp k = 3 → k = m - 1 := by
        intro k hk; simp only [sp] at hk
        split_ifs at hk
        · have := congrArg Fin.val hk; dsimp at this; omega
        · assumption
        · have := congrArg Fin.val hk; dsimp at this; omega
        · assumption
        · exact absurd hk (by decide)
        · have := congrArg Fin.val hk; dsimp at this; omega
      exact hval_ne ((his_last ip.val h3).trans (his_last iq.val h3q).symm)
    by_cases hcp0 : c p = 0
    · rw [hcp0]; simp only [↓reduceIte]
      refine one_lt_edist_of_not_adj G hpq (fun hadj => ?_)
      have hstep : (ip.val + 1) % m = iq.val ∨ (iq.val + 1) % m = ip.val :=
        (hcyc ip iq).mp (by show G.Adj (e ip).1 (e iq).1; rw [hep, heq]; exact hadj)
      have h0p : sp ip.val = 0 := hcp0
      have h0q : sp iq.val = 0 := hsp_eq.symm.trans hcp0
      have hno_adj0 : ∀ a b : Fin m, (a.val + 1) % m = b.val → sp a.val = 0 → sp b.val ≠ 0 := by
        intro a b hab ha0 hb0
        have hc := (mod_succ_eq_iff a.2 b.2).mp hab
        simp only [sp] at ha0 hb0
        split_ifs at ha0 hb0 <;> (try exact absurd ha0 (by decide)) <;> (try exact absurd hb0 (by decide)) <;>
          (try (have h1 := congrArg Fin.val ha0; dsimp at h1)) <;>
          (try (have h2 := congrArg Fin.val hb0; dsimp at h2)) <;> omega
      rcases hstep with h | h
      · exact hno_adj0 ip iq h h0p h0q
      · exact hno_adj0 iq ip h h0q h0p
    · rw [if_neg hcp0, if_neg hne3]
      rw [← hep, ← heq]
      have hno_d12 : ∀ a b : Fin m,
          ((a.val + 1) % m = b.val ∨ (a.val + 2) % m = b.val) →
          sp a.val ≠ 0 → sp a.val ≠ 3 → sp a.val ≠ sp b.val := by
        intro a b hab ha0 ha3 heq'
        have hbmod : (a.val + 1 = b.val ∨ (a.val + 1 = m ∧ b.val = 0)) ∨
            (a.val + 2 = b.val ∨ (a.val + 2 = m ∧ b.val = 0) ∨ (a.val + 2 = m + 1 ∧ b.val = 1)) := by
          rcases hab with h | h
          · exact Or.inl ((mod_succ_eq_iff a.2 b.2).mp h)
          · right
            by_cases hlt : a.val + 2 < m
            · left; rw [Nat.mod_eq_of_lt hlt] at h; exact h
            · by_cases heq_m : a.val + 2 = m
              · right; left; rw [heq_m, Nat.mod_self] at h; exact ⟨heq_m, h.symm⟩
              · right; right
                have : a.val + 2 = m + 1 := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h
                exact ⟨this, h.symm⟩
        simp only [sp] at ha0 ha3 heq'
        split_ifs at ha0 ha3 heq' <;>
          (try exact absurd rfl ha0) <;> (try exact absurd rfl ha3) <;>
          (try exact absurd heq' (by decide)) <;>
          (try (have h1 := congrArg Fin.val heq'; dsimp at h1)) <;>
          (try (have h2 := congrArg Fin.val ha0; dsimp at h2)) <;> omega
      refine no_short_path_spine_spine G (fun h => hne_i (e.injective h)) ?_ ?_
      · intro hadj
        rcases (hcyc ip iq).mp hadj with h | h
        · exact hno_d12 ip iq (Or.inl h) hcp0 hne3 hsp_eq
        · exact hno_d12 iq ip (Or.inl h) (hsp_eq ▸ hcp0) (hsp_eq ▸ hne3) hsp_eq.symm
      · rintro z' ⟨h1', h2'⟩
        let z := e.symm z'
        have hez : e z = z' := e.apply_symm_apply z'
        rcases (hcyc ip z).mp (by rw [hez]; exact h1') with ha | ha <;>
          rcases (hcyc z iq).mp (by rw [hez]; exact h2') with hb | hb
        · have hmod : (ip.val + 2) % m = iq.val := by
            rw [show ip.val + 2 = ip.val + 1 + 1 by omega, ← Nat.mod_add_mod, ha, hb]
          exact hno_d12 ip iq (Or.inr hmod) hcp0 hne3 hsp_eq
        · have h1'' := (mod_succ_eq_iff ip.2 z.2).mp ha
          have h2'' := (mod_succ_eq_iff iq.2 z.2).mp hb
          exact hne_i (Fin.ext (by omega))
        · have h1'' := (mod_succ_eq_iff z.2 ip.2).mp ha
          have h2'' := (mod_succ_eq_iff z.2 iq.2).mp hb
          exact hne_i (Fin.ext (by omega))
        · have hmod : (iq.val + 2) % m = ip.val := by
            rw [show iq.val + 2 = iq.val + 1 + 1 by omega, ← Nat.mod_add_mod, hb, ha]
          exact hno_d12 iq ip (Or.inr hmod) (hsp_eq ▸ hcp0) (hsp_eq ▸ hne3) hsp_eq.symm

private lemma color_connected {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected)
    (hdeg3 : ∀ v, G.degree v ≤ 3)
    (hsat1 : ∀ v, G.degree v = 3 → ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1)
    (htri : ∀ v, G.degree v = 3 → ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v) :
    ∃ c : V → Fin 4, ∀ u v, u ≠ v → c u = c v →
      (if c u = 0 then (1 : ℕ∞) else if c u = 3 then 4 else 2) < G.edist u v := by
  classical
  by_cases hcard5 : Fintype.card V ≤ 5
  · exact color_of_card_le_five G hdeg3 hcard5
  · push Not at hcard5
    by_cases hdiam : ∃ u v, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
        ∃ y1 y2, y1 ≠ y2 ∧ G.Adj u y1 ∧ G.Adj v y1 ∧ G.Adj u y2 ∧ G.Adj v y2
    · obtain ⟨u, v, huv, hu3, hv3, y1, y2, hy12, huy1, hvy1, huy2, hvy2⟩ := hdiam
      have h4 := card_le_four_of_diamond G hconn hdeg3 hsat1 huv hu3 hv3 hy12 huy1 hvy1 huy2 hvy2
      omega
    · have hnodiam : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
          ∀ y1 y2, G.Adj u y1 → G.Adj v y1 → G.Adj u y2 → G.Adj v y2 → y1 = y2 := by
        intro u v huv hu3 hv3 y1 y2 huy1 hvy1 huy2 hvy2
        by_contra hne
        exact hdiam ⟨u, v, huv, hu3, hv3, y1, y2, hne, huy1, hvy1, huy2, hvy2⟩
      by_cases hbarb : ∃ u v, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 ∧
          ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)
      · obtain ⟨u, v, huv, hu3, hv3, hnoc⟩ := hbarb
        exact color_barbell G hconn hdeg3 hsat1 htri huv hu3 hv3 hnoc
      · have hnobarb : ∀ u v, G.Adj u v → G.degree u = 3 → G.degree v = 3 →
            ∃ w, G.Adj u w ∧ G.Adj v w := by
          intro u v huv hu3 hv3
          by_contra hno
          push Not at hno
          exact hbarb ⟨u, v, huv, hu3, hv3, fun w ⟨h1, h2⟩ => hno w h1 h2⟩
        let H := G.induce {x : V | ¬ isApex G x}
        have hsp_conn : H.Connected := spine_connected G hconn
        have hsp_deg : ∀ v : {x : V // ¬ isApex G x}, H.degree v ≤ 2 :=
          fun v => spine_deg_le_two G hdeg3 hsat1 htri v
        rcases connected_deg_le_two_path_or_cycle H hsp_conn hsp_deg with
            ⟨e, hpath⟩ | ⟨hm3, e, hcyc⟩
        · exact color_connected_of_spine_path G hdeg3 hsat1 hcard5 hnodiam hnobarb e hpath
        · exact color_connected_of_spine_cycle G hdeg3 hsat1 hcard5 hnodiam hnobarb hm3 e hcyc

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G _ hdeg3 hsat1 ⟨_, htri⟩
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ c : {x : V // G.connectedComponentMk x = C} → Fin 4,
        ∀ u v, u ≠ v → c u = c v →
          (if c u = 0 then (1 : ℕ∞) else if c u = 3 then 4 else 2) <
            (G.induce {x : V | G.connectedComponentMk x = C}).edist u v := by
    intro C
    refine color_connected (G.induce {x : V | G.connectedComponentMk x = C})
      (connected_induce_component G C) ?_ ?_ ?_
    · intro v
      rw [degree_induce_component]
      exact hdeg3 v.1
    · intro v hv
      rw [degree_induce_component] at hv
      have hle : (((G.induce {x : V | G.connectedComponentMk x = C}).neighborFinset v).filter
          (fun u => (G.induce {x : V | G.connectedComponentMk x = C}).degree u = 3)).card ≤
          ((G.neighborFinset v.1).filter (fun u => G.degree u = 3)).card := by
        refine Finset.card_le_card_of_injOn (fun u => u.1) ?_ ?_
        · intro u hu
          rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset] at hu
          rw [Finset.mem_coe, Finset.mem_filter, mem_neighborFinset]
          exact ⟨hu.1, by rw [← degree_induce_component]; exact hu.2⟩
        · intro u1 _ u2 _ h; exact Subtype.ext h
      exact le_trans hle (hsat1 v.1 hv)
    · intro v hv
      rw [degree_induce_component] at hv
      obtain ⟨x, y, hvx, hxy, hyv⟩ := htri v.1 hv
      have hxC : G.connectedComponentMk x = C :=
        (ConnectedComponent.eq.mpr hvx.reachable.symm).trans v.2
      have hyC : G.connectedComponentMk y = C :=
        (ConnectedComponent.eq.mpr hyv.reachable).trans v.2
      exact ⟨⟨x, hxC⟩, ⟨y, hyC⟩, hvx, hxy, hyv⟩
  choose cC hcC using hcomp
  refine ⟨fun v => cC (G.connectedComponentMk v) ⟨v, rfl⟩, fun u v huv hceq => ?_⟩
  by_cases hsame : G.connectedComponentMk u = G.connectedComponentMk v
  · let C := G.connectedComponentMk u
    let u' : {x : V // G.connectedComponentMk x = C} := ⟨u, rfl⟩
    let v' : {x : V // G.connectedComponentMk x = C} := ⟨v, hsame.symm⟩
    have hneq' : u' ≠ v' := fun h => huv (congrArg Subtype.val h)
    have hceq' : cC C u' = cC C v' := by
      have hrew : ∀ (C' : G.ConnectedComponent) (h : C' = C) (hv' : G.connectedComponentMk v = C'),
          cC C' ⟨v, hv'⟩ = cC C ⟨v, hv'.trans h⟩ := by
        rintro _ rfl _; rfl
      exact hceq.trans (hrew (G.connectedComponentMk v) hsame.symm rfl)
    have hlt := hcC C u' v' hneq' hceq'
    rw [induce_edist_eq] at hlt
    exact hlt
  · have htop : G.edist u v = ⊤ := by
      by_contra h
      obtain ⟨p, _⟩ := G.exists_walk_of_edist_ne_top h
      exact hsame (ConnectedComponent.eq.mpr p.reachable)
    rw [htop]
    split_ifs <;> decide
