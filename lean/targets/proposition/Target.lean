import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v : V, G.degree v ≤ 3) →
    (∀ v : V, G.degree v = 3 →
      ((G.neighborFinset v).filter (fun u => G.degree u = 3)).card ≤ 1) →
    ((∃ v : V, G.degree v = 3) ∧
      (∀ v : V, G.degree v = 3 →
        ∃ x y : V, G.Adj v x ∧ G.Adj x y ∧ G.Adj y v)) →
    ∃ c : V → Fin 4, ∀ u v : V, u ≠ v → c u = c v →
      (if c u = 0 then (1 : ℕ∞) else if c u = 3 then 4 else 2) < G.edist u v
