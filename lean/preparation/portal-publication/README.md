# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A four-color packing question for one-saturated subcubic graphs

## Original statement

    Does every finite, simple, undirected, $1$-saturated subcubic graph $G$ with $g_3(G)=3$ admit a $(1,2,2,4)$-packing coloring?
    
    Such a coloring assigns the vertices to four labeled color classes $V_1,V_2,V_3,V_4$, which may be empty. For $S=(s_1,s_2,s_3,s_4)=(1,2,2,4)$, any two distinct vertices $u,v\in V_i$ must satisfy $d_G(u,v)>s_i$. The two classes with threshold $2$ are separate colors.

## Source or original work

    Ayman El Zein and Maidoun Mortada, arXiv preprint 2603.25113, version one, 2026. Section Five, Problem One, second subquestion, on page twenty-five.

## Definitions and assumptions

    A graph is subcubic if every vertex has degree at most $3$. It is $1$-saturated if every vertex of degree $3$ has at most one neighbor of degree $3$. The local girth of a vertex is the length of a shortest cycle containing it, or $\infty$ if no such cycle exists. As in the displayed definition in the paper, $g_3(G)$ is the maximum local girth over vertices of degree $3$. Thus $g_3(G)=3$ requires at least one degree-three vertex and requires every degree-three vertex to belong to a triangle. Vertices in distinct connected components are at infinite distance.
