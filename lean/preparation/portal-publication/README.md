# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Larotonda–Rey Problem 3.13 on local flatness of commutator lines (unnormalized Finsler norms)

## Original statement

    Let $n\ge 1$ and let $F$ be an Ad-invariant Finsler norm on the real vector space $\mathfrak u_n=\{Y\in M_n(\mathbb C):Y^*=-Y\}$. For $V,X\in\mathfrak u_n$, write an orthogonal spectral decomposition $V=i\sum_j v_jP_j$ with distinct real $v_j$. Put
    
    $$X_C=\sum_{j\ne k}P_jXP_k,\qquad [X,V]=XV-VX.$$
    
    A skew-Hermitian matrix $N$ is norming for $V$ if its trace functional $\varphi_N(Y)=-\operatorname{Re}\operatorname{tr}(NY)$ has dual norm one and $\varphi_N(V)=F(V)$. Suppose every such $N$ commutes with $X_C$. Must there exist $\delta>0$ such that
    
    $$F(V+s[X,V])=F(V)\qquad\text{for every }s\in\mathbb R\text{ with }|s|<\delta?$$

## Source or original work

    Gabriel Larotonda and Iván Rey, Weakly invariant norms: Geometry of spheres in the space of skew-Hermitian matrices, arXiv:2302.05957v1 (2023). DOI 10.1016/j.laa.2023.08.023. §3.3, Problem 3.13, printed and PDF p. 26. “Does [N, X_C] = 0 for all N norming V imply that ‖V + s[X,V]‖ = ‖V‖ in some interval |s| < δ?” Definition 2.1 and Remark 2.4 are on p. 3, Remark 2.7 on p. 4, Definition 2.21 on p. 10, and Definition 2.30 on p. 14.

## Definitions and assumptions

    On $\mathfrak u_n$, require $F(Y)\ge0$, $F(Y)=0\iff Y=0$, $F(Y+Z)\le F(Y)+F(Z)$, $F(rY)=rF(Y)$ for $r\ge0$, and $F(UYU^*)=F(Y)$ for every unitary $U$. Define the dual norm by $F^*(N)=\sup\{\varphi_N(Y):Y\in\mathfrak u_n,\ F(Y)\le1\}$, without an absolute value in the supremum. The projections $P_j$ are nonzero, self-adjoint, idempotent, pairwise orthogonal, and sum to the identity.
    
    The frozen ambient-matrix formulation follows the archived TrureTuring claim. Its $F:M_n(\mathbb C)\to\mathbb R$ is constrained only on $\mathfrak u_n$. It includes $V=0$, requires existence of a norming matrix and spectral decomposition for every $V$, and asserts the implication for every such decomposition and every skew-Hermitian $X$. Definition 2.30 in the paper introduces the decomposition for nonzero $V$, and Remark 2.4 chooses the scale $F(iP)=1$ for rank-one orthogonal projections. The frozen formulation uses Definition 2.1 without imposing that scale convention.
