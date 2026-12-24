# Ladders with one scale

For ladders whose state holds a single [scale](../../03-addition.md#scales-and-isomorphic-curves), or common denominator, for all its values, appendix D of [this note](../../../README.md) on fast P-384 and P-521 states a bound under [two rounds](../../D-bounds.md#two-rounds). That bound is proved here by hand only.

## The bound

A division-free ladder whose state has a single scale, whose steps of $r$ bits are identities in the running point (states and steps as defined next), and whose schedule does not depend on the bits, needs more than two rounds per bit at any width, if the prime order of the point exceeds $2^r$ and does not divide the degree $d$ defined below.

Let $E$ be an elliptic curve over an algebraically closed field of characteristic other than 2, $P\in E$, $r\ge1$ and $m=2^r$. A *state* consists of values $f_i(Q)\lambda^{w_i}$, with non-zero functions $f_i$ on $E$, positive integers $w_i$ and one scale $\lambda$, such that some monomial of weight 0 in the values is not constant. A *step* for $j\in\lbrace0,\dots,m-1\rbrace$ is a division-free program of $t_j$ rounds, with any constants, that maps the values at $(Q,\lambda)$ to those at $(mQ+jP,\psi_j(Q)\lambda^{D_j})$, as an identity in $Q$ and $\lambda$. Let $A$ be the least $\mathbb Q$-divisor with $\operatorname{div}f_i+w_iA\ge0$ for all $i$, let $NA$ be integral, and put $d=N\deg A$.

**Proposition.** Every step has $t_j\ge2r$. If $t_j=t_{j'}=2r$, then $md(j-j')P=O$.

*Proof.* Note that $d>0$, since otherwise $\operatorname{div}f_i=-w_iA$ and every monomial of weight 0 is constant. An output is a polynomial in the values of degree at most $2^t$, and the part of it with the right weight computes it. The heaviest value gives $D\le2^t$. Setting $\tau(Q)=mQ+jP$, each $(f_i\circ\tau)\psi^{w_i}$ is a polynomial in the $f$ of weight $Dw_i$, which makes its divisor at least $-Dw_iA$. Since $\tau^*A-\operatorname{div}\psi$ is the least divisor for these functions, $\tau^*A-\operatorname{div}\psi\le DA$. Degrees give $m^2\le D\le2^t$. In the case $t=2r$ the inequality is an equality and $\tau^*(NA)$ is linearly equivalent to $m^2NA$. Denote by $S\in E$ the sum of $NA$. The points lying over $R$ form a coset of $E[m]$ whose sum is $m(R-jP)$; this yields $mS-mdjP=m^2S$. Subtract the equations for $j$ and $j'$. ∎

If $P$ has prime order $n>m$ and $n\nmid d$, at most one of the $2^r$ steps has $2r$ rounds, and any schedule independent of the bits needs at least $2r+1$ rounds for $r$ bits.

A weaker version applies to fewer than $n$ kinds of state, selected by the earlier bits, over the closure of a finite field. Here each $A$ is scaled by the largest weight of its state and by a common $N$, with $n$ assumed to divide none of the resulting degrees. If no step had more than $2r$ rounds, the degree could not increase along a path. Consequently, some set of kinds closed under the steps would share a single degree $d$. In that case the sums on the $n$-primary part follow $S\mapsto mS+djP$ and take at least $n$ values. Therefore, for every block length $r$, some step has at least $2r+1$ rounds. The condition on the divisor class is that of [Kohel](https://arxiv.org/abs/1601.03665), Theorem 4.1.
