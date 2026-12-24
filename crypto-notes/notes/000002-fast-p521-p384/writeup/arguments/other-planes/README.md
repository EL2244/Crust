# Other planes and tripling

For P-384 and P-521, the curves of [this note](../../../README.md), none of the programs we know on the planes considered here gives a doubling cheaper than the one in the [slope plane](../../02-doubling.md#the-slope-plane). A plane here is a projective plane whose points cover the pairs of a curve and a point $\pm P$ up to isomorphism; a [plane model](../../D-bounds.md#plane-models) is one birational to these pairs. The slope plane is the plane model $(\sigma:t:e)$, where $\sigma$ is the sum of the tangent slopes at $P$ and $2P$, and $t$ and $e$ are the differences $x(P)-x(2P)$ and $x(2P)-x(4P)$ divided by $\sigma$. It doubles in two [rounds](../../01-problem.md#cost-of-a-formula) of four multiplications, a round being a set of independent multiplications computed in parallel.

Both our triplings, one in four rounds and one in the slope plane, use more multiplications per bit than the seven or eight of a doubling in [tangent coordinates](../../02-doubling.md#tangent-coordinates), the Jacobian coordinates extended by the numerator of the tangent slope ([appendix D](../../D-bounds.md#other-planes-and-tripling)). The Hesse pencil has a complete doubling, in rounds of five and three multiplications, yet that doubling depends on a rational triangle of flexes. Such a triangle is three lines through the nine flexes, with the set of these lines defined over $\mathbb F_p$, and neither curve has one. The proofs are on paper. Lean has the fact that the 3-division polynomials of the two curves have no rational root, and the correctness of the linked formulas of the [formula catalogue](../../../formulas/README.md). [programs.py](programs.py) checks the identities and counts ([output](out/programs.txt)) and also the first round of appendix D's line model, namely the $x$-only model of $y^2=x^3+lx+l$ with $l$ taken as a coordinate; up to linear changes this is the only other plane model with a doubling of degree four (argued).

The characteristic is neither 2 nor 3; $𝒮$ denotes the surface of pairs $(E,\pm P)$ up to isomorphism.

## Doubling on the Hesse pencil

Let $E_c$ be $x^3+y^3+z^3=cxyz$. It is smooth exactly if $c^3\ne27$. With the flex $(1:-1:0)$ chosen as the neutral point, negation swaps $x$ and $y$. Since a point of the plane with $xyz\ne0$ lies on one member, the plane is a model of the triples consisting of a curve, a marking of its 3-torsion with fixed Weil pairing, and a point. It covers $𝒮$ with degree 24: over each $j$ lie twelve values of $c$, and each member contains the two points $P$ and $-P$. The point in the plane is itself the point of the curve, and no scale or sign has to be kept beside it. In the slope plane, by contrast, a point determines the curve and $\pm P$ only up to isomorphism. Its [scale](../../02-doubling.md#recovering-the-scale), the common factor of the stored $\sigma,t,e$, must be kept to return to the given curve and to distinguish $P$ from $-P$.

**Proposition.** For each point $P=(x:y:z)$ of a smooth member, $-2P=T$, where $T=\bigl(x(y^3-z^3):y(z^3-x^3):z(x^3-y^3)\bigr)$.

*Proof.* The three forms vanish together only at the points with two zero coordinates, which lie on no $E_c$, and where $x^3=y^3=z^3$, which forces $c^3=27$. So $T$ is defined. The gradient of the cubic at $P$ is $(3x^2-cyz,\,3y^2-cxz,\,3z^2-cxy)$, and its product with $T$ is zero identically, so $T$ is on the tangent. Let $xyz\ne0$. The identity $xyz\,(T_1^3+T_2^3+T_3^3)=(x^3+y^3+z^3)\,T_1T_2T_3$ puts $T$ on $E_c$. If $T=P$, then $y^3-z^3$, $z^3-x^3$ and $x^3-y^3$ are equal, and their sum is zero, so all vanish, which is excluded. Hence $T$ is the third point of the tangent. If $xyz=0$, then $P$ is one of the nine flexes, for instance $(0:y:z)$ with $y^3=-z^3$, and $T=(0:yz^3:-zy^3)=P=-2P$. ∎

The forms have finitely many common zeros, which rules out a common factor, and the map is of degree four. Each form is a product such as $x(y-z)\cdot(y^2+yz+z^2)$. The sum of the three first factors vanishes, and all six factors, first and second alike, lie in the span of five products: $x(y-z)$, $y(z-x)$, $x(2x+y)$, $y(2y+z)$, $z(2z+x)$. The outcome is rounds of five and three.

## Triangles of flexes

On a cubic whose neutral point is a flex, the 3-torsion points are the nine flexes. If $G$ is a subgroup of order three, the three points in any one of its three cosets have sum zero, which makes them collinear. From the four subgroups come four triangles, $xyz=0$ among them. Frobenius permutes the triangles the way it permutes the subgroups, and a subgroup is given by the $x$-coordinate of its two non-zero points, a root of the 3-division polynomial. As a result, a triangle is rational as a set of three lines if and only if this polynomial has a root in $\mathbb F_p$. For P-384 and P-521 it has none ([Lean](../../../proofs/NistP/Spec/Facts.lean)), being irreducible for P-384 and splitting into two quadratics for P-521.

The rounds of five and three cannot be used, as their coordinates are the sides of a triangle.

## The pencil with b fixed

Hold $b\ne0$ fixed and use $(x,a)$ as coordinates for the points $\pm P$ on $y^2=x^3+ax+b$. Two such pairs are isomorphic precisely when $(x',a',b)=(u^2x,u^4a,u^6b)$, in other words, for $u^2$ a cube root of unity. As a result, three points of the plane lie over a general pair of $𝒮$. The [doubling](../../../formulas/catalogue/doubling/dbl-xonly-line-model.formula) has three quartic forms that have no common factor.

## Triplings

A tripling covers $\log_23=1.585$ bits, so it outperforms doublings of seven, eight or nine multiplications only if it needs fewer than 11.1, 12.7 or 14.3. Both triplings below carry the full scale, which in the slope plane is the common factor $\kappa$ of the state $(\sigma:t:e)$. A doubling in that plane can instead use one multiplication to update a value $\eta$ satisfying $\kappa^3=\eta^3\sigma$, and the scale is recovered from $\eta$ at the end ([chapter 2](../../02-doubling.md#recovering-the-scale)).

| step | multiplications | per bit | rounds of four per bit |
|---|---|---|---|
| doubling in tangent coordinates | 7 or 8 | 7 or 8 | 3, or [2.5](../../../formulas/catalogue/doubling/dbl2-five-rounds-11m9s.formula) with ten multiplications |
| doubling in the slope plane | 8 with $\eta$, 9 with the full scale | 8 or 9 | 2 with $\eta$ |
| [tripling in four rounds](../../../formulas/catalogue/lanes/tpl-frame-4r4.formula) | 14 | 8.8 | 2.52 |
| tripling in the slope plane | 17 | 10.7 | |

Applied to a state $(\sigma:t:e)$ of the slope plane, the [tripling](../../../formulas/catalogue/doubling/plane-tpl-12m5s.formula) gives $\sigma'=C^3$, $t'=tD^2$, $\sigma'+t'+e'=e^4(\sigma+t+e)D$, with $C$ a cubic form and $D$ a quartic form, both in $\sigma$, $t$ and $e$. The degree is nine, as the forms have no common factor.
