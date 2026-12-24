# The degree bound

Following Strassen ([1973](https://doi.org/10.1007/BF01436566)), a degree argument gives a lower bound on the number of steps in a division-free doubling in [tangent coordinates](../../02-doubling.md#tangent-coordinates), with a *step* defined as a sum of products of known values. These coordinates, which [this note](../../../README.md) on P-384 and P-521 uses for doubling, extend Jacobian coordinates by the numerator of the tangent slope. The bounds proved here are at [scale](../../../README.md#background) $u=1$ (the result is not rescaled to another denominator). Starting from [free inputs](../../D-bounds.md#computational-model) (independent variables), any program for $r\ge1$ doublings that omits the denominator $Z$ needs at least $4r+1$ steps, and one that carries $Z$ at least $4r+2$. With $a=-3$ and $b$ free, any program producing the four targets of one doubling (the four values it has to output) has at least five steps, both over the curve primes (the field primes of P-384 and P-521) and in characteristic 0. The proofs here are on paper, and the bound for $a=-3$ depends on a computed degree. A separate argument in Lean, which handles more general scales, yields the bounds $4r+1$ and $4r+2$ (`doublings_reductions_le`, `doublings_reductions_le_with_Z`, [Lean](../../../proofs/NistP/Formulas/LowerBound/GrowthDoublings.lean)), and another theorem in Lean gives six steps for one doubling with fixed $a\ne0$ and $b$ free (`six_reductions_le_of_fixed_a`, [Lean](../../../proofs/NistP/Formulas/LowerBound/FixedCurve.lean)). [Appendix D](../../D-bounds.md#six-reductions) states both and uses this argument as a second one.

The targets are $X',N',L',Z'$, the tangent coordinates of the doubled point ($N=2Y$, with $L=3X^2+aZ^4$ the numerator of the tangent slope), written as in [appendix D](../../D-bounds.md#computational-model), at scale $u=1$. A multiplication is one kind of step, so the bound limits multiplications too. The field is taken to be algebraically closed, with characteristic different from 2 and 3. Any program over a subfield is also a program over the closure.

## Steps and degree

The degree of an irreducible affine variety of dimension $n$ is the largest finite number of points it has in common with an affine subspace of codimension $n$, and a union's degree is the sum of the degrees of its components. We use two standard facts: $\deg(A\cap B)\le\deg A\cdot\deg B$ (Bézout's inequality, valid without any assumption on the dimensions), and the closure of an affine-linear image of $A$ is of degree at most $\deg A$.

**Proposition.** Assume that the inputs $x$ range over an irreducible variety $V$. If the targets $F(x)$ are computed in $k$ steps, then the graph of $F$ over $V$ has degree at most $2^k\deg V$.

*Proof.* Each step $i$ receives a variable $w_i$. Its equation is $w_i=q_i(x,w_1,\dots,w_{i-1})$ for some $q_i$ of degree at most two, regardless of how many products the step sums. The intersection of the $k$ quadrics with $V\times\mathbb A^k$ is the graph $\Gamma$ of $x\mapsto(w_1,\dots,w_k)$. Hence $\deg\Gamma\le2^k\deg V$. Since each target is an affine-linear form in $x$ and $w$, the graph of $F$ is an affine-linear image of $\Gamma$. ∎

For free inputs $\deg V=1$. When $a=-3$, the inputs lie on the quartic $L=3X^2-3Z^4$ and $\deg V=4$.

**The step for $Z$.** Regard the inputs as free. The target $Z'$ vanishes at $Z=0$, while the remaining targets do not involve $Z$. Look at the earliest step $j$ after which $Z'$ is known. Then $Z'=cw_j+w$ with $c\ne0$ and $w$ known before that step. Substituting $Z=0$ expresses $w_j$ as a combination of earlier values. The outcome is a program from $X,N,L$ that computes the other targets with one step fewer.

## Computed degrees

The programs [degrees.py](../../programs/degrees.py) and [degrees.sing](../../programs/degrees.sing) use a Gröbner basis to count the solutions of a random affine-linear section. Smoothness of the graphs makes this count the sum of the intersection multiplicities, and that sum is bounded by the degree for every section with finitely many solutions. The bound calls for an inequality in this direction. A section that is not general can only undercount.

| graph | degree | computed modulo | steps at least |
|---|---|---|---|
| $X',N',L'$ from free inputs | 26 | both curve primes | 5 |
| the same with $Z'$ | 31 | both curve primes | 5, and 6 by the step for $Z$ |
| four targets, $a=-3$ | 104 | both curve primes | 5, from $4\cdot2^k\ge104$ |
| two doublings without $Z$ | 456 | 32003, 31991 | 9, and 10 with $Z$ |

The degree computed modulo a single prime bounds the degree in characteristic 0 from below: the projective closure of the graph over $\mathbb Z$ is flat, and the graph modulo the prime is a component of its fibre. The two degrees agree for all but finitely many primes. The computation leaves the exceptional primes unidentified, so it does not show 456 for the curve primes. The following section supplies the inequality needed in every characteristic. `sh run.sh` invokes [degrees.py](../../programs/degrees.py) and [degrees.sing](../../programs/degrees.sing) ([output](out/degrees.txt)).

## The degree of r doublings exceeds 16^r

Let $D(X,N,L)=(X',N',L')$. A triple $(X,N,L)$ is the point $(X,N/2)$ on the cubic $y^2=x^3+ax+b$ with $a=L-3X^2$ and $b=N^2/4-X^3-aX$. Its image is the double of the point over the denominator $Z'={-N}$, on the cubic with $aN^4$ and $bN^6$.

**Proposition.** For $r\ge1$ the graph of $D^r$ has degree greater than $16^r$. As a result, $r$ doublings cannot be done in fewer than $4r+1$ steps without $Z$, or in fewer than $4r+2$ with it.

*Proof.* Fix $c_1,c_2$ with $c_2\ne0$ and $c_2^2\ne4c_1^3$, and let $\ell$ be the line of triples $(c_1,c_2,t)$. No triple of $\ell$ lies on the cusp $y^2=x^3$ or is a singular point of its cubic. The discriminant of the cubic is a polynomial of degree three in $t$.

*Fibres.* Consider a point $Q$ with $y\ne0$ on a cubic other than the cusp. We must have $N\ne0$, because for a preimage with $N=0$ the image's cubic would have the coefficients $a'=b'=0$ (its $aN^4$ and $bN^6$). Each preimage is accordingly described by a point $R$ of the same cubic with $2R=Q$ together with a value $N$ satisfying $N^4=-2y(R)$. Here $y(R)\ne0$, since $2R$ is finite. On a smooth cubic this yields $4\cdot4=16$ preimages, and on a nodal one $2\cdot4$. Every one of them is once more of this kind.

It follows that $C=D^{-r}(\ell)$ has finite fibres over $\ell$, that it is a curve on each component of which $t$ is not constant, and that all but at most three values of $t$ are taken at exactly $16^r$ points. Because the Jacobian determinant of $D$ is $-8N^9$, the curve $C$ is smooth and $t$ is unramified on it. Hence $t$ is separable on each component, and its poles at the places at infinity of $C$ have total order $16^r$.

*A pole of $X$ at finite $t$.* With $v=N^2X$, the expressions $X'=L^2-2v$, $N'=2L^3-6Lv+N^4$ and $L'=(L^2-3v)^2+LN'$ are polynomials in $N,v,L$. At $N=0$ they describe the point $x=L^2-2v$, $y=L(x-v)$ of $y^2=(x-v)^2(x+2v)$. Every point of every nodal cubic arises in this way, from at most two pairs $(v,L)$, with $v\ne0$. Fix a root $t_0$ of the discriminant, and choose $(v_0,L_0)$ over a preimage of $(c_1,c_2,t_0)$ under $D^{r-1}$.

In the space of $(N,v,L)$, the two equations placing the result on $\ell$ hold at $(0,v_0,L_0)$; hence some component of dimension at least one passes through this point. This component is not contained in $N=0$, since on that locus the point lies on a singular cubic, and each of its images lies on one as well, which confines its image on $\ell$ to at most three triples, and the fibres are finite. Consequently the component gives a place of $C$ at which $N=0$, $v=v_0\ne0$ and $t=t_0$. At that place $X=v/N^2$ has a pole while $t$ has none.

*The section.* For all but finitely many $d$, the function $\varphi=t-dX$ is separable on each component of $C$, while at each place the order of its pole is the larger of the pole orders of $t$ and $X$. Its degree accordingly exceeds $16^r$, and the equation $\varphi=c$ has that number of solutions in $C$ for all but finitely many $c$. Those solutions are the points of the graph of $D^r$ on an affine subspace of codimension three. The step for $Z$ applies unchanged, as the last denominator is $Z$ times a product of the values $N$. ∎

For $r=1$ and general $c_1,c_2$ the discriminant has three simple roots. They give three such places, with poles of order two; the section has $16+6=22$ points, as computed by [degrees.py](../../programs/degrees.py).
