# Five reductions on a fixed curve

Below is the paper proof of a bound from [appendix D](../../D-bounds.md#six-reductions) of [this note](../../../README.md), on fast P-384 and P-521. The bound concerns periodic programs, meaning chains of doublings in which each doubling performs the same steps. It counts [reductions](../../01-problem.md#cost-of-a-formula), the operation that brings a double-width result back down to field size. On every curve that has no rational point of order two and is not isogenous, over the algebraic closure, to a curve with $j=0$, a periodic, division-free chain of doublings with one [scale](../../03-addition.md#scales-and-isomorphic-curves), a factor whose powers multiply all its values, reduces at least five values per doubling. It reduces at least six if $Z$, the scale of Jacobian coordinates, is kept separately. Both bounds hold over fields of characteristic other than 2 and 3, in the model set out in the [claim](#claim). P-384 and P-521 satisfy both conditions on the curve.

Lean shows that at least four values are needed. It also reduces the four-value case to a single functional equation, $u\circ[2]=R(u)$, in which $u$ is a quotient of powers of two values and $R$ a rational function. Lean does not check two steps: that the equation [makes the curve isogenous](#the-equation-forces-j0) to one with $j=0$, and that [our curves are not](#p-384-and-p-521). For programs on P-384 and P-521 that hold $xZ^2$ or express $x$ as a quotient of two forms of one weight in their values, Lean checks every step of the bound of five (`isLeast_five_values`, [Periodic](../../../proofs/NistP/Formulas/LowerBound/Periodic.lean)).

## Claim

Throughout, $k$ is a field whose characteristic is neither 2 nor 3, and $E:y^2=x^3+ax+b$ is an elliptic curve over $k$ that lacks a rational point of order two and is not isogenous, over the algebraic closure, to a curve with $j=0$. Consider programs that reduce $K$ values in every doubling:

- value $i$ of doubling $n$ is $\varphi_i(2^nP)\,\lambda_n^{w_i}$, where $\lambda_{n+1}=\psi(2^nP)\,\lambda_n^D$, for non-zero functions $\varphi_i,\psi\in k(E)$ and integers $w_i\ge1$, $D\ge2$. Its weight, that is, its degree in the indeterminate $\lambda_0$, is $w_iD^n$;
- each value is a linear combination of products of two values of any age, that is, from any doubling, with the two weights in each product summing to the weight of the value. The constants lie in $k$, possibly depending on the curve, and the equations are identities of functions on $E$;
- at least one weight-0 monomial in the values (a quotient from which the scale cancels) is non-constant, so that the values say something about the point.

Then $K\ge5$. If, in addition, the program holds a $Z$ of the same form, updated as $Z'=vZ$ with $v$ a combination of values of a single weight, and $Z$ is used in no other value, then $Z'$ is a further reduction, bringing the total to at least six. Here it suffices that some monomial of weight 0 in the values and $Z$ is non-constant.

A factor may be a sum of values, even ones with different weights. Once the product is expanded, the terms of other weights cancel, $\lambda_0$ being an indeterminate. A term can also consist of one earlier value of the same weight. There are finitely many values of any given weight, which is why substituting their equations ends in a combination of products. The claim is silent on reduced values of mixed weight, on several independent scales, on steps that differ from one doubling to the next, on unreduced factors and on division. Whenever $Z$ feeds other values it is one of the $K$, and the claim gives five in total.

The bound is attained and each hypothesis on the curve is needed, as programs in [Lean](../../../proofs/NistP/Formulas/LowerBound/PeriodicWitness.lean) show:

| curve | values | theorem |
|---|---|---|
| any | five: the [tangent coordinates](../../02-doubling.md#tangent-coordinates) $X,N,L$, $g=N^2$ and the value $D=L^2-3gX$ of appendix D, which is not the exponent $D$ of the claim, with $Z'={-N}Z$ | `exists_run_five` |
| any | five, tracking only the $x$-coordinate, the scale among them | `exists_run_five_x` |
| $a=0$ and $\sqrt{-3}\in k$ | four, with $Z'=2YZ$ | `exists_run_four` |
| a rational point of order two | four, tracking only the $x$-coordinate | `exists_run_four_of_root` |

If a curve over $\mathbb F_p$ has $j=0$ and odd order, then $p\equiv1\pmod3$. Hence $\sqrt{-3}$ lies in the field, and the third row applies to the curve.

## P-384 and P-521

Both curves have odd order, so they have no rational point of order two. Let $t=p+1-\#E(\mathbb F_p)$ be the trace. Here $t\ne0$ and $4p-t^2\equiv1\pmod3$ (`trace_facts`, [Lean](../../../proofs/NistP/Formulas/LowerBound/PeriodicWitness.lean)). The bound $0<|t|\le2\sqrt p<p$ makes the curve ordinary, with endomorphism algebra $\mathbb Q(\sqrt{t^2-4p})$. Isogenous curves share this algebra. The algebra of a curve with $j=0$ contains a cube root of unity. An isogeny to such a curve would make $4p-t^2$ three times a square, contrary to the congruence.

## Removing $Z$

If some monomial of weight 0 in the values and $Z$ is not constant, then some monomial in the values alone is not constant (`moves_of_beside`, [Lean](../../../proofs/NistP/Formulas/LowerBound/PeriodicScale.lean)). Suppose instead that all of the latter are constant. Then $v$ is a constant multiple of a value. Let $Z$ and $v$ have weights $w_Z$ and $w_v$, so that $w_v+w_Z=Dw_Z$, put $\theta=v^{w_Z}/Z^{w_v}$, and let $v'$ be $v$ one doubling later. Then $\theta\circ[2]=v'^{\,w_Z}/(vZ)^{w_v}=\theta\cdot(v'/v^D)^{w_Z}$, and the last factor is a constant. Comparing degrees gives $4\deg\theta=\deg\theta$, so $\theta$ is constant, and with it every monomial of weight 0 in the values and $Z$.

## Four values give a functional equation

In [PeriodicDefs](../../../proofs/NistP/Formulas/LowerBound/PeriodicDefs.lean), the model above is `Run`. The second condition is `Computes`. The third is `Moves`, which requires some quotient $f^{w_g}/g^{w_f}$ of two values to be non-constant; if every such quotient is constant, every monomial of weight 0 is also constant. Two theorems in [Periodic](../../../proofs/NistP/Formulas/LowerBound/Periodic.lean) apply.

- `four_le_values`: $D\ge4$ and $4D\le2^K$, so $K\ge4$.
- `exists_lattes_of_four_values`: if $K=4$ and the cubic $x^3+ax+b$ has no root in $k$, there are two values $X,Y$ whose weights are in the ratio $2:3$, the function $u=Y^2/X^3$ is nonconstant, and

```math
u\circ[2]=R(u),\qquad R(u)=\frac{(\gamma u^2+\delta u+\varepsilon)^2}{(\alpha+\beta u)^3},\qquad \beta\ne0,\quad \gamma\alpha^2-\delta\alpha\beta+\varepsilon\beta^2\ne0 .
```

The proofs sort the values by weight and follow one number: the values known so far map the pairs $(P,\lambda_0)$ onto a surface in affine space, and the number is the degree of that surface times the degree of the map. A step, which computes one more value, at most doubles this number, and a period, the steps of one whole doubling, multiplies it by at least $4D\ge16$. With four values every step doubles it, which forces the weights $1,1,2,2$ or $2,3,4,6$, up to a common factor. The weights $1,1,2,2$ split the doubling of a quotient into two quadratic maps, and that needs a root of the cubic ([NoQuadratic](../../../proofs/NistP/Formulas/LowerBound/NoQuadratic.lean)). The weights $2,3,4,6$ force the steps of the four-value program for $j=0$ (`exists_run_four` above), which give the equation.

## The equation forces $j=0$

We work over the algebraic closure. The numerator of $R$ does not vanish at $u_0=-\alpha/\beta$, so $R$ has a pole of order three there.

1. *Separability.* In characteristic $p$, if $u=s^p$, then $s$ satisfies the same equation with the $p$-th roots of the coefficients and has smaller degree. Hence we may take $u:E\to\mathbb P^1$ separable.
2. *The correspondence.* Define $\Gamma=\lbrace(P,Q):u(P)=u(Q)\rbrace\subset E\times E$. Since it is the preimage of the diagonal of $\mathbb P^1\times\mathbb P^1$, it is a finite union of irreducible curves, each of which maps onto $E$ under both projections. The function fields of these curves are the fields $\bar k(E)(\xi)$, with $\xi$ ranging over the conjugates of a generator of $\bar k(E)$ over $\bar k(u)$. These fields are separable over $\bar k(E)$; their compositum is the Galois closure of $u$.
3. *The action of doubling.* The map $\Phi=[2]\times[2]$ is finite and étale, and the equation implies $\Phi(\Gamma)\subset\Gamma$. Consequently $\Phi$ maps each component $C$ onto a component $C'$. Pulling back the normalisation $\tilde C'$ along $\Phi$ yields a scheme that is étale over $\tilde C'$, hence smooth, and finite and birational over $\Phi^{-1}(C')$. It follows that $\tilde C$ is one of its components, and $\tilde C\to\tilde C'$ is unramified.
4. *Every component has genus one.* Some iterate $\Phi^m$ takes $C$ onto a component $C_0$ with $\Phi^r(C_0)=C_0$ for an $r\ge1$. The first projection turns $\Phi^r$ into $[2^r]$, so $\tilde C_0$ covers itself, unramified, with degree $4^r$. Riemann–Hurwitz gives $2g-2=4^r(2g-2)$, so $g=1$, and $\tilde C$ is an unramified cover of $\tilde C_0$ and has genus one too.
5. *The Galois closure.* A separable map between curves of genus one is unramified. As a result, each $\tilde C$ is unramified over $E$, as is the curve $\tilde E$ of the compositum, which has genus one and is isogenous to $E$.
6. *An automorphism of order three.* Pick a point $P$ such that $u(P)=u_0$. As $[2]$ is unramified and ramification indices multiply, $e_u(2P)=3e_u(P)$. The inertia group of $\tilde E\to\mathbb P^1$ at a point of $\tilde E$ above $2P$ has order $e_u(2P)$ and contains an element of order three. Taken with that point as origin, $\tilde E$ is an elliptic curve that has an automorphism of order three, and this forces $j(\tilde E)=0$.

The hypothesis on $E$ rules this out, so $K\ne4$ and $K\ge5$. Doublings that give ${-2P}$ in place of $2P$, which the two theorems in Periodic permit, are handled by the same argument. For $Z$, `moves_of_beside` is stated for doublings that give $2P$, and the proof written above covers ${-2P}$ without change. ∎
