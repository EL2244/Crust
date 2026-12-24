# The last addition

Three short pen-and-paper proofs accompany [chapter 6](../../06-exceptions.md#the-last-addition), the chapter of [this note](../../../README.md) that treats exceptional cases of scalar multiplication on P-384 and P-521. They hold for any odd group order $n$ within the stated bounds. They establish when both operands of the last addition are finite, how exceptional scalars of either sign pair up, and which two scalars are exceptional for a combined double-and-add near $2n$. By the *last addition* we mean the final addition of a scalar multiplication under a signed odd-digit recoding; a scalar counts as *exceptional* if it gives some addition operands that are equal, opposite or infinite; and a *combined double-and-add* computes a doubling and an addition in a single formula. The script [check.py](check.py) computes the exceptional scalars that the chapter cites for P-256, P-384 and P-521 and exhaustively tests every statement for small orders (`python3 check.py`, 6 s, [output](out/check.txt)). Links below point to the Lean theorems that cover parts of them.

The notation is that of the chapter. The order $n$ is odd, and the recoded scalar $K$ is odd and equals $\sum_{i<L}e_i2^i$ with signs $e_i={\pm1}$. $D$ is the sum over the set of bit positions added last (with windows, those of the lowest digit). This set has mask $M$ and leaves out the top position. $A$ is the sum over the other positions, and the last addition is $A+D=K$.

## Finite operands

Assume $|K|<n$ and $M<n$, and that bit position 0 belongs to the set. Then $n$ divides neither $A$ nor $D$. Indeed $D$ is odd, with $|D|\le M<n$. Because the sum $A$ covers the top position but not position 0, it is even and non-zero, and $|A|\le|K|+M<2n$. Within that range, any even multiple of $n$ must be zero.

The bound on $K$ cannot be dropped: $n=13$, $L=5$, $M=1$ and $K=25$ give $A=26$. For positive $K$ and under size conditions on the layout, the arrangement of digits and tables, Lean has the statement for windows ([window_last](../../../proofs/NistP/Scalar/WindowOdd.lean)). A second Lean theorem gives it for run-time combs, which double $P$ up to a few bases, points like $2^{96j}P$, before summing their digits ([column_last_select](../../../proofs/NistP/Scalar/SplitThm.lean)).

## Scalars of either sign

The signs of $-K$ are those of $K$ reversed, so $A$ and $D$ change sign with $K$, and $K$ is exceptional exactly when $-K$ is. When a scalar $k$ is recoded as $K=2k-n$, with either the point or the scalar halved, this amounts to pairing $k$ with $n-k$. If $M\le n$, the positive exceptional value is $n\oplus2M$ when that is below $n$ ([last_addition_of_le](../../../proofs/NistP/Scalar/CombPlain.lean)), and the pair is $k=(n\pm(n\oplus2M))/2$.

## A combined double-and-add near $2n$

Fix windows of $w\ge2$ bits, $n>2^{w+2}$ and an odd $K$ in $(n,2n)$, and evaluate the last step, $2R+T=K$ with $R$ the accumulator, as $(R+T)+R$. The digit $T$ is the odd number for which $|T|<2^w$ and $T\equiv K-2^w\pmod{2^{w+1}}$. Let $e=(n+2^{w-1})\bmod 2^w$, which is odd.

> **Claim.** The step is exceptional precisely for $K=2n-e$ and $K=2n-3e$.

The step is exceptional when $n$ divides $T$, $K$, $2R=K-T$, $2(R+T)=K+T$ or $2(R-T)=K-3T$. $n$ divides neither $T$ nor $K$. The remaining three numbers are even and lie strictly between $0$ and $4n$, so none of them can be a multiple of $n$ unless it equals $2n$.

- $K-T=2n$ cannot hold: $2^w$ divides $K-T$, but $4$ does not divide $2n$.
- $K+T=2n$ rewrites the congruence for $T$ as $2T\equiv2n-2^w\pmod{2^{w+1}}$, which is to say $T\equiv e\pmod{2^w}$. The bound $K<2n$ leaves $T$ positive, giving $T=e$ and $K=2n-e$.
- $K-3T=2n$ leads to $-2T\equiv2n-2^w\pmod{2^{w+1}}$, or equivalently $T\equiv-e\pmod{2^w}$. Since $T$ is negative in this case, $T={-e}$ and $K=2n-3e$.

Every step can be read backwards, which gives both values the stated digit, and $3e<n$ puts both above $n$. In the earlier windows the numbers stay below $n$, and none of these windows is exceptional, whether a window closes with an addition or with $(R+T)+R$ ([window_small, fused_small](../../../proofs/NistP/Scalar/WindowOdd.lean)). For five-bit windows on P-384, $e=3$; for these two scalars, Lean verifies that a chain whose windows close with $(R+T)+R$ has an exceptional step ([fused_fails_near_2n](../../../proofs/NistP/Scalar/WindowSchemes.lean)).
