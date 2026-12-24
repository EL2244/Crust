# Listings and short arguments on divsteps

Here we take up four alternatives to the [half-delta divstep](../../07-inversion.md#divsteps), Bernstein and Yang's divstep with its counter started at $c=0$, which [chapter 7](../../07-inversion.md) of [this note](../../../README.md) describes for inversion on P-384 and P-521. None of the four is specific to these two curves:

- [radix 4](#radix-4-in-17-instructions): a 17-instruction listing, tested on words;
- [steps that compare sizes](#steps-that-compare-sizes): 2.0 steps per bit with a step of seven instructions, but inner batches (runs of steps on two packed words, each holding the low bits and the top bits of one number) are half as long as those of half-delta; for packed words the evidence is a computation covering every pair below $2^{13}$;
- [the rule without a counter](#the-rule-without-a-counter), which swaps whenever $g$ is odd: a pen-and-paper proof that its worst case is at least quadratic;
- [a sign automaton](#a-rule-with-fewer-steps-than-half-delta), a rule in which the sign of each step is a state fixed by the preceding step; its bound on the number of steps, computed in integers by propagating convex hulls of the pairs $(f,g)$ through the steps, is 0.6% (384 bits) and 0.7% (521 bits) below the exact half-delta counts.

Running `sh run.sh` produces [out/words.txt](out/words.txt) and [out/sizes.txt](out/sizes.txt). The script [listings.py](../divstep-rules/listings.py) executes both listings below on words, instruction by instruction.

## Radix 4 in 17 instructions

A step halves twice. Keep $A=64f$, $B=128g+\epsilon$ with $\epsilon\in\{0,1\}$, and $K=2^{63}+c$, where $c$ is the counter of the divstep. The first half adds $f$ to an odd $g$. If the halved value is odd, the second half subtracts $f$ when $g$ was odd or $c\ge0$, and adds it otherwise. A swap happens if $c\ge0$ and $4\nmid g$, and the low byte of $H=64g$ is nonzero exactly if $4\nmid g$. In the listing, `sign` is the sign flag of $S$, which is set just for a swap.

```
m = not K    i = K + 2    n = K >> 63    H = B >> 1    T = bzhi(A, B)          carry: g is odd
G = H + T    H1 = G >> 1    F = H    F = carry ? F : H1    n = carry ? −1 : n    m = m + 1 + carry
U = bzhi(A, G)    X = U xor n    B' = H1 + X + 1
S = bzhi(K, H)    A' = sign ? F : A    K' = sign ? m : i
```

Of the 17 instructions, one is a copy. The loop $B, T, G, U, X, B'$ needs five cycles.

## Steps that compare sizes

The iteration begins at $(-f,g)$ to give the two numbers opposite signs. The labels are $P$ for the nonnegative number and $N$ for the negative one, and also $F$ for the odd one and $G$ for the other. A step computes $G/2$ or $(G+F)/2$ in place of $G$. This value overwrites $P$ or $N$, whichever shares its sign, and the number of opposite sign becomes the new $F$. The product $|FG|$ at least halves at each step, and so there are at most as many steps as $f$ and $g$ have bits between them, 2.0 per bit. Up to signs, the procedure is the binary GCD in [Vartime.lean](../../../proofs/NistP/Inversion/Vartime.lean) (`Bin.run_spec`). With $H$ a second word for $G$, and under a scaling of $F,P,N,H$ by 64 and of $G$ by 128, it is seven instructions long, a copy among them, and its loop lasts three cycles:

```
T = bzhi(F, G)    G = H + T    H = G >> 1                                        sign: G < 0
F = N    F = sign ? P : F    P = sign ? P : H    N = sign ? H : N
```

Each packed word holds two parts of its number, the low $k$ bits and, at position $3k+3$, the bits it has in the top $h$ positions of the longer number; in addition, the word for $g$ contains the marker $2^{2k+1}$, a power of two which the steps multiply by a column of their matrix. The comparisons are then approximate. [sizes.cpp](sizes.cpp) goes through all pairs below $2^{13}$ for $2\le k\le8$. For $k\le h\le k+2$, an inner batch of $k$ steps always removes $k$ bits from the two lengths together or ends at $g=0$, and the words suffice to read off the column of the matrix. With $h=k-1$ this fails for $k\ge3$. For any size, Pornin ([2020/972](https://eprint.iacr.org/2020/972), appendix A) proves the same decrease for the step on the magnitudes $|f|$ and $|g|$ with $h=k+2$; for the form above the evidence comes from this computation.

A word needs 7 bits for the scale, $3k+3$ below the top part, $h$ for the top part and one for the sign. That leaves room for $k\le13$ with $h=k$ and $k\le12$ with $h=k+2$, half the length of an inner batch of divsteps. Starting from $(p,x)$, where $p$ is the field prime and $x$ the element being inverted, [sizes.py](../divstep-rules/sizes.py) runs the steps until $g=0$, deciding each of them on 64-bit words with $h=k=13$ and the marker $2^{2k+1}$ ([output](../divstep-rules/out/sizes.txt)).

In addition, the hand-over (the brief computation that prepares the next inner batch) has to recover the first column of the matrix, apply the matrix to the top bits, normalise those bits and bring back opposite signs. In a count by dependency loops, taking six cycles for a divstep hand-over, the rule breaks even with half-delta when its own hand-over lasts 9.3 cycles; even with a hand-over of zero cycles it is slower than the [period-three rule](../../07-inversion.md#divsteps-with-public-signs), in which signs and increments depend on the step number modulo three. The hand-over is neither listed nor timed.

## The rule without a counter

Swapping at every odd $g$ sends $(2^n-1,\,1)$ to $(1,\,1-2^{n-1})$, then to $(1-2^{n-1},\,-2^{n-2})$, and after $n-2$ halvings to $-(2^{n-1}-1,\,1)$. That path is $n$ steps long, and the rule commutes with negation. Together these put the input 1 modulo $2^n-1$ at $n(n+1)/2$ steps, 135,981 for $n=521$.

## A rule with fewer steps than half-delta

The sign $s$ of a step is here a state, set by the step before on the basis of the state it holds, the parity of $g$ and the class of $c$. An even $g$ is halved and an odd $g$ becomes $(g+sf)/2$, while the swap and the counter are as in half-delta. Of the automata of this kind that the [search](../divstep-rules/out/auto.txt) finds, the best is the one numbered 2021998 in that output. It begins with $s=-$, and its next signs, for an even and for an odd $g$, are as follows:

| | $c\le-2$ | $c=-1$ | $c=0$ | $c=1$ | $c\ge2$ |
|---|---|---|---|---|---|
| $s=-$ | $-,-$ | $-,+$ | $-,-$ | $+,-$ | $-,-$ |
| $s=+$ | does not occur | $-,-$ | $+,-$ | $-,+$ | $+,-$ |

Hulls in integers, a separate one per counter and state, show $g=0$ after 879 steps at 384 bits and after 1,192 at 521 ([output](../divstep-rules/out/exact.txt)), that is, 2.29 steps per bit. On the same inputs, odd $f\le2^b$ with $0\le g\le f$, the exact half-delta counts are 884 ([Lean°](../../../proofs/NistP/Inversion/CountExact384.lean), a theorem that also trusts compiled evaluation) and 1,200 ([Lean](../../../proofs/NistP/Inversion/CountExact.lean)). The hull counts for half-delta, computed in floating point, are 885 and 1,201 ([output](../divstep-rules/out/named.txt)). Relative to the exact counts the gain is 0.6 to 0.7%, less than what one extra instruction would add to the [ten-instruction step](../../07-inversion.md#a-ten-instruction-divstep).

## Other lines of the output

[words.py](words.py) runs the divstep in vector lanes, the short 2-adic inverse ($-1/f$ to 30 bits) and the exact split of a product by two fused multiply-adds in double precision. For each curve it produces an input on which the period-three rule does not finish within the 1,020 or 1,377 steps that an inversion in batches of 51 runs on P-384 or P-521, if the counter is capped at 63 once per batch and the excess discarded. It also counts how many batches an exit at $g=0$ saves on random inputs, and evaluates the $2^{-64}$ point of a normal distribution having the observed mean and deviation.
