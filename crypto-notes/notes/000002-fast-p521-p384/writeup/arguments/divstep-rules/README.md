# Divstep rules

This directory contains the programs underlying the comparison of divstep rules in [chapter 7](../../07-inversion.md), the chapter on inversion in [this note](../../../README.md) on P-384 and P-521. It also holds a proof of how the Legendre symbol changes under the [period-three rule](../../07-inversion.md#divsteps-with-public-signs), whose signs and increments depend on the step number modulo three. Instruction counts are upper bounds read off [listings](#listings) that were tested on words, and the searches over rules compare floating-point bounds. The [statements on the symbol](#the-symbol-under-the-period-three-rule) apply to a class of rules with public signs, which are fixed by the step number. That class is given there, and Lean proves each of the statements except the last.

Running `sh run.sh` generates [out/](out/) in roughly half an hour on a single core. Eight of the files there come from the hull-based searches in [divstep_rules.cpp](../../programs/divstep_rules.cpp), described on the [page of arguments and searches](../README.md#divstep-rules).

| file | content |
|---|---|
| [exact.cpp](exact.cpp), [tail.cpp](tail.cpp) | step counts in integers for rules with public signs and for a [sign automaton](../divstep-words/README.md#a-rule-with-fewer-steps-than-half-delta), whose state is the sign of the step; the tail of the step count on random inputs |
| [facts.py](facts.py) | the rule without a counter (a swap at every odd $g$), step counts of random inputs, tests of the symbol under the period-three rule |
| [listings.py](listings.py) | nine x86-64 listings, run on words against their rules, with instruction counts and dependency loops |
| [sizes.py](sizes.py) | [steps that compare sizes](../divstep-words/README.md#steps-that-compare-sizes): whole runs on 64-bit words, and the cycles that the hand-over, the short computation that sets up the next run of steps, may take |

## Listings

Of the rules in the table, period three and size comparison need fewer instructions per bit than [half-delta](../../07-inversion.md#divsteps), Bernstein and Yang's divstep with its counter started at $c=0$. Inner batches are runs of divsteps on two [packed words](../../07-inversion.md#packing-the-matrix), which hold the low bits of $f$ and $g$ and, in higher bits, one column of the matrix of the steps. With size comparison they [are half as long](../divstep-words/README.md#steps-that-compare-sizes). At 2.0 steps per bit, a rule outperforms half-delta only if each step needs at most 11 instructions. The second halving is the rule that halves an even $g$ an extra time before a half-delta step whenever $c\ge0$. Since it can shift twice within one step, its inner batch on 26 bits contains 13 steps.

| rule | steps per bit | instructions | cycles | instructions per bit |
|---|--:|--:|--:|--:|
| half-delta | 2.30 | 10 | 3 | 23 |
| period three | 2.65 | 22/3 | 2 | 19.4 |
| two half-delta steps merged | 1.15 | 20 | 6 | 23 |
| [radix 4](../divstep-words/README.md#radix-4-in-17-instructions), two halvings a step | 1.56 | 17 | 5 | 26.5 |
| second halving | 2.0 | 15 | 7 | 30 |
| size comparison | 2.0 | 7 | 3 | 14 |

Each listing follows the actual semantics of the instructions. Two-operand instructions overwrite an operand, and flags keep their value until the next instruction that writes them. A listing bounds a rule's instruction count from above and says nothing about whether fewer instructions would do. The reported cycles are the length of the longest dependency loop, assuming a latency of one cycle for every instruction. For two merged steps, the listing is two half-delta steps one after the other. Steps per bit are worst-case bounds at 521 bits; for radix 4 and the second halving, the bounds are derived from [hulls in floating point](out/named.txt).

## The symbol under the period-three rule

A swap sets $f'=g$ and $2g'=g+sf$ with a sign $s=\pm1$. When $s={+1}$, the determinant of the swap is negative. A swap of this kind changes both the exponent of a step (the power of $-1$ that the step contributes to the symbol) and the correction at the ends of an inner batch, which appears below as the term $F$. The statements below give both changes, and they hold for every rule that halves once per step and swaps according to its counter $c$, setting $f'=g$, with signs and counter increments (0 or 1) fixed by the step number. All except the last are proved in [Lean](../../../proofs/NistP/Inversion/SymbolPublic.lean), down to batches of divsteps made of two inner batches on packed values. The last one, on reading swaps from the words saved during an inner batch, is proved here and tested in [facts.py](facts.py). Notation is as in [chapter 7](../../07-inversion.md#legendre-symbol): bit $j$ of $f$ in two's complement is written $(f)_j$, $\sigma(f)$ equals 1 when $f$ is negative and 0 otherwise, and $\varphi(f)=(f)_1+(f)_2$. Sums are reduced modulo 2.

*One step.* For odd $f,g$, positive or negative, reciprocity takes the form $(g/{|f|})=({-1})^{(f)_1(g)_1+\sigma(f)\sigma(g)}(f/{|g|})$. A swap has $f'=g$ and $sf\equiv2g'\pmod g$, and these give $(f/{|g|})=(s/{|g|})(2/{|g|})(g'/{|g|})$. Flipping $s$ brings in the factor $({-1}/{|g|})=({-1})^{(g)_1+\sigma(g)}$. For a step, write $(g/{|f|})=({-1})^t(g'/{|f'|})$. A swap with $s={-1}$, as in half-delta, has $t=\varphi(f')+(f')_1(1+(f)_1)+\sigma(f')(1+\sigma(f))$, and a swap with $s={+1}$ has this exponent with $(f')_1+\sigma(f')$ added. Steps other than swaps have $f'=f$ and $t=\varphi(f)$ for both signs. A swap contributes the sign term $\sigma(f')(1+\sigma(f))$ if $s={-1}$ and $\sigma(f')\sigma(f)$ if $s={+1}$. $N(w)$ will denote the sum of these terms for the first component of a vector $w$ under the linear maps that the steps apply to $(f,g)$.

*Two vectors.* Consider $(x,y)$ and $(x',y')$ whose first components never vanish, and set $D=x'y-xy'\ne0$, $A=1$ if $D>0$ and 0 otherwise, and $F=(\sigma(x)+\sigma(x'))(\sigma(x)+A)$. A step without a swap leaves the signs of $x$, $x'$ and $D$ unchanged. As a swap replaces $D$ by $-sD/2$, $A$ flips when $s={+1}$ and only then. Abbreviate the signs of $x,y,x',y'$ as $a,b,c,d$. When $s={-1}$, the sum of the two sign terms, $F$ before and $F$ after is $(a+d)(1+b+c)+A(a+b+c+d)$. That sum is 0. If $a+b+c+d=0$, the first product vanishes. Otherwise $x'y$ and $xy'$ have opposite signs and $A=1+b+c=a+d$. When $s={+1}$, the sign terms and the new $F$ each increase by $b+d$. Adding up over the steps shows that the two values of $N$ differ by $F$ at the start plus $F$ at the end.

*Inner batches.* Consider the case where the second vector is $(\eta,1)$, with $\eta>0$ small. The values of $\sigma(f)$ before and after the inner batch are $\alpha$ and $\beta$, and $\kappa$ is the sign bit of the packed word (see below) after the last step. Initially $A=\alpha$ and $F=0$, and with $m$ swaps of sign $+1$,

```math
N(f,g)=N(\text{word})+(\beta+\kappa)(\beta+\alpha+m).
```

The packed word of $f$, the first of the two words on which an inner batch runs, holds the signs of this vector, because after $i\le26$ steps its first component is $2^{-i}(uf_0+vg_0+2^{55}v)$, where ${|uf_0+vg_0|}<2^{52}$ and $f_0>0$. Applied in the second inner batch to the image of $(\eta,1)$ under the first, the statement on two vectors joins the two by adding $(\kappa+\kappa_B)(\kappa+\kappa_A+m_B)$. Here $\kappa_A,\kappa_B$ are the signs of the last words, $m_B$ counts the swaps of sign $+1$ in the second inner batch, and $\kappa$ is the sign of the entry $v$ of the batch.

After a swap, $f=s(2g'-f')$ recovers the word before the last from the values $f'$, $g'$ at the start of the next inner batch. Working on words under the period-three rule, computing the symbol also needs the swap condition at every third step, where $s={+1}$, that is, 17 in a batch of 51 steps.

No further words need saving, since a step swaps precisely when it changes the first packed word. If the two components were equal, $(u-q)f_0+(v-r)(g_0+2^{55})=0$ with ${|u-q|}f_0<2^{52}$ would force $v=r$ and $u=q$, and the matrix is invertible.
