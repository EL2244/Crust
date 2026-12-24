# Pingo: what a signer computes

The steps, letters and rows below are borrowed from sections 1 to 4 of [Pingo's proof](pingo.md), and a lemma labelled "Glaze's" is one from [Glaze's proof](glaze.md).

Pingo adds a check on shares to Glaze. In its proof, a signer draws exact real samples and finds sums of squares on demand. An implementation works with integers, and no secret may influence its running time. This file contains the integer programs behind steps 3, 5, 7 and 8 of a Pingo signer. It also gives a method that computes the squares of the relation in fixed time. The chain of games in [the proof](pingo.md) cites four lemmas, and this file proves them:

- **Lemma A (soundness).** The 37 equations of the relation, if they hold modulo the prime $`P`$ on entries of their lengths, also hold over the integers. The sent score then lies within a fixed tolerance of the score that $`\kappa`$ and the direction give at some radius up to the outer end of the named shell.
- **Lemma I (the key check in integers).** Run in exact integers, the check Shape establishes the bounds on $`\kappa`$ that Glaze's key check demands.
- **Lemma B (completeness).** Every equation holds on an honest signer's entries, except with chance $`2^{-159}`$. No step refuses because of a secret, apart from tests that the games charge for.
- **Lemma F (exact draws).** Exact draws can replace the programs of steps 3, 5 and 7, with a total Rényi divergence of order $`2^{14}`$ of at most $`Q_aT'2^{-81.6}`$.

Keys are output by key generation, which involves no dealer, and the coordinator keeps no secret.

Two ideas underlie the programs. The first has to do with ranges. To prove a range, one writes $`4x + 1`$ as a sum of three squares. The fast methods known for finding such squares search for primes, which makes their running time variable. Our programs search for no prime. Integer square roots, taken from the top, halve the length of the number each time. What remains below $`2^{34}`$ goes to a short scan that an exhaustive run confirms to be correct. The widest range, the gap between the sent score and the proved one, finishes with a rest bounded by the length of its mask. Scores are where the second idea comes in. A rounding error in the computed score does no harm if the score is first shifted by a dither of about a thousandth of a grid step, whose density vanishes at its ends. The rounded score is then within a small Rényi divergence of the exact one.

## 1. Squares in fixed time

For an integer $`x`$, the number $`4x + 1`$ is a sum of three squares if and only if $`x \ge 0`$. The fast methods that we know look for a prime among values depending on $`x`$. Their expected running time has been proved polynomial under the extended Riemann hypothesis, or given the factors of $`4x + 1`$ [[Pollack, Schorn 2019](https://doi.org/10.1090/mcom/3349), Theorems 3 and 4]. As far as we know, no bound on the number of tries that suffices has been proved. Sums of four squares can be found by randomized algorithms with a proved expected running time [[Rabin, Shallit](../references.md#lipmaa03); [Pollack, Treviño 2018](https://campus.lakeforest.edu/trevino/finding4squares.pdf)]. These retry until a trial succeeds, and such a loop has no fixed running time. Instead, three small programs do the work. Within them, isqrt denotes the integer root $`\lfloor\sqrt{\cdot}\rfloor`$, and all choices are made by masking and never by branching.

```text
Scan(n, b, J):                                        n = 1 mod 4,  n < 2^b,  b even
 1  s = isqrt(n);   found = 0;   out = (0, 0, 0)
 2  for j = 0 .. J-1:   y = max(s - j, 0);   m = n - y^2;   u = 0;   v = isqrt(m)
 3      repeat isqrt(2 (j + 1) 2^(b/2)) + 1 times:
 4          e = u^2 + v^2 - m;   if e = 0 and found = 0:  out = (y, u, v),  found = 1
 5          if e <= 0:  u = u + 1   else:  v = v - 1
 6  return out
Four(n):   y = isqrt(n) with its low bit cleared;   return y and Scan(n - y^2, 34, 98)          n = 1 mod 4,  n < 2^64
Rest(x):   y1 = isqrt(x);   y2 = isqrt(x - y1^2);   return y1, y2 and z = x - y1^2 - y2^2       x >= 0
```

**Lemma S (squares).** (a) For $`(b, J) = (20, 32)`$, $`(24, 43)`$ and $`(34, 98)`$, Scan returns three integers whose squares sum to $`n`$, for every $`n \equiv 1 \pmod 4`$ below $`2^b`$. For the 65,640 pairs of shell and radius that (R4) meets at an honest signer, $`(34, 34)`$ serves. (b) Four returns four such integers, and the last three have squares that sum to under $`4\sqrt{n} + 4`$. (c) Rest has $`x = y_1^2 + y_2^2 + z`$ with $`y_2^2 \le 2y_1`$ and $`0 \le z \le 2y_2`$. (d) The steps of all three depend on $`b`$ and $`J`$ only.<sup>proof; the counts $`J`$ [computed](../code/calc/variants/shared_fixed_squares.py) by exhaustion; all parts in [Lean](../lean/Pingo/Squares/Statement/Scan.lean "short, long, radii, fourSquares, restSmall, fixedSteps")</sup>

*Proof.* (a) A run over all $`2^{32}`$ values of $`n`$ finds for each one a $`j \lt J`$ with $`j \le s`$ at which $`m = n - (s - j)^2`$ is a sum of two squares. Take any $`j`$ with $`m = u_\ast^2 + v_\ast^2`$ and $`0 \le u_\ast \le v_\ast`$. The walk keeps $`u \le u_\ast`$ and $`v \ge v_\ast`$ until $`e = 0`$: if $`e \lt 0`$ then $`u \lt u_\ast`$, and if $`e \gt 0`$ then $`v \gt v_\ast`$. It can make at most $`u_\ast + \mathrm{isqrt}(m) - v_\ast \le \mathrm{isqrt}(m)`$ moves under these bounds, and $`m \le 2s(j + 1) \lt 2(j + 1)2^{b/2}`$. (b) The root $`y`$ is even and at most $`2^{32} - 2`$, so $`n - y^2 \equiv 1 \pmod 4`$ and $`n - y^2 \lt (y + 2)^2 - y^2 \le 2^{34} - 4`$. (c) A number exceeds the square of its integer root by at most twice that root. $`\square`$

Rest is an adaptation of the interval proof of [Boudot, 2000](https://doi.org/10.1007/3-540-45539-6_31) (sections 3.1.1 and 3.1.2). That proof scales a number up until the bound on the rest is harmless, and then writes it as a square plus a small rest. In our setting the bound on the rest is the length of a masked entry. The rest can then be as large as $`2^{61}`$ times its honest size, and a second root absorbs this slack. The method is appropriate for the one range that is long and has no need of an exact end, the gap between the sent score and the proved one. Applied to the rank, the same scaling would push its values beyond the prime $`P`$.

**Table 1.** Ways to show the ranges of one proof. The bytes count the masked squares, $`u`$ and, in rows that use Rest, the gap $`\eta`$. Later rows give the change.<sup>[computed](../code/calc/variants/shared_fixed_squares.py); failure of the search [estimated](../code/calc/variants/shared_fixed_primes.py)</sup>

| Way | entries | bytes at $`T = 5`$; 17 | work on secrets | failure |
|-|-|-|-|-|
| three squares by a search for primes, loose sizes and a rank of 36 bits | 21 | 200; 217 | 50,041 primality tests | estimated, $`2^{-220}`$, with squares and the value 85 taken apart |
| row 1 at the sizes of Table 2 | 21 | −5; −5 | unchanged | estimated, $`2^{-227}`$, on the same terms |
| four squares in each range | 28 | +53; +58 | randomized, mean time proved | no bound in fixed time |
| bits | 175 | +904; +1,019, and ten levels of folding, where the mix has nine | none | 0 |
| roots from the top, then Scan below $`2^{24}`$ | 28 | +31; +36 | 63,000 steps | 0 |
| row 5, with Rest for the gap | 22 | −2; −2 | 51,000 steps | 0 |
| two roots and a rest in each range | 19 | +28; +26 | roots only | unsound: terms of $`2^{289}`$ at $`T = 17`$ |
| **the mix that we take** | 20 | −14; −15 | 443,000 steps | 0 |

Row 1 is a variant of this relation with ten levels of folding. To keep its running time fixed, its search tries a fixed number of even $`y`$ closest to the root for a prime $`n - y^2`$: 16,384 for (R3) and for each end of the gap, and 165, 256, 234 and 234 for (R1), (R4), (R5) and (R6), which suffice by exhaustion. That is 50,041 primality tests. Fewer tries would not do: with 4,096 per range the search would fail with probability about $`2^{-74}`$.<sup>[estimated](../code/calc/variants/shared_fixed_primes.py)</sup> Squares and $`n = 85`$ are taken apart: 85 = 81 + 4 is the one value below $`2^{30}`$ that the search misses, and (R5) and (R6) each meet it with probability about $`2^{-20}`$. The failure in the long ranges rests on Hardy and Littlewood's conjecture F.<sup>[computed](../code/calc/variants/shared_fixed_primes.py)</sup> The mix handles the four short ranges with Scan, a rank of 32 bits with Four and the gap with Rest. One step is about a dozen operations on 64-bit words, and all 442,947 steps of [the mix](../code/glaze/shared/examples/squares.rs) take 1.4 ms, run sequentially on one core of the processor that [its run](../code/glaze/shared/runs/squares.txt) records. The crate runs 16 tries in parallel on 32-bit words and takes 0.11 ms with Four and Rest, or 0.18 ms in Pingo's [default form](../specs/pingo.md#late-binding-form-3).<sup>[measured](../code/glaze/shared/runs/squares.txt)</sup> With at most nine signers, one root and a rest would suffice for the gap and save 6 more bytes; we keep a single relation for all rows.

## 2. The relation

Let $`M = 2^{32}`$ and $`H_l = \lceil 2^{12}q_l\rceil`$, so that $`H_l`$ is 63,636, 65,579, 66,504, 67,542, 68,525, 69,432, 70,491, 71,416, 72,454, 73,427, 74,743, 76,474, 78,477, 81,068, 84,377 and 98,377 for $`l = 0, \dots, 15`$. The letters $`e_0`$, $`r`$, $`\mathbf{k}`$, $`\beta_l`$, $`n`$, $`\tilde{\mathbf{O}}`$ and $`\Theta`$ are used as in [the proof's section 4](pingo.md#4-the-relation-and-its-check). The *gap* $`\eta`$ is an entry, and $`\kappa`$ has size $`m = 14`$ and centre 0.

**Table 2.** The 311 entries of a proof, in their order. The last column bounds the sum of $`D^2/4^m`$ over a class, where $`D`$ is the distance of an honest entry from its centre, for $`B \le 0.17`$. For the halves, $`D`$ is taken from the centre of Game 5. The bounds add up to less than 305. Each $`\lvert D\rvert`$ is at most $`2^{m+4}`$ for $`\mathbf{a}`$ and below $`2^{m+2}`$ elsewhere.<sup>[computed](../code/calc/variants/shared_fixed_bounds.py)</sup>

| Entry | Count | $`m`$ | Centre | Sum |
|-|-|-|-|-|
| direction $`\mathbf{a}`$; $`u`$ (both in the leaf) | 257; 1 | 9; 31 | 0; $`2^{31}`$ | 256.51; 1 |
| wrap $`w`$; shell bits $`e_1, \dots, e_{15}`$ | 1; 15 | 0 | 0 | 1; 1 |
| radius $`\tilde\varrho`$; pad $`\tilde\varsigma`$; product $`\psi`$ | 1 each | 15; 19; 57 | $`2^{16}`$; $`2^{19}`$; 0 | 1.01; 1; 0.97 |
| gap $`\eta`$ | 1 | 63 | 0 | 5.88 with $`y_1`$ |
| halves $`t_l`$; carry $`w'`$ | 13; 1 | 0 | 0; 1 | 13; 1 |
| three squares for (R1) | 3 | 9 | 0 | 4 |
| four squares for (R3) | 1; 3 | 31; 16 | 0 | 3; 3.47 |
| three squares for each of (R4), (R5), (R6) | 9 | 15, 11, 11 | 0 | 4.41; 1.97 for the last two |
| $`y_1`$; $`y_2`$; $`z`$ for (R9) | 1 each | 63; 32; 33 | 0 | above; 2.43; 2.43 |

Denote by $`x \ge_3 0`$ the equation that $`4x + 1`$ is the sum of the squares of three entries, and by $`x \ge_4 0`$ the corresponding equation with four. There are 37 equations.

- (R1) $`(2^{13} + 8)^2 - \lVert\mathbf{a}\rVert^2 \ge_3 0`$. (R2) $`e_l^2 = e_l`$ for $`0 \le l \le 15`$.
- (R3) $`r(\sum_l e_l(Mp_l - 1) - r) \ge_4 0`$. (R4) $`\tilde\varrho(\sum_l e_lH_l - \tilde\varrho) \ge_3 0`$.
- (R5) $`\tilde{B}^2 - \lVert\mathbf{k}\rVert^2 \ge_3 0`$. (R6) $`2\tilde\varsigma - \tilde{B}^2 + \lVert\mathbf{k}\rVert^2 \ge_3 0`$.
- (R7) $`\psi = \langle\mathbf{k}, \tilde{\mathbf{O}}\mathbf{a}\rangle`$. (R8) $`\eta = 2^{63}n + \lfloor 2^{62}\tilde{B}^2/\varpi^2\delta\rceil + \tilde\varrho\psi`$.
- (R9) $`\Theta^2 - \eta^2 = y_1^2 + y_2^2 + z`$. (R10) $`\beta_l^2 = \beta_l`$ for $`l \lt 13`$.

**Nine levels of folding.** The vector $`\mathbf{k}`$ does not need places of its own. Write the inner product in (R7) as $`\langle\mathbf{a}, \tilde{\mathbf{O}}^\top\mathbf{k}\rangle`$. Let $`\mathbf{f} = c^\ast c\,\kappa`$, which is self-adjoint, as $`\kappa`$ is; then $`\lVert\kappa c\rVert^2 = \kappa_0f_0 + 2\sum_{t=1}^{127}\kappa_tf_t`$. Let $`\gamma_1, \gamma_3, \gamma_4, \dots, \gamma_9`$ be the weights of (R1) and (R3) to (R9), and $`\gamma'_l`$, $`\gamma''_l`$ those of (R2) and (R10). The first call returns them in this order. Each weight, including those of step 9, and each coin of the folding is a separate string of 255 bits, reduced modulo $`P`$. The weighted sum of all equations is $`\langle X, Y\rangle = Z`$, with $`X`$ and $`Y`$ given by the 437 places of Table 3, padded with zeros to 512, and

```math
\begin{aligned}
Z = {} & \gamma_1(4 \cdot 8200^2 + 1) - \gamma_3 - \gamma_4 + \gamma_5(4\tilde{B}^2 + 1) + \gamma_6(4\tilde{B}^2 - 8\tilde\varsigma - 1) + \gamma_7\psi \\
& + \gamma_8(\eta - 2^{63}n - \lfloor 2^{62}\tilde{B}^2/\varpi^2\delta\rceil) + \gamma_9(\Theta^2 - z) + \textstyle\sum_l\gamma'_le_l + \sum_l\gamma''_l\beta_l .
\end{aligned}
```

**Table 3.** The places of $`X`$ and $`Y`$. Each is affine in shared values.

| Places | $`X`$ | $`Y`$ |
|-|-|-|
| 257 | $`\mathbf{a}`$ | $`4\gamma_1\mathbf{a} + \gamma_7\tilde{\mathbf{O}}^\top\mathbf{k}`$ |
| 128; 1 | $`\kappa_0, \dots, \kappa_{127}`$; $`\tilde\varsigma`$ | $`4(\gamma_5 + \gamma_6)`$ times each of $`f_0, 2f_1, \dots, 2f_{127}, \tilde\varsigma`$ |
| 3; 4; 3; 3; 3 | the roots of (R1), (R3), (R4), (R5), (R6) | the same, times $`\gamma_1`$; $`-\gamma_3`$; $`-\gamma_4`$; $`\gamma_5`$; $`-\gamma_6`$ |
| 3 | $`\eta`$, $`y_1`$, $`y_2`$ | the same, times $`\gamma_9`$ |
| 16; 13 | $`e_l`$; $`\beta_l`$ | $`\gamma'_le_l`$; $`\gamma''_l\beta_l`$ |
| 1; 1; 1 | $`r`$; $`\tilde\varrho`$; the field value $`x_\ast`$ | $`4\gamma_3(\sum_le_l(Mp_l - 1) - r)`$; $`4\gamma_4(\sum_le_lH_l - \tilde\varrho) + \gamma_8\psi`$; 0 |

The folding thus has nine levels, 18 masked values and $`x`$, in 608 bytes, and a prover has 19 field masks. Its messages and calls are those of the proof's section 4, and its lemma is the proof's Lemma 4.

**Lemma A (soundness).** Let $`B \le 0.17`$, $`T \le 17`$ and $`\mu_0 = \delta + 0.0236B + 10^{-5}`$. Take a rotation that is not void, a shift in $`[0, M)`$, a score $`o_i`$ in $`[0, 2^{13})`$, any seeds and streams, and masked entries, $`\kappa`$ among them, that have their lengths, each the least $`b`$ of [the proof's section 1](pingo.md#1-setting-key-and-seeds). If the 37 equations hold modulo $`P`$ for the integers that the masked entries stand for, they hold over the integers. Then $`\lVert\mathbf{a}\rVert \le 2^{13} + 8`$; $`\mathbf{e}`$ names one shell $`l`$, with $`(u + \sigma) \bmod M \lt Mp_l`$; $`\mathbf{k}`$ is a function of $`(\kappa, c)`$ of norm at most $`\tilde{B}`$; $`n \equiv o_i + \rho_i \pmod{2^{13}}`$; and $`n\delta`$ lies within $`\mu_0`$ of $`-B^2/2 - \varrho'\langle\mathbf{k}/\varpi, \mathbf{O}^\ast\mathbf{a}/2^{13}\rangle`$, for some $`\varrho' \in [0, q_l]`$ and the matrix $`\mathbf{O}^\ast`$ of Glaze's Lemma R, off the exception of that lemma.<sup>proof; sizes [computed](../code/calc/variants/shared_fixed_bounds.py); [Lean](../lean/Pingo/Relation/Statement/Sound.lean "noWrap, integers, reals, sound"), with the distance of the matrix as a premise</sup>

*Proof.* An entry of size $`m`$ is at most $`2^{b-1} + 17n_0W + 2^{32} \lt 2^{m + 60.8}`$ in size. So both sides of (R2) are small, the $`e_l`$ are bits with sum 1, and the two sums over $`l`$ are one value of each list. With this, the terms of each equation sum in size to under $`2^{249} \lt P`$. The largest case is (R9), where two squares of $`2^{123.8}`$ lead. A sum of squares is not negative, and $`4x + 1 \ge 0`$ gives $`x \ge 0`$ for an integer $`x`$. A product $`x(y - x) \ge 0`$ with $`y \ge 0`$ puts $`x`$ in $`[0, y]`$, and $`r \equiv u + \sigma`$ for every integer $`w`$. With $`N_c = \tilde{B}^2 - \lVert\kappa c\rVert^2`$, (R5) and (R6) read $`0 \le N_c - \tilde\varsigma^2 \le 2\tilde\varsigma`$, so $`\tilde\varsigma = \lfloor\sqrt{N_c}\rfloor`$. By (R10) $`\beta_l`$ is the bit with the parity of $`s_{i,l}`$.

The length of $`z`$ gives $`\lvert z\rvert \lt 2^{93.8}`$, so (R9) yields $`\eta^2 \le \Theta^2 + 2^{93.8}`$, and since $`\Theta \ge 2^{63}`$, we get $`\lvert\eta\rvert \le \Theta + 2^{30}`$. Because $`2^{12 + 24 + 13}\varpi = 2^{63}/\delta`$, (R7) and (R8) place $`n\delta`$ within the tolerance and $`2^{-32}\delta`$ of $`-B^2/2 - 2^{-12}\tilde\varrho\,\langle\mathbf{k}/\varpi, 2^{-24}\tilde{\mathbf{O}}\mathbf{a}/2^{13}\rangle`$. Set $`\varrho' = \min(2^{-12}\tilde\varrho, q_l)`$; this changes the radius by less than $`2^{-12}`$. In operator norm, the matrix $`2^{-24}\tilde{\mathbf{O}}`$ is within $`257 \cdot 2^{-25} + 2^{-16.2} + 2^{-17.1}`$ of $`\mathbf{O}^\ast`$. As $`\lVert\mathbf{k}\rVert\lVert\mathbf{a}\rVert \le (1 + 2^{-10})2^{13}\tilde{B}`$ and the radius is below 24.02, the two steps add $`0.00092B`$, which fits in the $`0.001B`$ by which $`\mu_0`$ exceeds the tolerance. $`\square`$

Its length is the only check on the rest $`z`$, and a verifier that leaves out that test accepts any score. An exact check of lengths is needed as well. With words of 128 bits, the squares of (R9) wrap modulo $`P`$ and false scores get through here too. Under either fault, scores of 3, 6 and −1 nats passed.<sup>[measured](../code/calc/variants/shared_fixed_inputs.py)</sup> The relation also caps the number of signers at about 19. The terms of (R9) stay under $`2^{248.6}`$ at 17 signers and under $`2^{252.4}`$ at 19, but at 21 they can exceed $`P`$.<sup>[computed](../code/calc/variants/shared_fixed_bounds.py)</sup>

## 3. The programs

[Sections 7 and 8 of the specification](../specs/pingo.md#7-an-attempt-at-one-signer) hold the form that the code runs. Tables A and B below tabulate what each program and each checker takes as input.

All values are integers, and `>>` and `//` round down. A value *at $`F`$ bits* represents that value divided by $`2^F`$. The call bits($`n`$) returns $`n`$ fresh bits from the stream of the step. Lines 1 and 4 of Nonce read the streams labelled sample and round, on 64 new bytes for each call of Sample and for each rounding of a whole nonce. Horner($`c`$, $`x`$, $`F`$) starts from $`e = 0`$ and sets $`e = c_k + (ex \gg F)`$ for $`k`$ running from the last index down to 0. Ring products are computed exactly, by any method. [A module](../code/calc/variants/_shared_fixed.py) contains the programs and computes their constants.

**Public values.** The four streams labelled twist output their eight-byte words in turn, forming one string. The low 32 bits of the first word are $`\sigma`$, and the second word is not read. The remainder yields the vectors $`\mathbf{x}_t`$, $`\mathbf{v}_t`$ and signs $`s_t`$ of [Glaze's rotation](glaze.md#fixed-point), which we keep bit for bit; the functions pair, expand and matrix of the module fix its bits. The rotation is void if $`\sum_t\lVert\mathbf{x}_t\rVert^2 \ge 37{,}600 \cdot 2^{56}`$ for the kept vectors at 28 bits. This is the test that step 4 of the proof defines. No signer refuses on it there: for an attempt with its own void rotation an active signer sends 0 in place of a score in step 7 and no proof in step 8, and in step 9 each signer refuses an attempt with a void rotation. Glaze's second program outputs $`\mathbf{O}^\circ`$ at 40 bits, and $`\tilde{\mathbf{O}}`$ is obtained by adding $`2^{15}`$ to each entry and shifting by 16. The integers $`\tilde{B}`$, $`\Theta`$ and the constant of (R8) are fixed once per row as the exact values of their formulas, and all constants except $`\tilde{B}`$ read $`B`$ as $`\tilde{B}/\varpi`$. A challenge is admissible if the sum of the squares of coefficients 1 to 127 of $`cc^\ast`$ is at most 1,001. For every string, $`\mathbf{O}`$ is exactly orthogonal, each pair of normal values has radius below 7.07, and a rotation that is not void has $`\lVert\mathbf{O}^\circ - \mathbf{O}\rVert \le 2^{-16.2}`$, by the last paragraph of the proof of Lemma R.

**The key.** The covariance $`\Sigma_0`$ that the key check reads has integer variances $`V_1 = \lfloor\mathrm{dev}_1^2/T'\rfloor`$ and $`V_2 = \lfloor\mathrm{dev}_2^2/T'\rfloor - 5{,}592{,}406`$ for the two deviations of the row, and $`\Sigma = \Sigma_0 + 16^2I`$. The number $`5{,}592{,}406 = \lceil 2^{26}/12\rceil`$ is Rime's allowance for the cells, and $`\omega^2 = \max(1200^2/V_2, 32 \cdot 1183^2/V_1)`$. A rest has the form $`\hat{\mathbf{x}}/D`$, with $`\hat{\mathbf{x}}`$ integral and $`D`$ any scale. The elements $`\Gamma`$ and $`\phi`$ are Glaze's, from [its key check](glaze.md#key) and [its samplers](glaze.md#fixed-point), and $`\mathsf{X}`$ is the matrix of the map $`c \mapsto c\hat{\mathbf{x}}/D`$. For a self-adjoint element $`a`$, Roots($`a`$) is the list of $`2\sum_{t \lt 128}a_tC_{(2k+1)t} - 2^{120}a_0`$ for $`k \lt 128`$, and Back($`a`$) is the list of $`\sum_{k \lt 128}a_kC_{(2k+1)t}`$ for $`t \lt 128`$, where $`C_j = \lfloor 2^{120}\cos(\pi j/256)\rceil`$. Roots gives the values at the roots of $`X^{256} + 1`$ with 120 extra bits, and Back gives the coefficients with 127 extra bits.

```text
Shape(xhat, D):                                       once for each active set; S_p = the sum of xhat_j xhat_j* over part p
 1  fail if a coefficient of xhat passes 2^62;   F = sum over p of (S_p << 120) // (D^2 V_p);   fail if F_0 > 2^110
    G = Roots(F) >> 120                                                                               Gamma at 120 bits
 2  goal_k = max(isqrt(max(G_k + 512, 0) ceil(varpi^2 / (1 - omega^2)) >> 56) + 1, ceil(2^22 varpi))   32 bits
 3  kappa = (Back(goal) + 2^158) >> 159;   kappa_0 += (max over k of (goal_k - (Roots(kappa)_k >> 88)) + 2^32) >> 32
 4  with s = kappa kappa on 256 coefficients and R = Btilde^2 - 49 s_0:  fail unless R >= 0 and 4476^2 (|s|^2 - s_0^2) <= (100 R)^2
 5  i_k = (round(2^96 varpi) << 96) // (Roots(kappa)_k >> 24);   j_k = i_k^2 >> 96;   r_k = isqrt((2^96 - (G_k j_k >> 120)) << 96)
 6  inv = Back(i) >> 127;   phi = Back((j << 96) // (2^96 + r)) >> 127                                96 bits

Direction (step 3):
 1  s_1 <= ... <= s_128 = 128 values bits(192), sorted;  s_0 = 0;  s_129 = 2^192;   again while s_129 - s_128 > 2^191
 2  for j = 1 .. 129:   repeat x, y = bits(105) - 2^104 each   until 2^204 + 2^106 <= x^2 + y^2 <= 2^208 - 2^106
        r = isqrt(s_j - s_(j-1));   n = isqrt(x^2 + y^2) << 16;   z_(2j-2) = x r // n;   z_(2j-1) = y r // n
 3  I = 2^192 // isqrt((z_0^2 + ... + z_256^2) << 32);   ah_t = z_t I >> 96 for t = 0 .. 256          80 bits
 4  a_t = ((ah_t >> 35) + bits(32)) >> 32;   u = bits(32)

Latent (step 5):
 1  l = the count of l' in 1 .. 15 with (u + sigma) mod M < M p_l'
 2  repeat   rho = LO_l + ((HI_l - LO_l) bits(128) >> 128)                                            112 bits
             e = Horner(EXP, 5 2^117 - ceil(rho^2 / 2^114), 120);   h = ((K_l rho >> 116) (e^2 >> 120)) >> 120
             8 times:  h = h^2 >> 120
    until bits(120) < h
 3  y_t = -s_t ah_t;   for t = 256 down to 0, on the entries t .. 256:
        c = 2^41 <v_t, y> / <v_t, v_t>, cut toward zero;   y = y - ((c v_t + 2^39) >> 40)
 4  g = rho y >> 112                                                                                  80 bits

Nonce (step 5):
 1  n0 = Rime's Sample at (V_1, V_2), drawn again at a failure
 2  w = sum over p of ((sum over j in part p of xhat_j* n0_j) << 96) // (D V_p);   pull = ((inv g_0 << 16) - phi w) >> 112
 3  centre_j = (n0_j << 64) + xhat_j pull // (D << 16)                                                64 bits
 4  for each coefficient c of the centre:   base = (c + 2^63) >> 64;   f = c - (base << 64)
        repeat v = Table(bits(128))   until bits(80) < Horner(KEEP, ((2 v f << 64) - f^2 + (897 << 126)) >> 57, 80);   ybar = base + v
 5  back to 1 if a coefficient of the image is q - 1

Score (step 7), with kc = kappa c:
 1  X = -(((<kc, g_0> << 64) + isqrt((Btilde^2 - |kc|^2) << 128) g_256) >> 78) - round(2^51 Btilde^2 delta)    units of delta, 80 bits
 2  repeat u1, u2 = bits(70) each;  u3 = bits(80)
    until (u1 >> 44, u2 >> 44, u3 >> 44) is neither (2^26 - 1, 2^26 - 1, 0) nor (0, 0, 2^36 - 1)
 3  Y = X + u1 + u2 - 2^70 - round(2^80 c_nu);   n = (Y >> 80) + (1 if u3 < Horner(UP, Y mod 2^80, 80), else 0)
```

*Constants.* $`\mathrm{LO}_0 = 8 \cdot 2^{112}`$, $`\mathrm{LO}_l = \lceil 2^{112}q_{l-1}\rceil`$ for $`l \ge 1`$, and $`\mathrm{HI}_l = \lfloor 2^{112}q_l\rfloor`$. Define $`w_l = (\mathrm{HI}_l - \mathrm{LO}_l)2^{-112}`$. The mass of shell $`l`$ under $`\chi_{257}`$ is $`m_l = (1 - 2^{-86})(p_l - p_{l+1})`$, and $`\chi_{257}`$ has the density $`\mathsf{f}(\varrho) = \varrho^{256}e^{-\varrho^2/2}/\mathsf{c}`$. For shell $`l`$ the constant is $`K_l = \lfloor 2^{124}e^{-5/4}(w_l/32m_l\mathsf{c})^{1/256}\rfloor`$, chosen so that $`h`$ is close to $`2^{120}\mathsf{f}(\varrho)w_l/32m_l`$ and a try is kept with chance 1/32 in every shell. $`\mathrm{EXP}_k = \lfloor 2^{120}/k!\rfloor`$ for $`k \le 28`$, $`\mathrm{KEEP}_k = \lfloor 2^{80}e^{-7/8 - 1/2048}/k!\rfloor`$ for $`k \le 21`$, $`\mathrm{UP}_0 = 0`$ and $`\mathrm{UP}_k = \lfloor 2^{80}\delta^k/k!(e^\delta - 1)\rfloor`$ for $`1 \le k \le 8`$. Following Glaze, Table returns $`v \in [-224, 224]`$ weighted by the masses $`\lfloor 2^{128}D_{\mathbb{Z},16}(v)\rfloor`$, and draws again for any word at or above their sum. A build may count such a word as a failed try of the rounding, a choice that alters the rate by the fixed share $`2^{-119}`$. The list ends with $`c_\nu = (2/\delta)\ln(\sinh\vartheta/\vartheta)`$ at $`\vartheta = 2^{-11}\delta`$, which is about $`2^{-32.1}`$.

*Design of the programs.* A uniform point on the sphere of $`\mathbb{R}^{258}`$ has 129 coordinate pairs. Their squared radii are distributed as the gaps between 128 sorted uniform values, and their angles are uniform [[Sibuya 1962](https://doi.org/10.1007/BF02868626), as presented in [Schnabel, Janke 2022](https://arxiv.org/abs/2204.14004), section 2.1]. Restricted to its first 257 coordinates, the point has a uniform direction, which means Direction needs only roots and quotients. The nonce comes from Glaze, with the division by $`D`$ placed last so that no error grows with the scale of the rest. The score is shifted by the *dither* $`\nu = \nu_1 + \nu_2 - c_\nu`$ units prior to the rounding of step 7, with $`\nu_1, \nu_2`$ uniform on $`[-2^{-11}, 2^{-11})`$. The constant $`c_\nu`$ is there to make $`\mathbb{E}e^{\delta\nu} = 1`$.

*Faults in Shape and Nonce.* The relation links the score to $`\kappa`$ and the latent, but the nonce is not linked to them in any way. Accordingly, a wrong rest, inv or phi passes all tests of the relation. In that case, the direction of the rest at each root is disclosed after 1 to 400 releases.<sup>[measured](../code/experiments/attacks-pingo/tests/regress_faults.rs)</sup> When inv was zeroed, a million releases disclosed its scale as well, and on stock pieces the key.<sup>[measured in a model](../code/calc/security/attacks-pingo-wrong-inverse.py)</sup> A fault that scales the pull along the rest does more damage. If the rest arrives at Nonce multiplied by 6, or inv or phi multiplied by 40, all locks open with every rule in place, and two cheaters obtain the hidden piece and a forgery from at most 32 releases. These sums break the format, no signature results, and no one except the coordinator sees this. If inv is doubled, at least 12 of 16 releases still end in signatures, and 12,000 releases disclose the key.<sup>[measured](../code/calc/variants/shared_fixed_rest.py) in floating point, on stock pieces with one honest active signer; the last on one key, with no proofs</sup> Values of another set that are mutually consistent show only a lean ([the toy of Table 7](../code/calc/variants/shared_fixed_inputs.py); [a longer run](../code/calc/variants/shared_fixed_lean.py)). The tag in Table A refuses a kept value if it has changed or if it belongs to another kind or set. No test of a signer detects faults in memory or in a build.

**Step 7, in exact form.** Let $`Y = \hat\theta/\delta + \nu`$, and let $`n = \lfloor Y\rfloor + 1`$ with chance $`(e^{\delta(Y - \lfloor Y\rfloor)} - 1)/(e^\delta - 1)`$ and $`n = \lfloor Y\rfloor`$ otherwise. Then $`\mathbb{E}[e^{\delta n} \mid \mathbf{g}] = e^{\hat\theta}`$, the difference $`\delta n - \hat\theta`$ reads only $`\hat\theta`$ and fresh coins, and it is under $`1.001\delta`$ in size.

**Step 8.** The prover forms its entries in this order.

```text
Entries:
 1  w = (u + sigma) >> 32;   r = (u + sigma) mod M;   e_l' = 1 at l' = l, else 0;   rt = (rho + 2^99) >> 100
 2  N = Btilde^2 - |kc|^2;   pad = isqrt(N);   psi = <(kc, pad), Otilde a>;   eta by (R8);   x1 = 8200^2 - |a|^2
 3  t_l = s_(i,l) >> 1;   w' = (o_i + rho_i - n) >> 13
 4  send nothing unless 0 <= x1 < 2^18 and |eta| <= Theta
 5  (R1) Scan(4 x1 + 1, 20, 32);   (R3) Four(4 r (M p_l - 1 - r) + 1);   (R4) Scan(4 rt (H_l - rt) + 1, 34, 34)
    (R5) Scan(4 (N - pad^2) + 1, 24, 43);   (R6) Scan(4 (2 pad - N + pad^2) + 1, 24, 43);   (R9) Rest(Theta^2 - eta^2)
```

*Narrower words.* An implementation may be stricter and refuse more. As a replacement for the two tests in line 1 of Shape, it may fail when a coefficient of xhat goes over $`128D`$ in the first part or $`32D`$ in the second, and, after line 3, when a coefficient of $`\kappa`$ goes over $`2^{18}`$. Lemma I makes no use of either test of line 1. Key generation must apply every such test that signing applies, and a later build must not refuse a rest that (V5) passed, because a refusal at load time would make a verdict under a live key visible. On the ramp rows the two ranges are at least 12.9 deviations of a rest out, and anything that line 4 would pass also clears the test on $`\kappa`$. With these tests in place, the ramp rows have $`F_0 \lt 2^{117}`$ and $`G_k \lt 2^{125}`$, with the sums in Roots beneath $`2^{245}`$, $`\kappa`$ beneath $`2^{25}`$ before its test and both sides of line 4 beneath $`2^{121}`$. In Nonce the sums of line 2 stay under $`2^{58}`$, pull under $`2^{100}`$, and the product in line 3 under $`2^{126}`$, or under $`2^{62.4}`$ for each 26-bit part of pull.<sup>[computed](../code/calc/variants/shared_fixed_bounds.py)</sup>

*Other forms that serve.* A call bits($`n`$) may read whole bytes and drop the spare bits. A try of Scan may take more steps and stand still once $`e = 0`$; it returns the same integers. Table may read half of its symmetric list. The coefficients in line 4 of Nonce may wait in a queue and take their tries side by side, each try on words of its own. Entries may also test each other equation, and Score may test that $`\lVert\kappa c\rVert \le \tilde{B}`$, since these tests pass for all coins (Lemmas I and B).<sup>[proof](pingo-code-forms.md#1-layouts)</sup>

*Doubles that propose.* Shift, rotation and matrix are functions of public strings, and any program serves that returns the same integers. The code takes most rounded values from doubles and runs the integer program in close cases. With IEEE 754 binary64 doubles, rounded to nearest and with no wider registers, it returns these integers on every string, void rotations too.<sup>[proof](pingo-code-forms.md#5-twist-and-matrix-in-doubles)</sup>

**Inputs.** Tables A and B follow [the rule on tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). They cover the programs of steps 3, 5, 7 and 8, the values that a response reads, and the point of the check value. All other steps and fields (steps 1, 2, 4 and 6, cells, cm, sd, pads and steering, and the keys, blinds, pads, masks and locks of step 9) are read as the base, which is section 3 of the proof. A test read as the base stands in the named step or in the first paragraph of that section. In steps 3 and 4 a refusal ends the pool, and in steps 5 to 9 it uses up the block. The exceptions are (C14) of the specification and a number that names no block, and neither changes anything. A restart drops the pool, and a process takes again only what [its store](pingo-keys.md#2-key-generation) holds. There is no dealer, judge or outside reader of a proof. The coordinator holds no secret, and every input it reads is free.

**Table A.** The programs and the folding, at an active signer $`i`$ of block $`b`$.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each, also in Table B | the row | as the base | the signer's own store (step 1); (V1) of the keys allows only printed rows, all of which have $`B \le 0.17`$ and $`T \le 17`$ |
| | $`\tilde{B}`$, $`\Theta`$, the constant of (R8), $`V_1`$, $`V_2`$, $`\omega^2`$, $`D`$, the lengths, the window and the printed constants | formed | computed from the row, by this file, section 1 of the keys and sections 1 and 3 of the proof |
| | pid, $`A_b`$, keepers, $`K_b`$, $`d_{b,k}`$, tr, ct | formed | steps 1, 2, 4 and 6 of the signer's own pool; no later message names them |
| 5 to 9, also in Table B | the pool and $`b`$ | picked | a ready pool held in memory, and one of its blocks; a number that names none of its blocks is refused and changes nothing |
| 3, 5, 7 | 32 fresh bytes | trusted | from the caller; under draw, together with the signer's own seed, pid, $`b`$, $`i`$ and the step's byte, they yield the private draws in steps 5 and 7, and in step 3 the seed of the block, which gives them under the byte 4 |
| | the words of bits($`n`$) | formed | the private draws of this step and block, with no bit used by two calls; rereading the draws of step 3 gives Direction and the salts again, and nothing else |
| 3, 5 | salts; sd | formed | parts of the draws that neither a call of bits nor a seed of Sample or of the rounding reads, because both are sent later |
| Shape | xhat | formed | $`D`$ times the signer's own rest in $`A_b`$, computed from the seeds in the store; in key generation, in every set that (V5) names and with every narrower test that signing makes |
| 3, 5, 7, 8, 9 | xhat, $`\kappa`$, inv, phi, share | formed; tested if kept | all five are the values for $`A_b`$, and $`\kappa`$, inv and phi come from one run of Shape on this xhat; before each use, a kept copy must pass [its tag](pingo-keys.md#2-key-generation), or the step derives the value again or refuses; the tag names kid, party, kind and set and no run, since all pools read it |
| 3 | masks | formed | under kappa, on pid, the least $`b`$ of this active set and $`i`$, for one $`\kappa`$; under early, on pid, $`b`$ and $`i`$, for the leaves of the block |
| | its own masked $`\kappa`$ | tested | the lengths of all 128 values; leaves are not tested in this step |
| Direction, 3 | none | formed | one run per attempt |
| Latent, 5 | $`\hat{\mathbf{a}}`$, $`u`$ | formed | those behind leaf $`k`$ of this block |
| | $`\sigma`$, $`\mathbf{v}_t`$, $`s_t`$ | formed | twist on the signer's own tr, $`b`$, $`k`$ and $`i`$; Latent runs on a void rotation too |
| Nonce, 5 | $`\mathbf{g}`$, $`\mathbf{A}`$ | formed | Latent of this attempt; the record |
| | seeds of Sample and of the rounding | formed | 64 new bytes for each call |
| 7 | $`\mu`$, the padded sum; the pick | formed | those that the signer's own ct holds, as step 6 kept them; the pick is steered on them, on the pads of this step and on the record, as in the base; no later message names $`\mu`$ or the sum |
| Score, 7 | $`c`$ | formed | SampleInBall on the signer's own pick, which is admissible; a void attempt takes no score |
| | $`\mathbf{g}`$; $`\rho_i`$; whether its own rotation is void | formed | the latent behind the nonce of this attempt, as step 5 kept it; the streams under bit; the strings that Latent read |
| Entries, 8 | $`k`$ | picked | an attempt of this block that is not void |
| | scores | as the base | step 8: the signer's own score stands, and the window holds |
| | $`\mathbf{a}`$, $`u`$, $`\varrho`$, $`l`$, $`c`$, $`n`$, $`o_i`$; $`s_{i,l}`$; $`\sigma`$, $`\tilde{\mathbf{O}}`$; salt and path | formed | what memory holds for attempt $`k`$; the streams under bit; the strings that Latent read; those of leaf $`k`$ |
| | its own entries | tested | line 4, then the lengths of all 311 masked values |
| folding, 8 | masks | formed | under early for the leaf, and under late for 53 entries and 19 field masks, each from a part of its own; the last field mask is $`x_\ast`$ |
| | weights and coins | formed | as in Table B |
| response, 9 | $`\mathbf{y}`$, $`c`$ | formed | the nonce and the pick of the attempt that the signer proved |

**Table B.** The point of the check value, at each signer in step 9, for the proof of each $`i \in A_b`$.

| What comes in | Read as | Source and test |
|-|-|-|
| $`k`$ | picked | an attempt of this block; at an active signer, the one that it proved |
| $`\tilde{c}`$, scores | tested; as the base | each score is an integer in $`[0, 2^{13})`$, which Lemma A reads; step 9: the window holds, and an active signer finds its own pick and score; within this, other scores are free, as is $`\tilde{c}`$ (48 bytes) at an idle signer |
| the list of proofs | as the base | one per member of $`A_b`$, in its order; the signer's own proof stands as sent |
| $`c`$ | formed | SampleInBall($`\tilde{c}`$), one for all proofs |
| $`\sigma`$, $`\tilde{\mathbf{O}}`$ | formed | twist on the signer's own tr, $`b`$, $`k`$ and the prover $`i`$; a void rotation is refused |
| masked $`\kappa`$ | formed | the 128 values that the list of step 4 holds for $`i`$ and $`A_b`$, whose lengths were tested there; symmetry gives the other coefficients |
| salt, path, 258 masked values | tested | each of the 258 has the least length of section 1 of the proof, and not the 128 bits that the leaf hashes; salt and path have their lengths; leaf and path give the root that step 4 lists for $`i`$ and $`b`$, at place $`k`$; a leaf names no receiver, since tr and vw compare the lists |
| 53 later masked values | tested | each has the least length of section 1 of the proof and is free within it |
| 18 values of the levels, $`x`$ | free | below $`P`$ |
| points of masks and of $`s_{i,l}`$ | formed | the signer's own set seeds without $`i`$, on the names that the prover must use |
| $`e_0`$, $`r`$, $`\mathbf{k}`$, $`\mathbf{f}`$, $`\beta_l`$, $`n`$, $`X`$, $`Y`$, $`Z`$, each $`G(1)`$ | formed | section 2, with all 37 equations |
| $`h_0`$, 37 weights | formed | the first call, on pid, $`b`$, the prover $`i`$, the signer's own ct, $`k`$, $`\tilde{c}`$, $`o_i`$ and all 311 masked values as they passed; each weight and coin, in the rows below too, has 255 bits of its own |
| $`h_l`$, $`\zeta_l`$; $`\gamma`$ | formed | a call on $`h_{l-1}`$ and both values of the level; on $`h_9`$ and $`x`$ |
| $`\gamma_p`$ | formed | the call under view, on the signer's own ct, $`k`$, $`\tilde{c}`$, all scores and all proofs as they passed, with one weight per proof |

*Free fields.* Lemma A takes any masked values within their lengths, so it bears the later entries, and the leaf and $`\kappa`$ of a cheater, which the proof's Lemma 5 (c) fixes before the toss. It reads $`c`$ only through its 49 coefficients $`\pm 1`$, which SampleInBall gives for each $`\tilde{c}`$. The proof's Lemma 4 (a) bears the values of the folding, since each stands in a call before the next coin, and its Lemma 6 (c) reads scores and $`\tilde{c}`$ through vw. Messages reach a private program through $`A_b`$, whose rest passed the key check (K5), through tr, the pick and $`k`$, and through the names of streams. Lemma F holds for all strings under twist, and Lemma B for those that are not void, which step 8 tests; both hold for all admissible challenges. A refusal reads sent values only, with three exceptions: the tests on own values in steps 3 and 8, which Lemma B and Game 5 price; the engine's tests, which Theorem C bears; and tests that always pass, namely tags and Shape on an unchanged store (Game 2 and the keys' section 2), and those under *Other forms that serve*.

**Lemma I (the key check in integers).** Let $`B \le 0.17`$. If Shape does not fail, then $`\kappa`$, read over $`\varpi`$, has $`\kappa(\zeta) \ge 2^{-10}`$, $`\kappa(\zeta)^2 \ge \Gamma(\zeta)/(1 - \omega^2)`$ and $`\kappa(\zeta) \le 0.502B`$ at each root, and $`\lVert\kappa c\rVert \le B`$ for each admissible $`c`$. The squares of the 128 integer coefficients sum to at most $`\tilde{B}^2/49`$, so each is at most $`\tilde{B}/7 \lt 2^{18}`$ in size.<sup>proof; [Lean](../lean/Pingo/Squares/Statement/Shape.lean "shaped', room")</sup>

*Proof.* Line 4 is Glaze's first inequality in exact integers, since $`s_0`$ is the mean of $`\kappa^2`$ over the roots and $`\lVert s\rVert^2 - s_0^2`$ is its variance. It gives the bound on $`\lVert\kappa c\rVert`$, and $`\kappa_0^2 + 2\sum_{t \ge 1}\kappa_t^2 = s_0 \le \tilde{B}^2/49`$. Among 128 values the largest exceeds the mean by at most $`\sqrt{127}`$ deviations, so $`\kappa(\zeta)^2 \le B^2\sqrt{127}/44.76`$. Roots($`\kappa`$) errs by at most $`\sum_{t \ge 1}\lvert\kappa_t\rvert \lt 2^{21}`$, far less than one unit after the shift by 88, and line 3 raises $`2^{32}\kappa_0`$ by at least one unit more than the largest shortfall. So $`2^{32}\kappa(\zeta_k) \ge \mathrm{goal}_k`$. The coefficients in line 1 are low by under 2 units, so $`G_k`$ lies within $`511 + 127\Gamma_0`$ units of $`2^{120}\Gamma(\zeta_k)`$, where $`\Gamma_0`$ is the mean of $`\Gamma`$. Taking means in the last two bounds gives $`\Gamma_0 \lt 1.01B^2/49`$, so the error is under 512 units, and goal is at least $`2^{32}\varpi\max(\sqrt{\Gamma/(1 - \omega^2)}, 2^{-10})`$. $`\square`$

**Lemma B (completeness).** Let $`B \le 0.17`$. Take a rest that passes Shape, any string under twist whose rotation is not void, any admissible $`c`$, any mask bits, and any values that the programs give for $`\hat{\mathbf{a}}`$, $`u`$, $`\varrho`$, $`\mathbf{g}`$, the dither and $`n`$. Except with chance $`2^{-159}`$ over the 257 coins that round $`\mathbf{a}`$, the test in line 4 of Entries passes, and then the entries meet all equations and the bounds of Table 2. Apart from the test that a masked value fits its length, which Game 5 reads as a function of that value, and the engine's tests, which Theorem C bears, no other step refuses on a secret (*Free fields* lists the tests). The lemma holds for any programs with line 4 of Direction, line 1 of Latent, lines 2 and 3 of Score and Entries as printed, if Latent, Nonce, Score and lines 1 to 3 of Direction use neither $`\mathbf{a}`$ nor the coins that round it, of any attempt, and their computed values have $`\lvert\lVert\hat{\mathbf{a}}\rVert - 1\rvert`$, $`\lVert\mathbf{g} - \varrho\mathbf{O}\hat{\mathbf{a}}\rVert`$ and the error of $`X`$ at this $`\mathbf{g}`$ under $`2^{-60}`$, each $`\lvert\hat{a}_t\rvert \le 1`$, and $`\max(8, q_{l-1}) - 2^{-60} \le \varrho \le q_l + 2^{-60}`$, where $`q_{-1} = 0`$.<sup>proof; figures [computed](../code/calc/variants/shared_fixed_bounds.py); [Lean](../lean/Pingo/Squares/Statement/Entries.lean "meets, sizes, tail, complete"), and for [the printed programs](../lean/Pingo/Squares/Statement/Programs.lean "accurate, printed"), without the clause on refusals</sup>

*Proof.* Our programs meet the premises by section 4, and since the root in line 3 of Direction is at least $`2^{16}\lvert z_t\rvert`$. Put $`\mathbf{e} = \mathbf{a} - 2^{13}\hat{\mathbf{a}}`$. Given all else, its entries are independent, each takes two values 1 apart, and each mean lies in $`(-2^{-32}, 0]`$. By Hoeffding's inequality the inner product of the centred errors with a fixed unit vector passes 7.47 in size with chance $`2e^{-2 \cdot 7.47^2} \lt 2^{-160}`$, and the means add at most $`\sqrt{257} \cdot 2^{-32}`$. We use two vectors, and both are fixed by values that do not read these coins.

*(R1).* Take the direction of $`\hat{\mathbf{a}}`$. Then $`x_1 = 8200^2 - 2^{26}\lVert\hat{\mathbf{a}}\rVert^2 - 2^{14}\langle\hat{\mathbf{a}}, \mathbf{e}\rangle - \lVert\mathbf{e}\rVert^2`$ lies in $`[8{,}490, 253{,}525]`$, below $`2^{18}`$.

*(R9).* Take the direction of $`\tilde{\mathbf{O}}^\top\mathbf{k}`$. The matrix $`2^{-24}\tilde{\mathbf{O}}`$ lies within $`2^{-16.2} + 257 \cdot 2^{-25} \lt 2.1 \cdot 10^{-5}`$ of $`\mathbf{O}`$. The value $`\eta\delta/2^{63}`$ is the sent score less the proved one, and it has six parts. The rounding of the score is at most $`\delta`$, and the dither is under $`2.7 \cdot 10^{-6}`$. The rounding of the pad moves $`\mathbf{k}/\varpi`$ by under $`1/\varpi`$, at a radius under 24.018, which gives $`4.0 \cdot 10^{-6}`$. The errors $`\mathbf{e}`$ give $`0.021902B`$, the rounding of the radius $`0.000123B`$ and the matrix $`0.000505B`$. These sum to at most $`\delta + 0.02253B + 6.7 \cdot 10^{-6}`$, inside the tolerance. So $`\lvert\eta\rvert \le \Theta`$, and Lemma S (c) gives $`\eta^2 + y_1^2 \le \Theta^2 \lt 2^{128.6}`$, $`y_2^2 \le 2\Theta`$ and $`z^2 \le 8\Theta`$.

*The others hold for all coins.* The rank has $`Mp_{l+1} \le r \lt Mp_l`$, so the number in (R3) is at most $`\frac34 2^{64}`$, and Lemma S (b) applies. The radius rounds to $`H_{l-1} - 1 \le \tilde\varrho \le H_l`$, with $`2^{15}`$ as the lower end in shell 0, and these are the values of Lemma S (a). By Lemma I, $`0 \le N \le \tilde{B}^2 \lt 2^{40}`$, so the two numbers in (R5) and (R6) are positive and sum to $`8\tilde\varsigma + 2 \lt 2^{23}`$. Further, $`\lvert\psi\rvert \le \lVert\mathbf{k}\rVert\lVert\tilde{\mathbf{O}}\rVert\lVert\mathbf{a}\rVert`$, each $`\lvert a_t\rvert \le 2^{13}`$, and $`\lvert n\rvert \lt 1{,}520`$ makes $`w' \in \lbrace 0, 1, 2\rbrace`$. $`\square`$

## 4. Exact draws

In the *exact form* a signer draws $`\hat{\mathbf{a}}`$ uniformly on the sphere, $`u`$ uniformly in $`[0, M)`$ and $`\varrho`$ from $`\chi_{257}`$ within the shell $`l`$ of its rank, and puts $`\mathbf{g} = \varrho\mathbf{O}\hat{\mathbf{a}}`$. Its nonce is the discrete Gaussian on $`\mathbb{Z}^{2816}`$ with centre $`\mathsf{X}\kappa^{-1}\mathbf{g}_0`$ and covariance $`\Sigma - \mathsf{X}\kappa^{-2}\mathsf{X}^\top`$, given that its image has no coefficient $`q - 1`$. Its score is that of step 7 in exact form. Each loop of the programs has a *count* of tries, which time may show. The count of line 2 of Score also holds which of the two triples each dropped draw met, a fair bit that is independent of all else. In the exact form the counts come from fixed distributions and are independent of all else.

Read each word of coins as the first bits of a uniform real. The *latent behind* a run is $`\mathbf{g}^\ast = \varrho^\ast\mathbf{O}\hat{\mathbf{a}}^\ast`$, computed exactly from these reals. Table 4 lists what the lemma asks of a program, what ours give for all coins that they keep, and the price of each step as a Rényi divergence of order $`a_0 = 2^{14}`$.

**Table 4.** The steps of one attempt at one signer. The prices are those of the second column.<sup>[computed](../code/calc/variants/shared_fixed_bounds.py)</sup>

| Step | Asked | Our programs | Price |
|-|-|-|-|
| direction | $`\hat{\mathbf{a}}^\ast`$ has density at most $`1 + 2^{-86.8}`$ | $`1 + 2^{-93}`$; $`\hat{\mathbf{a}}`$ within $`2^{-74.7}`$ of it, length within $`2^{-75.9}`$ of 1 | $`2^{-86.8}`$ |
| radius | $`\varrho^\ast`$ and its count cost at most $`2^{-93}`$ | density $`1 + 2^{-102}`$, count $`2^{-190}`$; $`\varrho`$ within $`2^{-111.9}`$ | $`2^{-93}`$ |
| $`\mathbf{g}`$ | within $`2^{-63}`$ of $`\mathbf{g}^\ast`$ | $`2^{-64.9}`$ | below |
| $`\mathbf{n}_0`$ | [Rime's sampler](rime.md#appendix-c-tests-samplers-and-tables) | each value within 13 deviations | $`2^{-81.8}`$ at most on the rows |
| centre | within $`\sqrt{V_1}2^{-63} + 2^{-58} \lt 2^{-46.9}`$ in Euclidean norm | the same | $`2^{-87.8}`$ |
| rounding | Glaze's table; the coin within a share $`2^{-62.7}`$ | $`2^{-73}`$ | $`2^{-97.9}`$, and $`2^{-99}`$ for the counts |
| second draw of a nonce | | | $`2^{-108.9}`$, and a factor $`1/(1 - 2^{-12})`$ on all rows of the nonce |
| score | lines 2 and 3 of Score; $`X`$, $`Y`$ and the last coin within $`2^{-57}`$ unit in all | $`2^{-58.9}`$ | $`2^{-86.7}`$ |

The lemma also asks that $`u`$ and the shell follow line 4 of Direction and line 1 of Latent, that the nonce follows lines 1, 4 and 5 of Nonce, that each loop makes independent tries, that Latent, Nonce, Score and lines 1 to 3 of Direction use neither $`\mathbf{a}`$ nor the coins that round it, of any attempt, and that the loops of the direction, of Table, of Sample and of the dither have rates that read no secret.

**Lemma F (exact draws).** Take a good matrix, a row of the proof, honest states whose rests pass Shape, any strings under twist, void or not, and any admissible challenges. Let latents show only through nonces, scores and counts. Let the programs meet the second column of Table 4 and the sentence under it, apart from an event of chance $`\varepsilon_{\rm dir}`$ per direction. Stop at these events, at a cost of $`\varepsilon_{\rm reg} = Q_aT'\varepsilon_{\rm dir}`$. Then the programs of steps 3, 5 and 7 can give way to the exact form: each step has, given the past, a divergence of order $`2^{14}`$ from its exact form, and these sum to at most $`\Lambda_{\rm fix} = Q_aT'2^{-81.6}`$. So $`\Pr_5[\mathsf{Ev}] \le \varepsilon_{\rm reg} + e^{\Lambda_{\rm fix}}\Pr_6[\mathsf{Ev}]^{1 - 2^{-14}}`$ if nothing else changes. The programs of section 3 meet the table with $`\varepsilon_{\rm dir} = 0`$.<sup>proof, with constants computed for [the programs](../code/calc/variants/shared_fixed_bounds.py) and [the sampler](../code/calc/variants/shared_fixed_nonce.py); [Lean](../lean/Pingo/Scores/Statement/Fixed.lean "priced, programsMeet, fixedDraws") for one signer, and for the programs of section 3 on the game on attempts, both for $`\varepsilon_{\rm dir} = 0`$, with an exact radius that begins at 8, without counts of tries and without keys on small families</sup>

Per attempt and signer the prices of Table 4 sum to $`2^{-81.69}`$, and the worst row comes to $`2^{-81.72}`$, inside $`2^{-81.6}`$.<sup>[computed](../code/calc/variants/shared_fixed_bounds.py), with [the sampler's prices](../code/calc/variants/shared_fixed_nonce.py)</sup> With $`T' \le 17`$, $`\Lambda_{\rm fix}`$ is at most 0.022 nat. With the power the step costs at most 0.044 bit at an advantage of $`2^{-192}`$. A program with $`\varepsilon_{\rm dir} \gt 0`$ must meet the premises of Lemma B off the same event. Game 4 then makes the stop, for directions that step 5 reads, and keeps it up to Game 6, so $`\varepsilon_{\rm chk}`$ gains $`\varepsilon_{\rm reg}`$.

*Proof.* Let both games draw the reals. Write $`\mathcal{A}`$ for the distribution of a step under the programs and $`\mathcal{E}`$ for its exact form, given the same past. If $`\mathbb{E}_{\mathcal{E}}(\mathcal{A}/\mathcal{E})^{a_0} \le e^{(a_0 - 1)d}`$ at each step, the product of the ratios has this moment with the sum of the $`d`$, and Hölder's inequality gives the claim, as in [Rime's Lemma 4](rime.md#63-games-5-to-7-make-draws-lazy-and-exact). A step needs its bound only on pasts that the programs can reach, since the product is zero on the others. We use facts (i) to (iii) in the proof of [Glaze's Lemma 11](glaze.md#fixed-point), and that $`\mathcal{A} \le (1 + \beta)\mathcal{E}`$ gives $`d \le \beta`$.

*Counts.* In a loop of independent tries the count is independent of the value kept. The loops of Direction, of Table, of Sample and of the dither have rates that read no secret, so their counts have one distribution in both games. For the others the exact form takes the rates 1/32, $`e^{-7/16}`$ and the share of images with no coefficient $`q - 1`$. Two geometric distributions with rates $`r(1 + \theta)`$ and $`r`$ have the moment $`r(1 + \theta)^{a_0}/(1 - (1 - r)(1 - r\theta/(1 - r))^{a_0})`$.

*Direction.* The value $`u`$, the rank and the shell are exact. In the exact form the reals behind line 1 are uniform, and those of a pair are uniform on the ring of radii $`2^{102}`$ to $`2^{104}`$. The test of line 2 keeps a pair only if its whole cell lies in the ring, and it drops a share under $`12.4 \cdot 2^{-104}`$ of the ring. Line 1 drops a share $`2^{-127.9}`$. By (i) the density is at most $`1 + 2^{-93}`$. Sorting moves no value by more than its cell, so a gap errs by under one unit of $`2^{-192}`$ and its root by at most $`2^{-96}`$. Two vectors $`\mathbf{p}, \mathbf{p}'`$ have directions within $`2\lVert\mathbf{p} - \mathbf{p}'\rVert/(\lVert\mathbf{p}\rVert + \lVert\mathbf{p}'\rVert)`$. So $`2^{-80}\mathbf{z}`$ lies within $`\sqrt{258} \cdot 2^{-80} + \sqrt{129} \cdot 2^{-95} + 2^{-100.6}`$ of the exact point. The first 257 coordinates have length $`\sqrt{1/2}`$ or more by line 1, which multiplies this error by $`\sqrt2`$, and line 3 adds $`\sqrt{257} \cdot 2^{-80} + 2^{-94.7}`$.

*Radius.* The real $`\varrho^\ast = 2^{-112}\mathrm{LO}_l + w_lU^\ast`$ is uniform on an interval inside the shell, and $`0 \le \varrho^\ast - \varrho \lt 2^{-111.9}`$. Put $`\alpha(x) = \mathsf{f}(x)w_l/32m_l`$, which stays under 0.9 in all shells. All roundings go down and the series has positive terms, so $`2^{-120}h \le \alpha(\varrho)`$. The argument of Horner lies in $`[0, 9/16]`$, so $`e`$ loses a share under $`6 \cdot 2^{-120}`$, the first $`h`$ loses under 19.7 units, and each squaring doubles the loss and adds one, which gives under 5,300 units. The slope of $`\ln\alpha`$ is at most 24 in size on $`[8, 24.02]`$. The ends of the interval drop a share under $`2^{-103.8}`$ of a shell, and the values below 8 have a chance under $`2^{-122}`$. So a try is kept with chance $`(1 + \theta)/32`$ for $`\lvert\theta\rvert \lt 2^{-102}`$, and the kept $`\varrho^\ast`$ has density at most $`(1 + 2^{-102})\mathsf{f}/m_l`$.

*Rotation.* A reflection errs by at most $`\sqrt{m}/2 + 2^{-40}\lVert\mathbf{v}_t\rVert`$ units on its $`m`$ entries, and exact reflections keep norms. With $`\lVert\mathbf{v}_t\rVert \le 2\lVert\mathbf{x}_t\rVert + 1`$ and radii under 7.07, the errors sum to $`2^{-69.56}`$ for every string. The radius multiplies this and the error of the direction by at most 24.02.

*Centre.* Let $`\sigma_1 = \sqrt{V_1}`$. A self-adjoint factor $`a`$ has $`\lVert\mathsf{X}a\mathbf{y}\rVert \le \sigma_1\max_\zeta\sqrt{\Gamma}\lvert a\rvert \cdot \lVert\mathbf{y}\rVert`$, and $`\sqrt\Gamma \le \kappa \le 0.086`$ by Lemma I. At each root, $`i_k`$ is within a share $`2^{-99}`$ of $`\kappa^{-1} \le 2^{10}`$. So $`\Gamma\kappa^{-2}`$ errs by under $`2^{-90.9}`$, and its complement's root, which is at least $`\omega \gt 0.1`$, by under $`2^{-87.5}`$. Line 6 adds at most $`255(2^{-96} + 2^{-101})`$ at a root. The error in $`\phi`$ meets $`\Sigma_0^{-1/2}\mathbf{n}_0`$, of norm at most $`13\sqrt{2816}`$, with the factor $`\sigma_1\Gamma`$, and this gives $`2^{-62}`$. The error in inv gives $`2^{-70}`$, and the cuts of $`\mathbf{w}`$, of pull and of the centre give $`2^{-64.9}`$, $`2^{-63.5}`$ and $`2^{-58.2}`$. No term reads $`D`$. The error in $`\mathbf{g}`$ enters with the factor $`\sigma_1`$.

*One try of the nonce.* Part (b) of Glaze's Lemma 11 reads a row through two facts: $`\omega^2\Sigma_0`$ has deviations of at least $`\sqrt{32} \cdot 1183`$ and 1,200, which holds by the choice of $`\omega`$, and $`6.45\sqrt{V_1/V_2} \lt 40.1`$. The ratio of the widths is at most 6.11 on the rows. So with exact $`\mathbf{n}_0`$, centre and rounding the nonce is within $`1 + 2^{-173.9}`$ of the discrete Gaussian. The paragraph *Nonce* in the proof of part (a) then prices $`\mathbf{n}_0`$ by [the sampler's divergence at these variances](../code/calc/variants/shared_fixed_nonce.py), the rounding by (i) and (ii), and the centre by (iii). It needs no regular draw here, since the bound on the centre holds for all outputs of Sample. The argument of Horner for the coin lies in $`[0, 7/8]`$, so it loses under 17 units and a remainder of $`2^{-75}`$, of a value above 0.416.

*The second draw.* In the exact form let a try fail with the fixed chance $`r_0 \lt 2^{-12.4}`$. By Rime's Lemma 3 (a) the discrete Gaussian fails and passes with chances within $`e_{\rm s}`$ of these, which adds $`\ln e_{\rm s} \lt 2^{-108.9}`$ to a try. Let one try have the moment $`1 + \mathsf{m}`$, and let $`r'`$ be the part of it on failed tries. The loop has the moment $`1 + \mathsf{m}/(1 - r')`$. Since $`x^{a_0} \ge 1 - a_0(1 - x)`$, we have $`r' \le r_0 + \mathsf{m} + a_0\Delta`$ for the statistical distance $`\Delta \lt 2^{-40}`$ that Pinsker's inequality gives. So $`r' \lt 2^{-12}`$.

*Score.* Work in units of $`\delta`$, with $`\epsilon = 2^{-10}`$. Let $`\pi(v) = (e^{\delta v} - 1)/(e^\delta - 1)`$ on $`[0, 1]`$, whose slope lies in $`[0.9986, 1.0014]`$, and put $`W' = \nu - \pi^{-1}(U_3)`$ for the reals behind the three words. The exact score is $`\lfloor X^\ast + W'\rfloor + 1`$, with $`X^\ast = \hat\theta/\delta`$ at $`\mathbf{g}^\ast`$. The program gives $`\lfloor X^\ast + W' + e\rfloor + 1`$ for some $`\lvert e\rvert \le \eta_{\rm s} = 2^{-57}`$. Indeed $`\lVert\mathbf{k}\rVert 2^{-63}/2^{14} \le 2^{-57.02}`$, the root and the cuts add under $`2^{-73}`$, and Horner is low by under 17 units of $`2^{-80}`$, which moves the point where the coin turns by under $`2^{-75.9}`$.

The variable $`W'`$ lives on an interval of length $`1 + 2\epsilon`$. At a distance $`s \le 1`$ from either end its density lies between 0.9986 and 1.0014 times $`G(s/\epsilon)`$, where $`G(x)`$ is $`x^2/2`$ up to 1, $`1 - (2 - x)^2/2`$ up to 2, and 1 beyond. Line 2 drops coins of mass $`p = 2^{-87}`$. If $`W'`$ lies within $`s_0 = 2^{-36}/1.0014`$ of an end, all three words lie within $`2^{-36}`$ of their ends in these units, so the coins are dropped.

Each integer $`n`$ has a *cell*, the part of the interval that gives $`n`$ in the exact form, and at most three cells are not empty. Let $`F_n`$ sum, over the inner ends of the cell, the largest density within $`\eta_{\rm s}`$ of the end, and let $`b_n`$ be the mass of dropped coins in the cell. Then $`\mathcal{E}(n) - \eta_{\rm s}F_n - b_n \le \mathcal{A}(n) \le (\mathcal{E}(n) + \eta_{\rm s}F_n)/(1 - p)`$. An empty cell, or an outer cell of length $`s \lt s_0 - \eta_{\rm s}`$, has $`\mathcal{A}(n) = 0`$ and $`\mathcal{E}(n) = b_n`$. A longer outer cell has $`F_n/\mathcal{E}(n) \le 3.01/s`$ and $`F_n^2/\mathcal{E}(n) \le 1.64/\epsilon`$, since $`G^2/\int_0G \le 1.63`$. A middle cell has mass above 0.99. So the ratio $`x = \mathcal{A}/\mathcal{E}`$ stays under $`1 + \beta`$ with $`\beta = 2^{-19.4}`$, and $`\sum_nF_n^2/\mathcal{E}(n) \lt 3{,}370`$ over the cells with $`\mathcal{A}(n) \gt 0`$.

The moment is 1 plus the mean of $`x^{a_0} - 1 - a_0(x - 1)`$. For $`x \ge 1`$ this is at most $`\frac12a_0^2e^{a_0\beta}(x - 1)^2`$. For $`x = 1 - t`$ it is convex and rising in $`t`$, with slope at most $`a_0`$, and at most $`\frac12a_0^2t^2`$, so the parts $`b_n`$ cost $`a_0p`$ in all. Hence $`d \le \frac{a_0}{a_0 - 1}(p + \frac12a_0e^{a_0\beta}\chi)`$ with $`\chi \le 3{,}374\,\eta_{\rm s}^2 + 2^{12}p^2`$, which is $`2^{-86.7}`$. The bound holds for each $`X^\ast`$, so for each challenge and each past. $`\square`$

The bound cannot do without either part of the dither, even though we know of no attack when they are missing. Drop the second draw in line 2, and an integer of exact mass zero can get mass $`2^{-153}`$. Drop the dither entirely, and it can get $`2^{-57}`$. Either way the divergence is infinite. A normal dither whose 12 deviations fit the same room would need seven more bits.

## 5. What must run in constant time

The implementation must run in fixed time. Table 5 goes step by step through what this demands and what may be visible, and [the code's README](../code/glaze/shared/README.md) explains how the code is tested for it.

The theorem's adversary sees replies only. An implementation matches this if the time and the memory addresses of each try read no secret, so that only counts of tries show. Each value has a width that the row and $`D`$ fix. Four takes unsigned words of 64 bits and Rest 129 bits. For $`D \le 2^{32}`$ all values of Shape, Direction, Latent, Nonce and Score fit 256 bits with a sign, and those after the two tests in line 1 of Shape fit 244. These tests refuse no rest that line 4 would pass, since the proof of Lemma I gives $`\Gamma_0 \lt 2^{-10.7}`$. The rows have $`D \lt 2^{22}`$. With the narrower tests of section 3, words of 64, 128 and 256 bits serve on the ramp rows, and four values have under 1.5 bits of room.<sup>[computed](../code/calc/variants/shared_fixed_bounds.py)</sup> A product of 128 bits that tests for overflow can take a branch on its operands, so such products of secrets wrap.

If counts show, Game 6 takes another order. It first draws each direction and $`u`$ in step 5, which is free, since the counts of step 3 are independent of the values kept and read no secret. It then makes the whole step *Exact* in one hop, Lemma F together with the draws of the key, the masks and the locks, so that the power falls once. Radius and nonce are drawn in step 5, where the pool is ready and the attempt counts in $`Q_a`$. In the exact form the counts are independent of all else, so the latents can now wait until the state opens, and later games draw the counts from their fixed distributions. A leaf is a salted digest, which Game 4 draws uniformly, so the leaves of a block may show too.<sup>proof</sup>

**Table 5.** Secrets that the steps read.

| Step | Fixed time asks for | What may show |
|-|-|-|
| Shape, at key generation and load | sums over all places, roots and quotients bit by bit, maxima by masks | whether the check passes, and at which test it fails |
| Direction | a sorting network [[Batcher 1968](https://doi.org/10.1145/1468075.1468121)], 1,471 comparators for 128 values; 259 roots and 259 quotients bit by bit | the counts of lines 1 and 2 |
| shell | 15 comparisons; all 16 rows of LO, HI, $`K`$, $`H`$ and $`Mp`$ are read, and one is kept by masks | nothing |
| radius | the same steps in each try, and the rate 1/32 in all shells | the count |
| rotation, centre | public divisors; products and quotients whose time reads no operand | nothing |
| Sample, Table and the coin | Rime's and Glaze's rules: each table is read whole | failures and counts |
| image and cells | products modulo $`q`$, the test for $`q - 1`$, the quotient by the cell width and the pad, by masks and with no early exit | the count of second draws |
| Score | a root, products and steps of Horner whose time reads no operand, and a comparison by masks; the mask $`\rho_i`$ from its bit sums with no branch | the count of line 2, and which of its two triples a dropped draw met |
| Entries | products as above, roots bit by bit, Scan with its fixed steps, shell bits, halves and carry by shifts | the refusal of line 4 |
| masks, folding, points, keys | counts of ones and arithmetic modulo $`P`$ with no branch and no early exit | whether a value that the step sends fits; step 3 does not test the leaves |
| response, masks and lock in step 9 | products and sums modulo $`q`$ with no branch | nothing |

A root or a quotient by bits takes one step per bit of the result. The worst fault is a radius whose time reads the shell. If each shell ran at its best rate, the mean counts would be 14, 1.3 and 29 in the shells 0, 7 and 15,<sup>[computed](../code/calc/variants/shared_fixed_toy.py)</sup> and nonces known to lie in the top shell give the line of the rest at each root ([Glaze's Table 1](glaze.md#model)). The public rotation and its matrix need no fixed time, and they must agree bit for bit in all builds.

## 6. Costs, errors and what dropped rules give away

A proof has 2,300 to 2,533 bytes of masked entries, from $`T = 5`$ to 17, and 608 bytes of folding, 78 or 79 bytes fewer than the variant with 21 squares. Of the saving, 64 bytes come from the shorter folding, 6 from tighter sizes, which would serve 21 squares as well, and 8 or 9 from the squares. Rounds, $`B`$, the tolerance and $`\mu_0`$ are the same in both forms. At five rounds, with spare commitments ready, a signer sends 0.04 to 0.09 kB less per signature on the ramp rows and receives 0.2 to 1.4 kB less. The streams for a proof shrink by 1.6%, and the folding runs on half as many places.<sup>[computed](../code/calc/variants/shared_fixed_costs.py)</sup> [Section 1](#1-squares-in-fixed-time) gives the times of the squares and, for the search for primes, a count of 50,041 primality tests in place of a time. Built for x86-64-v3, the code runs Direction, Latent, the rounding of the nonce and Score in 0.93 ms of one core per attempt: 0.16, 0.23, 0.53 and 0.01 ms, the medians of the benchmark's lines fix, draw, 2,816 roundings and score. The whole of Nonce, with Sample, the centre, the image and the cells, takes 1.28 ms, the public rotation takes 0.47 ms, and Direction runs again in step 5. So an attempt takes 2.31 ms in these programs, beside 0.58 ms for the steering. For a called attempt each signer also forms rotation and matrix once for each of the $`T'`$ proofs, at 2.69 ms each, which is 8 ms at $`T' = 3`$ and 46 ms at 17 (lines nonce, twist, steer and matrix).<sup>[measured](../code/glaze/shared/runs/parts.txt), sums [computed](../code/calc/terms/pingo_dealt.py)</sup>

[A toy](../code/calc/variants/shared_fixed_toy.py) checks each program against arithmetic at 640 bits on the reals behind its coins (Table 6). If any one rule of the relation is left out, false scores pass. If all rules are in place, they all fail. In [the toy of Table 7](../code/calc/variants/shared_fixed_inputs.py), scores of three nats pass without (R8), of 3 and −9 nats without (R9), and of 3, 6 and −1 nats without the length of the rest $`z`$. [A toy](../code/calc/variants/pingo_toy.py) on the same relation, with floats standing in for the programs, drops (R1), (R3), (R4), (R6), all lengths at once and the later entries in the first call. [The crate's tests](../code/glaze/shared/tests/cheats.rs) pass and show the same for (R2), (R5), (R7) and (R10). [Others](../code/glaze/shared/tests/scores.rs), with [the attacks on Pingo](../code/experiments/attacks-pingo/tests/false_scores.rs), act out (R1), (R3), (R4), (R6) to (R10) and $`e_0`$ in whole sessions.<sup>measured</sup>

**Table 6.** The largest error seen in small samples, beside the proved bound and a control that passes it. The samples are 30 directions, 2,432 radii, 3 latents and matrices, one centre for each of two rests, 3,003 coins and 120 scores on 3 latents. The bound on the matrix is $`2^{-16.2} + 257 \cdot 2^{-25}`$, from the step on (R9).<sup>[measured](../code/calc/variants/shared_fixed_toy.py); bounds [computed](../code/calc/variants/shared_fixed_bounds.py)</sup>

| Value | Seen | Bound | Control |
|-|-|-|-|
| direction | $`2^{-75.8}`$ | $`2^{-74.7}`$ | words of 64 bits: $`2^{-56.4}`$ |
| chance to keep a radius, units of $`2^{-120}`$ lost | 0 to 1,323 | 0 to 5,300 | |
| $`\mathbf{g}`$ | $`2^{-69.7}`$ | $`2^{-64.9}`$ | |
| matrix of the relation | $`2^{-20.8}`$ | $`2^{-15.5}`$ | |
| centre, at $`D = 2^{21.3}`$ and with $`\kappa`$ at its floor | $`2^{-55.7}`$; $`2^{-57.4}`$ | $`2^{-46.9}`$ | 40 bits for inv and phi: $`2^{-26.4}`$; $`2^{-33.9}`$ |
| coin of the rounding, as a share | $`2^{-74.9}`$ | $`2^{-73}`$ | |
| score, in units | $`2^{-67.1}`$ | $`2^{-58.9}`$ | |
| $`\mathbb{E}e^{\delta n - \hat\theta} - 1`$ | $`2^{-85.7}`$ | | rounding with no bias: $`2^{-20.1}`$ |

[A second toy](../code/calc/variants/shared_fixed_inputs.py) plays the attacks of Table 7 on Tables A and B among five signers, two of them corrupt, on a dealt key of stock pieces.<sup>[measured](../code/calc/variants/shared_fixed_inputs.py)</sup> In it the toss and steps 1 and 2 are ideal, a pool has one block and tests its tags once, a play with no signature hashes its challenge from the cells, and pads on cells, gates and pair masks are left out. All runs but one honest run take floats in place of twist, Shape, Direction, Latent, Nonce and Score. The attack among 13 checkers has one prover, a made-up $`\kappa`$ and a keeper that is not active.

**Table 7.** What passes or shows with the rules of a row dropped. A false score lies outside the range of Lemma A, and it *passes* if the lock of an honest keeper opens. The *direction* is that of the first part of an honest rest at each complex root. In the three cases that show it, 32 releases or fewer give two cheaters the hidden piece and a forgery that the stock verifier accepts, and on 12 more keys 32 releases serve on 8 or more and 128 on all.<sup>[measured](../code/calc/variants/shared_fixed_inputs.py); the key [measured](../code/calc/variants/shared_fixed_rest.py) in floats, on stock pieces with three active signers of five, one of them honest, and on the 12 keys with no proofs and the fault on inv in memory</sup>

| Rule dropped | What passed or showed |
|-|-|
| 255 bits for the 37 weights; the coins $`\zeta_l`$; $`\gamma`$; the weights $`\gamma_p`$ | at 8 bits, a score of three nats after a search over about $`2^8`$ calls, in each case |
| a weight for each equation | three nats with no search, with the error of (R8) moved into $`z`$ |
| a coin reads its two values; $`\gamma`$ reads $`x`$ | the same, with no search |
| the range of a score | three nats more, on $`o_i + jP`$ in up to 268 bits; 19 units less, on a value below $`P`$ |
| the length of $`z`$; of $`y_1`$; of $`y_2`$ | three nats, in each case |
| the length of the carry; of a half | three nats more; 1,024 units more |
| the length of $`w`$; of the first root of (R3); of its other roots | the top shell, in each case |
| the length of the roots of (R1); (R4); (R5); (R6) | a direction thirty times too long; a radius of 200; a pad forty times too long; the other sign of the pad |
| the length of $`\kappa`$; of $`\mathbf{a}`$ | three nats, by a root of $`-1`$ modulo $`P`$, at a rotation that we set and that has the chance $`2^{-25}`$; $`2^{-22}`$ for each attempt |
| the least length of $`\mathbf{a}`$, against 128 bits | three nats, at a rotation that we set and that has the chance $`2^{-22}`$ for each attempt |
| the length of $`\eta`$; the least lengths | three nats, among 13 checkers of one proof; three nats, in words of 128 bits |
| $`c`$, $`\sigma`$, $`\tilde{\mathbf{O}}`$, $`\Theta`$ and $`\kappa`$ are formed | a false score, on another value in the proof, in each case (for $`\Theta`$ the value $`2^{75}`$) |
| the path | a direction picked after the toss |
| the own pick; the own $`\mu`$ in step 7 | a forgery, in each case |
| keepers are formed; $`d`$ is formed | the honest response left with no lock, beside three nats; five attempts of five passed the window |
| the 18 field masks; $`x_\ast`$ | the first value gives the honest score within 5 units in 16 releases of 20 or more, where a fixed guess gives about 2; a guess of all honest entries can be tested |
| new bytes for Sample | a failed draw repeats for ever, at a rate of failure that only the toy has |
| new bytes for Sample and for the rounding | a coefficient $`q - 1`$ repeats for ever, at its rate of $`2^{-12.4}`$ for each nonce, met within 15,000 nonces |
| new bytes for Sample, with bytes kept over blocks | two releases show the direction, and [32 or fewer](../code/calc/variants/shared_fixed_rest.py) give the key |
| the tag; the kind in it | after a fault that multiplies inv by 40, or exchanges inv and phi, one release shows the direction, and [32 or fewer](../code/calc/variants/shared_fixed_rest.py) give the key |
| the set in the tag | a release on xhat, $`\kappa`$, inv and phi of another set |

In [a longer run](../code/calc/variants/shared_fixed_lean.py) 9,000 such releases leaned by 4.8 deviations along $`c`$ times the difference of the two rests (5.2 expected), and 9,000 on true values by 1.0, in one run each, with a standard error of 1.<sup>[measured](../code/calc/variants/shared_fixed_lean.py)</sup> The difference of the two rests is $`\tfrac23(p - p')`$, for the hidden piece $`p`$ and a piece $`p'`$ that both cheaters hold, so the lean is measured along a direction known in advance and recovers no rest. The runs that count many releases or nonces leave out proofs, rotations and idle signers. Lemmas F and I read the new bytes for the rounding and the test that $`c`$ is admissible, and the proof's section 3 asks for one encoding of a field value.

[The code's tests](../code/glaze/shared/tests/cheats.rs) drop each equation (`each_false_score_passes_only_without_its_rule`, `each_bit_has_its_equation`) and the later entries in the first call (`lengths_and_the_first_call_are_needed`). With no rule dropped they see all entries in the first call (`the_first_call_reads_all_entries`), the digest before in each later call (`the_coins_follow_the_chain_of_calls`) and refusals at both ends of $`x_1`$ (`the_prover_refuses_on_each_part_of_its_test`). [Others](../code/glaze/shared/tests/scores.rs) see refusals at $`\lvert\eta\rvert \gt \Theta`$ and at a long own entry (`no_proof_leaves_with_a_false_or_long_entry`) and one weight for each proof (`each_slot_has_its_weight`), and [these](../code/glaze/shared/tests/refusals.rs) refusals at void rotations, calls and lists.

## 7. Limits

Two kinds of constants enter the lemmas. The counts $`J`$ of Lemma S are the result of an exhaustive computation in machine integers, which [Lean's kernel](../lean/Pingo/Squares/Statement/Scan.lean "short, long, radii") redoes; Lean also checks [the ends <i>H</i><sub><i>l</i></sub> of the shells](../lean/Pingo/Scores/Statement/Shells.lean "endsHold"). The remaining constants in the programs are worked out in arithmetic at 640 bits, and a second formula cross-checks [the ends of the shells](../code/calc/variants/shared_fixed_bounds.py) and [the constant of the dither](../code/calc/variants/shared_fixed_toy.py). Most bounds on sizes and errors are computed in doubles. Interval arithmetic encloses neither these bounds nor the constants at 640 bits. The price of Rime's sampler in Table 4 is computed at the variances of the rows, and for a row with other widths the computation must be run again. For Glaze's Lemma R we accept the figures as stated there, and [Lean](../lean/Pingo/Scores/Statement/Twist.lean "coupling, rareVoid, printedHolds") proves the portion that Lemma 8 invokes.

## 8. Credit

Writing $`4x + 1`$ as three squares is Groth's technique (2005, reported in [Couteau, Peters, Pointcheval](https://eprint.iacr.org/2016/128), section 7.1), and the product $`4(x - a)(b - x) + 1`$ in (R3) and (R4) is the range proof given in section 7.2 of the same paper. We take the short masked values that protect against a wrap from [Couteau et al., 2021](https://eprint.iacr.org/2021/540). Four squares for a value that is not negative, as in (R3), are [Lipmaa's](../references.md#lipmaa03). The root with a short rest is due to Boudot, who bounds the rest by the proof of Chan, Frankel and Tsiounis (1998, reported in Boudot's section 1.2.3): the length of a masked value bounds the value up to a factor, as it does for $`z`$ in (R9). Scan uses the classical walk for sums of two squares, and the walk's downward scan from the integer root appears in section 5.2 of [Pollack and Schorn](https://doi.org/10.1090/mcom/3349), who continue it until they reach a prime. The direction is Sibuya's. From Glaze come the nonce, its rounding and the form of Lemma F, and Glaze builds these on [Peikert, 2010](../references.md#peikert10) and [Prest, 2017](../references.md#prest17). A rejection loop whose rate involves no secret is the idea behind the isochronous sampler of [Howe et al., 2020](https://eprint.iacr.org/2019/1411). In signal processing, the sum of two uniform values is known as triangular dither [[Wannamaker et al., 2000](https://doi.org/10.1109/78.823976)]; here it enters a Rényi bound, with a second draw at the ends.
