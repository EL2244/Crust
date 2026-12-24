# Glaze with a pooled pick: specification

For [Glaze with a pooled pick](../ideas/test-hidden/glaze-pooled-pick.md), this file specifies the dealer and the signer in bytes and integers: the parameter rows, keys and their check, the draws, the layout of a ready pool, the rule that picks the challenges, signing in the plain and the fast form, and the duties of the caller. [The engine](glaze-pooled-engine.md) and [the batch proof](glaze-pooled-proof.md) specify how a pool and its MACs are built out of these. [The proof of the pick](../proofs/glaze-pooled-pick.md) works with the same definitions, and its games are a sketch. [A program](reference/glaze_pooled.py) forms the rows, Design and the forms F from this text.

## 1. Conventions

"Section G6" is section 6 of [Glaze's specification](glaze.md), "C4" section 4 of [the centred row](glaze-centred.md), and "J7" section 7 of [the joined form](glaze-joined.md). Their conventions hold. H_name is the hash under the label glaze-pooled/name, on parts with their lengths, and digests have 64 bytes. A comma separates parts. Values that a line joins by "and" or "all" form one part with no lengths: ctx (70 bytes), search and spare (8), nonce and round (5), all commitments in the order of the set, and the seed of the lock (27). In a hash or a message a party takes 2 bytes, a nonce, a search or a spare 4, and a set 4, with bit $`i`$ for party $`i`$.

The prime is $`P = 524{,}243 \cdot 2^{53} + 1`$. An element takes 9 bytes, and a value of $`P`$ or more is refused. Fp reads 9 bytes of a stream and reads again at $`P`$ or above. The extension is $`\mathbb{F}_P[z]/(z^2 - 3)`$, and an element $`a + bz`$ is written and drawn as $`a`$, $`b`$. A value $`[x]`$ is a share of $`x`$ in $`\mathbb{F}_P`$ with a share of $`\Delta x`$ in the extension. For a public $`c`$, the first member of the set holds $`c`$ as its share of $`[c]`$, the others hold 0, and member $`i`$ holds $`c\Delta_i`$. A value $`\langle x\rangle`$ has no MAC. Put U = (P - 1) / 2^16, unit = U / 2, G = (P - 1) / 2^7 and E = (P - 1) / 2^49.

## 2. Rows

All rows of Glaze with a pooled pick have $`T`$ signers, cells of 11 bits, dev0 = 45,000 and $`n_0 = 14`$ (15 at 17 of 25 on ML-DSA-65). Table 1 lists the rows of the plain form, which are fitted by [a script](../code/calc/variants/pooled_pick_rows.py). The certification of their envelopes is described under Table 3.

| row | format, key widths | $`T`$ of $`N`$ | dev1 | dev2 | reserve | mean | $`K`$ | $`R`$ | a0 | a1 | a2 | alpha | A4 |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| 1 | 65, (7.2, 1.475) | 5 of 7 | 110,000 | 24,000 | 186 | 13,428 | 16 | 26 | 1,069,938 | 1,066,447 | 535,604 | 47,477 | 147 |
| 2 | 65, (7.2, 1.475) | 7 of 10 | 115,000 | 25,000 | 238 | 19,732 | 16 | 33 | 1,071,115 | 1,066,495 | 541,430 | 39,943 | 137 |
| 3 | 87, (1.0, 0.663) | 5 of 7 | 90,000 | 21,000 | 350 | 5,570 | 8 | 13 | 1,068,196 | 1,066,432 | 533,996 | 52,799 | 265 |
| 4 | 87, (1.0, 0.663) | 7 of 10 | 95,000 | 21,000 | 350 | 5,570 | 8 | 14 | 1,068,337 | 1,066,434 | 534,561 | 50,287 | 258 |
| 5 | 87, (1.0, 0.663) | 17 of 25 | 105,000 | 24,000 | 444 | 11,421 | 32 | 68 | 1,076,791 | 1,067,150 | 554,421 | 33,436 | 80 |
| 6 | 65, (7.2, 1.475) | 13 of 19 | 125,000 | 27,000 | 373 | 39,974 | 64 | 183 | 1,104,677 | 1,070,314 | 636,294 | 21,180 | 47 |
| 7 | 65, (7.2, 1.475) | 17 of 25 | 132,500 | 28,500 | 434 | 51,464 | 128 | 563 | 1,219,120 | 1,104,353 | 860,088 | 15,262 | 25 |

**Table 1.** The reserve is $`\omega^2`$ in units of $`10^{-4}`$, the mean is $`\bar{m}`$ in steps of $`2^{-27}`$, a0 to a2 are in units of $`2^{-20}`$ and alpha in $`2^{-15}`$. Keys take the variances of [Glaze's Table 3a](../proofs/glaze.md#theorem) in units of the squares of the widths.

```text
Follow(row), in exact integers;   LN2W as in J2;   circle(m, s) = (m P 2^(s+1) // LN2W + 1) >> 1
 A0 = (a0 (P - 1) // 4R) >> 20;   A1 = (a1 (P - 1) // 4R) >> 32;   A2 = (a2 (P - 1) // 4R) >> 47
 V0 = tau T mean;   S0 = (T + 2) unit;   Cx = 25987052716151763;   Cv = 396530955752;   Cz = circle(3, 123)
 St = (P 2^176 // LN2W) 2^28 // Cx;   C0 = (n0 P + 32) // 64 - circle(9 T, 93);   cell and the three variances are those of G3 and C2
Power(y):  y1 = 64 y // P;   f = (64 y - y1 P) 2^96 // P;   x = ms(f, LN2W, 126);   t_0 = 2^96,  t_i = ms(t_(i-1), x, 96) / i for i < 30
           M = ((sum of the t_i - 2^16) (P - 1) // (4R 2^96)) >> (40 + n0)
record (168 bytes) = number, format, both widths in thousandths, T, N, 11, dev1, dev2, dev0, reserve, mean, K, R, n0, a0, a1, a2, alpha, A4, L;   8 bytes each;   L = 0
```

On the scale of the line $`R`$ is $`(P - 1)/4`$, and on the circle of the score $`64\ln 2`$ is $`P`$. A step $`\delta`$ of a latent is Cx residues, which is $`2^{-12}`$ nat within a factor $`1 \pm 2^{-41}`$, a step of $`\Gamma`$ is $`\delta^2/8`$, and St is $`2^{-12}/\delta`$ at 96 bits.

## 3. Keys

The deal, shares, rests, pair keys, own keys and $`\mathbf{u}_0`$ are those of J3 ([keys.rs](../code/glaze/joined/src/keys.rs)), with its tests on sums, keys and lengths and the tests of J4 on $`\mathbf{t}_0`$ and $`\mathbf{u}_0`$. In the test on lengths v is 1,660 at 5 of 7. For sq = 256 (w D)^2 v // 10^9, dealer and load refuse a rest with a polynomial of squared length under sq // 4 or a part of $`j`$ polynomials under j (sq // 2). The dealer makes the file of C6 itself, from $`\mathbf{A}`$ and coins that, like its choice of further calls of Make, read nothing else of the deal. No later step tests a file, and a poor one ends its row for the life of the key. So the dealer tests it by the aims (T1) to (T3) of C6 before it forms g, and makes another file at a miss. The sentences of C6 on other makers, on a lost file, on Rate and on Install do not hold here. Up to the hand-out, $`\rho`$, the bases, the lists of offered vectors and the files show to nobody but the deal and go to no disk, and the public key shows only after the files of all listed rows are fixed. The time of Make depends on $`\rho`$, so this run does not keep the rule on timing in G11. Where this time shows, as it does in the time of step 1 of the reservation, a deal that is dropped in step 2 of the reservation counts among the deals whose bounds add up in G11, and not only by a guess of its seed. The digest of each entry reads the file, so Make runs on the dealer's machine and ends before the reservation, and the first time of G11 leaves room for it. Make gets $`\rho`$, the list of rows and coins of its own alone, and for this run the line of [Glaze's Table D](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator) that keeps $`\rho`$ from a maker until the hand-out does not hold. A call of Make can give up (C6). A deal that lacks the file of a listed row at the first time is dropped then, and not earlier for this reason, and it always counts among these deals. Only after such a drop may a new deal follow for want of a file, which C6 otherwise bars. An entry holds a party, a set, the party's share (centred modulo 2^20 - 3), its rest, a scale D and the pair keys, as the program below writes it. Design forms from a rest and D the values $`\Gamma_t`$ and $`\kappa_t`$ that the pool reads. The dealer runs Flat, the cap on $`\mathbf{t}_0`$, and runs Design for each listed set and row. It reads all verdicts, and no entry leaves before all have passed. A party runs Design again at each load, in time that reads no secret. Load tests lengths, set and scale, then d1, then the sizes of share and rest and its own keys. It then runs Design and refuses, in one test, unless both verdicts hold and d2 agrees, which shows nothing on an entry from the dealer. For the stop of C3, d1 is the digest and this test is the check.

```text
 C(j, t) = 2^40 times 2 cos(pi (2j + 1) t / 256), rounded;   At(a, j) = the sum of a_t C(j, t) over t = 1..127, for the roots j < 128
 Back(v, t) = (the sum of v_j C(j, t) over j, plus 2^71) >> 72;   m = mean 2^24
Flat:    e = the sum of t0_r t0_r* over rows 1..k-1;   At(e, j) <= 2^41 e_0 for all j
Design(rest), for entries below 2^21:  x_t = down(the sum over the three parts of C3 of mul_div(a_t, den 2^96, top D^2), 45), with a the sum of p p* over the part
   cover = ceil(10^4 2^40 / (10^4 - reserve));   floor = max(ceil(25,600 2^27 / reserve), ceil(31 m / 1000))
   target_j = max((x_0 + (At(x, j) >> 40)) cover >> 40, floor) + 2^10;   goal = 128 (m - 82 2^24);   verdict mean: the target_j sum to goal or less
   level = the largest value below 2^42 at which the max(target_j, level) sum to goal or less
   Gamma_0 = mean;   Gamma_t = Back(max(target, level), t);   made_j = m + (At(Gamma, j) >> 16);   kappa_t = Back(isqrt(made 2^53), t) for t = 0..127
   verdict caps: target_j <= made_j <= 54 m // 10 - 2^10 for all j, and the clauses on the key of the batch proof hold for Gamma and kappa
entry = party, set, share (centred modulo 2^20 - 3), rest, scale D, pair keys;   digest = d1, d2 (32 bytes each);   name = H_entry-name(digest), which never leaves the party
   d1 = H_entry(g, the version 1 and the party (1 byte each, two parts), set, D (8), as one part share and rest at 8 bytes and the keys of the set);   d2 = H_design(d1, Gamma_t and kappa_t for each t, at 8 bytes)
```

Rounded coefficients move a value by under 81 steps, since each errs by half a step against $`2\cos(\pi(2j + 1)t/256)`$ and $`\sum_{t=1}^{127}\lvert\cos(\pi(2j + 1)t/256)\rvert = 80.99`$ at each root, and the margin of 82 covers this. The room of $`2^{10}`$ covers all roundings and the step $`\delta`$, which sum to under 210: under 82 from the rounded $`x_t`$ by the same sum, 50 from the rounded cosines in each of the two uses of At, as no coefficient passes the mean, 5 from $`\delta`$, and the floors, with cover adding under 5% to the terms in $`x`$. The least target keeps $`\omega\kappa \ge 1.6\delta`$, and the clauses hold the cap on the deviation of $`\Gamma`$. The rounded root, in steps of $`2^{-28}`$, lies within $`1/2 + 2^{-14}`$ steps of the root and serves the batch proof only. The values of a rest that fails are not read.

The name of a group is g = H_group(pk, record, bd, t0, u0), with the digest bd of the file and all coefficients at 8 bytes (none if the key has no $`\mathbf{u}_0`$). Matrix, $`\mathbf{t}_1`$ and tr are formed from pk. A list holds rows of this file only, of one format, width, $`T`$ and $`N`$, and dealer and holders test this in place of (L1) and (L2) of C3. An entry exists only for a set and row on the dealer's list, and a party joins no pool and takes none but on the g, set and row of a loaded entry. Neither the name g nor a digest holds the numbers of Follow, Power and Forms, which set the joint test. So dealer and parties run only builds whose numbers are those of this file at every row, and a party on a build with other numbers counts as corrupt. A change of the rule, of a cap or of Design takes new row numbers. A change of a test of Load, Design among them, of the form of an entry or of a number of Follow raises the version in d1, so that an older entry fails on its lengths or at d1 and no stop is written. Such a key signs only on a build of its version, or is dealt again. A build with a false Design under the same version confirms its own failure, so it can end the key at a party for good.

**Draws in the pool.** A normal value is that of G6 on 192 bits, whose top 44 bits a shifted index fixes ([the batch proof](glaze-pooled-proof.md#3-draws)), with a tail of $`2^{-100}`$ or more. The latent $`\mathbf{u}`$ is $`2^{12}\kappa'\mathbf{g}`$, rounded to the nearest integers. Load forms the inputs from the $`\Gamma`$ of Design, with 96 bits after the point and two of Newton's steps from a start in fixed point: $`r = (2^{-27}\Gamma)^{-1/2}`$, $`\kappa' = 2^{-27}\Gamma r`$, $`\kappa^{-1} = r`$ St and $`\varphi = \kappa^{-2}/(1 + \sqrt{1 - \Gamma_{\rm x}\kappa^{-2}})`$. Here $`\Gamma_{\rm x}`$ is the sum over the three parts in Design before down, at 96 bits. Each start must lie within a relative $`2^{-21}`$ of its exact value at each root, and no test sees a poorer one. Load forms $`\kappa'`$, $`\kappa^{-1}`$ and $`\varphi`$ a second time, from the rest, D and $`\Gamma`$ that it keeps, and refuses as at the check if a bit differs. This test shows a passing fault in one forming, but no fault that both formings repeat, that strikes a value which both read or that comes after the test. It never acts on a sound machine. Under a fault that can be aimed its verdict shows a bit of these values or of the rest, and no count caps the loads. The run that confirms a failure forms the numbers of the row anew, since a passing fault there can fail each load that reads them, and the host keeps the numbers that it formed for this run. If this run passes, the party drops the older numbers with the loaded keys, sessions, runs of steps 2 to 5, signers and pools that read them, and loads its other entries of this row again. Other faults in these numbers pass Load and bend each later nonce. Latent and nonce read $`\kappa'`$, $`\kappa^{-1}`$ and $`\varphi`$. Their last bits may differ between builds, which no other party sees. The dither is drawn at the deviation Cz as [the batch proof](glaze-pooled-proof.md#3-draws) says. The nonce is that of steps 4 to 7 of G6 on $`\mathbf{g}`$, with the three variances and the second draw of C3 and the cell of section 2. The hedge is H_hedge(own key, g, party, step (1 byte), request, bytes), cut to 32 bytes.

## 4. A ready pool

A ready pool has an identifier id and a last view, and names g, the row, the party, the set and the party's entry. It lives in memory, and no process that holds one is copied or restored, since one repeated round of a check gives away $`\Delta`$ ([the proof](../proofs/glaze-pooled-pick.md#rules-on-kits)). It holds $`\Delta_i`$, the sums $`[\Gamma_1], \dots, [\Gamma_{127}]`$ over the set, their 8,128 products $`[\Gamma_i\Gamma_j]`$ for $`i \le j`$, the party's own $`\mathbf{g}`$ for each nonce, and the groups of Table 2. A bit $`b_i`$ or $`\beta`$ is uniform, $`s`$ is a fresh uniform value at each use, and low(e) is the sum of one input of each party in $`[0, e)`$.

| Group | Holds |
|-|-|
| front $`n`$ | $`[\mathbf{u}]`$ and $`[\zeta]`$, summed over the set; $`[r], [r^2], [r'], [r'^2]`$ for each $`k`$; the point $`[u]`$ = unit (15 bits) + low(unit); a step with a cover for one value |
| search | $`\log_2K`$ steps, each with a cover of its own, for two values at the first step and for one value at the others; guard, exp, fraction and exact; two covers for one value each; the release |
| spare | a step with a cover for one value |
| step | $`[\rho]`$ = U hi + (U / 16) (4 bits) + low(U / 16); [hi], of 16 bits; $`[b_{15}]`$; $`[t_1]`$, $`t_1 = s^23^\beta`$, and $`[t_1b_0], \dots, [t_1b_7]`$; $`[t_2]`$, $`t_2 = s^23^{b_{15}}`$, $`[t_2b_8], \dots, [t_2b_{14}]`$ and $`[t_2\beta]`$ |
| cover | $`\langle\phi_j\rangle`$ for $`j \lt 4`$; for each value $`\langle\hat\Delta_j\rangle`$ and $`\langle\sum_j\hat\Delta_j\phi_j\rangle`$ |
| guard | the mask G (7 bits) + low(G); $`[t]`$, $`t = s^23^{b_6}`$, and $`[tb_0], \dots, [tb_5]`$ |
| exp | for 13 bits $`j`$: $`[m]`$, $`m`$ = (j P + 2^12) >> 13; $`[Z]`$, $`Z = \mathsf{T}[j \bmod 128]\,2^{-\lfloor j/128\rfloor}`$; $`[Zb_{12}]`$ |
| fraction | $`[2f]`$ = 524,243 (37 bits) + low(524,243) |
| exact | the mask E (49 bits) + 524,243 (4 bits) + low(524,243); for the digits $`d = 0, \dots, 6`$ of 8, 7, 7, 7, 7, 7 and 5 bits: $`[t_d]`$, $`t_d = s^23^{\beta_d}`$ (times $`3^{b_{48}}`$ at $`d = 6`$), its products with the bits of the digit, and $`[t_d\beta_{d-1}]`$; $`[\beta_6]`$ |
| release | $`\langle\phi''_j\rangle`$ for $`j \lt 4`$; at each point $`a = 1, \dots, T + 3`$ three keys and their products with $`\sum_j\phi''_ja^j`$ |

**Table 2.** The table $`\mathsf{T}`$ is that of [its script](../code/calc/variants/pooled_pick_exp_table.py). A power of 3 may be read modulo squares.

## 5. Forms

Row $`\tau`$ of [the table for this prime](../code/calc/variants/pooled_pick_tables.py) gives F(tau) = w + sum w_i b_i on seven bits. With a carry added, it is a nonzero square if $`b \gt \tau`$, or $`b = \tau`$ and the carry is 1, and a non-square otherwise. On eight bits, F8(tau) is the constant 3 at $`\tau = 255`$. Otherwise it is row t >> 1 for t = tau + 1, on bits 1 to 7, plus bit 0 if t is odd and plus 1 if t is even. A multiplier times a form is the same sum over its products. After a test $`y`$, the product of $`t`$ with the carry is $`[t] - [t\beta]`$ if $`y`$ is a square and $`[t\beta]`$ if not.

## 6. The fast form

Rows 11 to 17 take the classes, deviations, reserve, mean and $`K`$ of rows 1 to 7. They use the steps of [Fewer rounds](../proofs/glaze-pooled-pick.md#fewer-rounds) with the coarse first test and the missing verdict of [the levers](../proofs/glaze-pooled-levers.md), whose Lemmas A and B carry the resulting gap into the bounds. [The games of the proof](../proofs/glaze-pooled-pick.md#theorem) are a sketch, with constants taken on the rows of its Table 2a, so no theorem names rows 1 to 7 or 11 to 17. The radices of the search are 8 for $`K = 8`$, (4, 4) for 16, (6, 6) for 32, (8, 8) for 64 and (5, 5, 6) for 128.

In both forms the line is read on the $`K`$ challenges $`c_1, \dots, c_K`$ that the rule of section 7 keeps, with $`u_i`$ the coefficients of $`c_kc_k^*`$ and the values of Follow:

```text
line:     P_k = A0 + A1 x_k + A2 (8 x_k^2 - v_k) + A4 (L_k^2 - alpha^2 x_k^2 - 6 v_k^2);   S_i = S0 + P_1 + ... + P_i
          x_k = -<c_k, u>;   v_k = V0 + 2 sum_i u_i Gamma_i;   L_k = 8 x_k^2 - 3 v_k + alpha x_k
```

| row | $`R`$ | a0 | a1 | a2 | alpha | A4 |
|-|-|-|-|-|-|-|
| 11 | 27 | 1,070,069 | 1,066,425 | 535,628 | 47,245 | 142 |
| 12 | 33 | 1,071,115 | 1,066,495 | 541,430 | 39,943 | 137 |
| 13 | 13 | 1,068,196 | 1,066,432 | 533,996 | 52,799 | 265 |
| 14 | 14 | 1,068,337 | 1,066,434 | 534,561 | 50,287 | 258 |
| 15 | 69 | 1,076,920 | 1,067,019 | 554,654 | 33,253 | 79 |
| 16 | 185 | 1,104,941 | 1,073,683 | 633,747 | 22,202 | 46 |
| 17 | 563 | 1,220,676 | 1,058,735 | 870,106 | 11,044 | 26 |

**Table 3.** The columns that differ, fitted by [the same script](../code/calc/variants/pooled_pick_rows.py) as Table 1. The line leaves room for a gap of 538 units. Each $`P_k`$ is 23 units or more on all scores, and $`S_K`$ is over 3,000 units, where Lemma B asks 246.<sup>[computed](../code/calc/variants/pooled_pick_certified.py)</sup> The envelopes of Tables 1 and 3 differ from those of Table 2a of the proof. They pass the same certificate, each at its own $`v = T\tau\,\mathrm{mean}/2^{27}`$ and $`R`$, up to the score at which the excess of the weights of $`K`$ challenges over their value at this score has a mean of $`2^{-74}R`$ for normal scores with 1% more variance than $`v_k`$. Table 2a sets this score on a shorter line. At the $`v`$ and $`K`$ of these rows, that places it up to 19 steps of $`2^{-12}`$ higher, where rows 7, 16 and 17 fail.<sup>[computed](../code/calc/variants/pooled_pick_certified.py)</sup>

| Group | Holds |
|-|-|
| travel | $`\langle\phi^\circ\rangle`$ in the extension, two keys $`\langle\hat\Delta^\circ_j\rangle`$, $`\langle\sum_j\hat\Delta^\circ_j\phi^\circ_j\rangle`$ and $`\langle\sum_j\hat\Delta^\circ_j\Delta_j\rangle`$ |
| front | in place of the step: $`[\rho]`$ = 256 U (8 bits) + 16 U (4 bits) + low(16 U); $`[t]`$, $`t = s^23^{b_7}`$, and $`[tb_0], \dots, [tb_6]`$; a cover for one value; a travel |
| search | for a level of radix $`b`$: $`b - 1`$ steps with no cover, a travel and keys for each, a travel and keys but no step for boundary 0 in the last level, and keys for the guard in the first, all keys on one $`\phi`$; no cover for a verdict |
| spare | a step with no cover |
| exact | six digits of 8 bits under bit 48; multipliers with secret bits for the tests g0, e1, g1, e2, g2, g3, e4, g4, e5, g5, e3, each with its products with the bits of its digit; multipliers for low, high, all and last (times $`3^{b_{48}}`$), each with its products with the secret bits of the tests that it reads; the secret bit of last |

**Table 4.** What changes in Table 2.

The exact round opens a masked sum, and h = sum // E. The eleven tests of Table 4 run in its order. g<i>i</i> and e<i>i</i> take as tau the bits $`8i`$ to $`8i + 7`$ of h. A g test uses F8(tau). An e test uses the form for $`b \ge \tau`$, which is row tau >> 1 of section 5 on bits 1 to 7, plus bit 0 if tau is odd and plus 1 if it is even. Then come low, high and all, then last, each on its multiplier of Table 4. A bit is 1 − β after a square and β after a non-square. Let β be the secret bit of last. Then $`[b]`$ is 1 − [β] if bit 48 of h is 1 just where the test last is a square, and [β] otherwise. The bits join as follows.

```text
joins:   low = 20919 + g0 + e1 + 2 g1 + 3 e2 + 5 g2;   high the same on g3, e4, g4, e5, g5;   all = 11 + e3 + e4 + e5;   last = 5 + low + all + 2 high
         a bit is 1 - beta after a square and beta after a non-square;   [b] as in exact (section 8), on the secret bit of last
refuse:  0 on each test, and P - 1 on each masked sum (of the coarse first test, of each step of a level, of the guard and of exact)
```

## 7. The rule

The rule reads $`\mu`$ and the opened sum of cells, and gives the $`K`$ kept challenges. Steps 1 to 4 are those of SteerJ (J4) with $`b = 0, \dots, 7`$, on the file that g names. The stop of J4 on x[0][0] does not apply.

```text
 5  near = the ceil(log2 12K) places of largest |lo| on rows 1..k-1, in falling order of |lo|, the lower place first at a tie
 6  for choice = 0..12K-1:  w1, ctilde and c as in J4;   u_i = coefficient i of c c*;   skip unless 20,000 (u_1^2 + ... + u_127^2) <= (105 tau)^2
        score as in J4, over rows 1..k-1
 7  in rising order of (score, choice), keep the first K with 2^14 tau + 2 sum_i u_i cos(j, i) <= 2^14 6 tau - 2^12 for all j < 128,
        where cos(j, i) = round(2^14 cos(pi (2j + 1) i / 256));   with fewer than K the nonce is void
 8  c_1..c_K are the kept challenges in rising order of choice
```

## 8. Signing

Numbers in brackets are the steps of [the proof](../proofs/glaze-pooled-pick.md#protocol). The digest at Reveal, the modulus of responses and the pool's identifier follow the joined form ([Lemmas A6, A8 and A10](../proofs/glaze-joined.md)).

**The take of a pool.** A signer takes a ready pool only if the pool passes these tests.

- It names the signer's party, set, key, row and entry, and it has the layout of the row.
- Its id differs from those of all pools taken since the load.
- It holds no blank kit: the party's $`\mathbf{g}`$ is all zero for no nonce, and its shares are all zero in no list of row 41 of [Table B of the proof](../proofs/glaze-pooled-pick.md#inputs). The test reads shares of values and not of MACs. No other list is tested, so the test reads no exp kit, latent, dither, point or $`\Gamma`$.
- It holds at most six masks per nonce (ten in the fast form), with one for each step, coarse test, guard, exp and exact kit.

A signer holds one pool at a time. A take ends the pool before it with all its nonces. A refused take ends and wipes the pool that it refuses, and leaves the pool before it and the list of ids as they were. Another ready pool may wait in memory until its take.

**Requests.** A nonce passes through the states fresh, committed, live and ended, and never goes back. A search or a spare is free, held by a nonce, or spent. A request begins with a *head* of 13 bytes: 8 bytes of id, the nonce and the round, which is 0 at Commit, 1 at Reveal, and counts up from 2. These are refused and change nothing:

- a request with another head or length, for a nonce in another state, or with a value of $`P`$ or more;
- a call on bytes that are all zero;
- a Reveal with no approval for this key and set;
- a Reveal whose drop names its own nonce or a number past the last nonce, other than ffffffff, or whose search or spare lies past the last.

A Reveal whose search or spare is not free after the drop is refused too, and then the drop alone has effect. Each later failure ends the nonce. Put ctx = id, party, nonce. The party forms mu itself, from its own tr and the approved message under the empty context, as in step 7 of G9.

```text
Commit [6]:  D = H_commit(ctx, hedge(2, ctx, bytes));   seed = 32 bytes of D;   the nonce and its cells from D
             send H_pad-commit(ctx, seed) and the cells plus 2 bytes each of H_cell-pad(ctx, seed), mod 2^11, at 11 bits
coordinator: sum = the sum of the padded cells;   bound = H_bound(all commitments, sum)
Reveal(bound, search, spare, drop) [7]:  the application approved (g, set, M);   end the nonce drop, unless it is ffffffff
             search and spare are free;   all lower free numbers are spent;   both are held
             view = content = H_content(id, last view, nonce, set, mu, bound, search and spare);   send seed
each later round:  view = H_view(view, the request with its head);   each reported sum o of a value [x] adds the error (share of Delta x) - o Delta_i to the nonce's list
             shares go out plus or minus Fp of H_pad(pair key, id, nonce and the number of the next round, view), plus toward the higher number
Scores(sum, seeds) [8, 9]:  the seeds give the commitments, and these and sum give bound;   the own seed stands at the own place;   the rule gives c_1..c_K
             [x_k] = -<c_k, [u]>;   [v_k] = V0 + 2 sum_i u_i [Gamma_i]
Check(phi, label):  for each error e in the order of opening, elements a and then b of the extension from H_label(view);
             the coordinates of the shares of sum a e and then of sum b e, less phi
```

| Round | On the reported sums | The parties open | Count |
|-|-|-|-|
| scores | | $`x_k - r_k`$ | $`K`$ |
| squares | $`[x_k^2]`$ follows | $`L_k - r'_k`$, with $`L_k = 8x_k^2 - 3v_k + \mathrm{alpha}\,x_k`$ | $`K`$ |
| masked [10 a] | $`S_i`$ as below | $`2(u - S_i) + \rho`$; beside the first halving also $`u - S_K - 3(P - 1)/16`$ + mask | 1 or 2 |
| first [b] | refuse $`P - 1`$; h = sum // U, and h' = sum // G | $`t_1`$ F8(h mod 256) | 1 |
| check [c] | refuse 0 | Check($`\phi`$, weights) | 4 |
| second [d] | | $`t_2`$(F(h >> 8 mod 128) + carry) + cover, and $`t`$ F(h' mod 64) + cover | 1 or 2 |
| before [11] | refuse 0; verdicts and the next boundary as below | Check($`\phi`$, weights) | 4 |
| exp | | Cx $`x_k`$ − Cv $`v_k`$ + $`\zeta`$ + C0 + $`m`$ + cover | 1 |
| exact [12] | (y1, M) = Power(sum) | $`2\hat{W} - \mathsf{U}\hat{D} - 2f - (P - 1)/2^{50}`$ + mask | 1 |
| digit 0 to 6 | refuse $`P - 1`$, then 0; h = sum // E | $`t_0`$ F8(digit 0 of h), then $`t_d`$(F(digit $`d`$) + carry) | 1 each |
| checks [13] | refuse 0; $`[b]`$ follows | Check($`\phi`$, weights), then with the error of $`b - 1`$ added, Check($`\phi''`$, release-weights) | 8 |
| verdict [14] | | $`b`$ + cover | 1 |
| answer [15] | end unless the sum is 1 | the response, then $`3T`$ covered values | |

**Table 5.** The rounds from step 9 on. A cover is $`\langle\sum_j\hat\Delta_j\phi_j\rangle + \sum_j o_j\langle\hat\Delta_j\rangle`$ for the reported check $`o`$. Each Check($`\phi`$, weights) takes the $`\phi`$ of a cover of its own: that of its step, the first of the two further covers of the search at before, and the second at checks. The values that wait for a check take the keys of its cover in their order, each its own. The sums of checks and the sum of $`b`$ in the round verdict add no error. Every other sum that is reported in these rounds adds its error, also if the value went out under a cover.

```text
line:     [P_k] and [S_i] by the line of section 6, on the shared values
          v_k^2 = 2 V0 v_k - V0^2 + 4 sum_(i,j) u_i u_j [Gamma_i Gamma_j];   a party sums the u_i u_j over k <= i, and only at tested boundaries
verdict:  above if bit 15 of h is 1 just where y_2 is a square;   the guard fails if bit 6 of h' is 1 just where its test is a square, and a failed guard ends the nonce
search:   boundary K on the front's step:  above ends the nonce (high);   then low = 1, high = K, and step n of the search tests (low + high) // 2:
          above sets low past it, and else high to it;   at low = high, k = low;   if no step said above, the spare tests boundary 0, and not above ends the nonce (low)
          search and spare are marked spent before the first message that reads them is formed
exact:    W^ = M 2^y1 ([Z] + (2^64 - 1) [Z b_12] if y1 < 32, else [Z]);   D^ = h0 - [hi] + (2^16 [b_15] if bit 15 of h0 is 0), for the step that tested boundary k - 1 and h0 = sum // U of that step
          [b] = 1 - [beta_6] if bit 48 of h is 1 just where the last test is a square, else [beta_6]
answer:   seed = three Fp of H_seed(ctx, hedge(3, view, bytes));   the response of J7 with the masks H_mask(pair key, view), plus one more such mask from H_lock(ctx, seed)
          sigma_(a,s) = product_(a,s) + o(a) key_(a,s), with o(a) = sum_j o_j a^j on the report of the second check
          value (i, s) = sum_a sigma_(a,s) / (64 + i - a), plus seed_s at the own place i, by place i = 0..T-1 and then by s, under pads like all shares
Combine:  the sums of these values are the seeds;   take off their masks;   then as in J7, on c_k and its w1
```

**The end of a nonce.** A nonce ends at the answer, when the rule makes it void, at each end above, at a drop and at a withdrawn approval. Commit wipes the $`\mathbf{g}`$ that it read, Reveal wipes the lower searches and spares that it spends, and Commit and the answer wipe their hedges, streams and copies of the bytes. The act that ends a nonce wipes its $`\mathbf{g}`$ if unread, its vector, its seeds, all shares and errors that were formed for it, its front and the groups that it spent. Groups that it only held are free again. The coordinator need not report the sums that end a nonce: it names the nonce as drop in the next Reveal.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Commit | 13 | $`64 + 352k`$ |
| Reveal | 89 | 32 |
| scores | $`13 + 352k + 32T`$ | $`9K`$ |
| later rounds | 13 + 9 for each sum | 9 for each value |
| answer | 22, or 49 in the fast form | $`640\ell + 27T`$ |

**Table 6.** Lengths in bytes, with $`k`$ the rows of $`\mathbf{A}`$.

**Nonces side by side,** in both forms. A message may join requests for several nonces, each after its length in two bytes, and so may a reply. A request of round 255 drops its nonce in any state and has an empty reply. A message that its lengths do not fill is refused whole. Parts are taken in turn, and a refused part has an empty reply too, so that the others keep their places. Each nonce holds a search and a spare of its own.

## 9. Signing in the fast form

Up to the round squares the fast form runs as in section 8. The take, the requests, views, pads, Check and covers, the marking of search and spare as spent before the first message that reads them is formed, $`\hat{W}`$ and $`\hat{D}`$, the answer, Combine and the end of a nonce stay as that section gives them. Table 7 gives the rounds that follow, with the joins and refusals of section 6.

| Round | The parties open | Count |
|-|-|-|
| coarse | $`\mathsf{v} = 2(u - S_K - 538\text{ unit}) + \rho`$; $`\Delta\mathsf{v} - \phi^\circ`$; Check($`\phi`$, weights) | 7 |
| its test | $`t`$ F(h mod 128) + cover + travel, for h = sum // 256 U; high if bit 7 of h is 1 just where the test is a square | 1 |
| level | $`2(u - S_i) + \rho`$ for each of its $`m`$ tests, and the guard's value in the first level | $`m`$ or $`m + 1`$ |
| travel | each $`y_1`$; each $`\Delta y_1 - \phi^\circ`$; Check($`\phi`$, weights) | $`3m + 4`$ |
| tests | each $`y_2`$ + cover + travel, and the guard's test + cover | $`m`$ or $`m + 1`$ |
| before, exp, exact | as in Table 5 | 4, 1, 1 |
| tree | the eleven tests of section 6; then low, high and all; then last | 11, 3, 1 |
| release | with the error of $`b - 1`$ added, Check($`\phi''`$, release-weights) | 4 |
| answer | the response, then $`3T`$ covered values, whatever $`b`$ is; no sum ends the nonce, and o(a) reads the report of release | |

**Table 7.** The rounds after the squares.

For each test of a level, $`y_1`$ and $`y_2`$ are the values of the rounds first and second in Table 5 with no cover, on h = sum // U of its own masked sum. The search starts at low = 1 and high = K only if the coarse test did not say high. A coarse high or a failed guard ends the nonce. A travel on the reports $`x`$ and $`o`$ is $`\langle\sum\hat\Delta^\circ_j\phi^\circ_j\rangle + \sum_jo_j\langle\hat\Delta^\circ_j\rangle - x\langle\sum\hat\Delta^\circ_j\Delta_j\rangle`$. In the rounds coarse and travel only $`\mathsf{v}`$ and each $`y_1`$ add errors, after the check of their round. In the rounds its test and tests all values add theirs, the guard's test too. Values go in the order of the table: all $`y_1`$, then both coordinates for each, then the check. The guard's value is last, after boundary 0. Boundary 0 takes travel and keys number $`b`$ of its level. The guard takes keys number $`b`$, or $`b + 1`$ if the first level is also the last. A refused response lies on the wire under its seed only, so it rests on the wipes of sections 8 and 10.

```text
level:   size = high - low + 1, parts = min(radix, size);   test i = 1..parts-1 is boundary low - 1 + ceil(size i / parts), on step, travel and keys number i of the level
         in the last level, if no test has said above, boundary 0 comes last, on the spare;   a level with no test is skipped
         refuse if a verdict says above after one that says not above, with boundary 0 as the least;   not above at 0 ends the nonce
         low goes past the highest boundary that said above, high goes to the least that did not, and k = low after the last level
```

## 10. What the caller must ensure

Sections G11, C8 and J8 apply, G11 as J8 reads it, together with the rules below. [The proof](../proofs/glaze-pooled-pick.md#rules-and-what-they-guard) says what fails without the rules that it lists.

- A key has one g for each listed row. So a drop, its mark, a stop and the count of starts cover all rows of the public key, and the host names and compares deals by the public key. It refuses a second deal by its public key.
- A key serves no other design, as J8 asks, with no exception here.
- No step counts the proof's caps on use, so the caller keeps under them: $`2^{68}`$ nonces of pools whose toss has begun, dropped pools too, $`2^{64}`$ answered nonces (in the fast form refused answers too), and $`2^{64}`$ runs of the engine, one for each honest party and session, failed ones too.
- The dealer takes no file from anyone else, and a party refuses any file but the one that g names. The aims (T1) to (T3) read neither $`\mathbf{v}_0`$ nor the bytes of Y, so a fault there passes them and can still end the row.
- A party loads only the rest that was checked. No test ties a rest to its share, so the deal must give each member its own.
- Entries are stored under a tag with a secret key, which each load tests first, and the host stores an entry before its first load. A load wipes the copy of the entry that it is given, also when it refuses.
- Each host stores the file of each row beside the entries, since no other file loads and Make does not give the same bytes again. The dealer writes the files in the act in which G11 has it write the description, keeps them as long and, from the hand-out on, sends them as often as asked, also after the second time.
- A host stores an entry also if the file of its row has not come, so g comes with the entry, under its tag. A false dealer can copy the g of another key, so until a file gives this g it serves the test of the file alone. The host stores a file only if the file gives the g of an entry that it has taken, on the public key, row, $`\mathbf{t}_0`$ and $`\mathbf{u}_0`$ of this entry, since each string of 619,072 bytes decodes. It confirms the entry, also at a repeat, only once this file is stored durably. Files count with the entries in the host's bound for a dealer (G11), in the room that it keeps and where a deal is fitted to this bound.
- A withdrawal takes each approval of its message under the key, for all rows and sets, out of the host's record and ends all nonces that are bound to this message, in each pool and process under the key. A signer keeps no record of it, so the host looks an approval up in the act of the Reveal that takes it. A withdrawal counts as one act. Since no act can join several processes and no mark carries a withdrawal over a crash, the order of its parts stands in for this: the approvals leave the record first, durably where it lies on disk, and the withdrawal counts only once each process under the key has then ended these nonces. After a crash between the two, other processes can still hold such nonces, so the caller repeats the withdrawal, which ends them also if the record holds no approval. To end any other nonce, the caller passes a request of round 255 itself.
- Calls on one pool run one at a time, so that marking, dropping and sending are one step. The host splits a joined request as section 8 says. The caller wipes the bytes of each call once it returns.
- The coordinator takes one reply of the formed length from each member. It drops the nonce at each report that it refuses or that ends the nonce, and it verifies a signature before the signature leaves.
