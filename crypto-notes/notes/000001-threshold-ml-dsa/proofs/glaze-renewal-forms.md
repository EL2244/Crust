# Pools of squares, tossed proofs and a lasting engine key on a key that moves

This file widens [Theorem R6](glaze-renewal.md#7-the-theorem), the theorem on renewals, to pools of squares, to the tossed proof and to [a lasting engine key](glaze-lasting-pool.md), the form with [commitments by one sample](glaze-lasting-samples.md) included. These forms are also joined to the tied renewal. The groundwork is in sections 2 to 7 of [the renewal](glaze-renewal.md), and readers should go through those sections before this file.

## 1. Model and theorems

R is [the renewal](glaze-renewal.md), and game, premises (B) and (B′), generations, members, certified names and counts are those of its section 7. All rows and births take the mode *ahead*. Theorem A and Lemmas A are those of [the joined form](glaze-joined.md), Lemmas F and C [Glaze's](glaze.md#the-pool-on-the-engine), S those of [pools of squares](glaze-small-pool.md), B of [the tossed proof](glaze-tossed-proof.md), Q with Lemmas 1 to 4 and Theorem 5 of [the lasting pool](glaze-lasting-pool.md), T of [its set-up](glaze-lasting-pool-setup.md), X of [samples](glaze-lasting-samples.md), Y of [the levers](glaze-lasting-levers.md), N of [the anchor](glaze-lasting-anchor.md) and M of [links](glaze-lasting-links.md). A member has $`r \le T - 1`$ places in $`U`$ and $`M = N - r`$ in $`H`$, and $`V`$ has the degree $`r`$, zeros on $`U`$ and $`V(0) = 1`$. In the *padded* reading $`r = T - 1`$ for each member, so $`M = m`$ and $`h \le m`$. Three premises join those of R.

- (E) All members of the line run one kind of engine and, on a lasting engine key, one form of store, with no pool on session keys beside it.
- (C1) $`Q_a`$ counts, over the line, the attempts of pools in which an unexposed place opened its first secret: the secret of Toss in the plain form, and the early secret in the tossed form.
- (C2) $`R_{\rm s} \le 2^{10}`$ bounds the sum, over all certified names of the line, of the most starts of a store at one place under this name. $`n_{\rm st}`$ counts the stores of the line, $`Q_{\rm run}`$ also counts set-ups, anchor runs, joins and links, and $`Q_{\mathsf{L}}`$ and $`Q_{\mathsf{C}}`$ of Lemma M4 count over the line.

The row *caps* of Table 2 in R keeps the bound $`R_{\rm s}`$ and, of the counts in (C1), the attempts of tossed pools. Plain attempts are counted at no step, here as in Glaze. Rationing $`Q_{\mathsf{L}}`$ and $`Q_{\mathsf{C}}`$ is the callers' job, as it is in M.

**Theorem 1 (squares and tosses).** On each such row of section 8 of R, Theorem R6 holds (a) if each pool runs by Tables A and B of S, and (b) for the tossed proof, on either layout, with $`Z' = Z + \max_hG((T_{\rm s} - h)\varepsilon_{\rm deg} + \varepsilon_{\rm pos})`$ for $`Z`$, with $`Q_a((T - 1)\varepsilon_{\rm deg} + \varepsilon_{\rm pos})2^{-90} + Q_a2^{-400}`$ added to $`\varepsilon_{\rm mid}`$, and with $`Q_hQ_{\rm run}2^{-511}`$ added to $`\varepsilon_1`$. The maximum runs over $`T_{\rm s} - T + 1 \le h \le T_{\rm s}`$, or $`h \le m`$ if padded. The bound of (b) also holds for a line whose members take both forms. $`Q_a(Z' - Z)`$ is at most 0.025 nat, but 0.052 on row 436 and 0.104 on row 442.<sup>proof, given Theorems R6, S and B; figures [computed](../code/calc/variants/renewal_rows.py)</sup>

**Theorem 2 (a lasting engine key).** Theorem R6 holds on a lasting engine key in each form of Theorems Q1, Q6, X15 and Y and Corollaries Q7, N6 and N7, the last two on single links, with the added terms of that form, the changes of Theorem 1 (b) where the proof is tossed, $`\eta' = \eta_{\rm T}\eta`$ for $`\eta`$, and

```math
\mathsf{Pair} + \mathsf{Trap} + \varepsilon_{\rm store} + \eta'\big(\varepsilon_{\rm sess} + R_{\rm s}N\,(\mathsf{Eng} + \mathsf{MLWE}_{\rm own}) + n_{\rm st}\mathsf{MLWE}_{\rm last} + (Q_{\rm run} + Q_a)2^{-299}\big)
```

in place of $`\mathsf{Pair} + \mathsf{Trap} + Q_{\rm run}(2^{-130.7} + \eta\,\mathsf{Eng})`$. $`\mathsf{Pair}`$, $`\mathsf{Trap}`$ and $`\mathsf{Eng}`$ are those of Table R2, $`\mathsf{MLWE}_{\rm own}`$ stands on samples only, and Table 1 gives the terms that read $`m`$. In the padded reading they stand as in their files, at the largest $`m`$. On samples the claim is for rows that have a chain of 16 bits or less and meet the conditions of Lemma X10, so for all but 406, 412, 436 and 442.<sup>proof, given the theorems that it names; conditions [computed](../code/calc/variants/renewal_rows.py)</sup>

| Term | in its file | here | at 17 of 25, $`R_{\rm s} = 2^{10}`$ |
|-|-|-|-|
| $`\varepsilon_{\rm col}`$ (Lemmas 1 (c), X7) | $`R_{\rm s}m(T - 1)`$ pairs | $`R_{\rm s}\max_rr(N - r)`$ | 156 for 144, or 0.12 bit |
| $`\varphi`$ (Lemma 1 (d)) | $`m`$, $`T - 1`$ | each of its two terms at its largest over $`(N - r, r)`$ | under 7.2; under 3.6 at $`R_{\rm s} = 1`$, where one name has a store and both terms read its $`r`$ |
| runs, $`\varepsilon_{\rm tie}`$, $`2^{-104}`$ and hops of set-ups (T, X8) | $`R_{\rm s}m`$ | $`R_{\rm s}N`$ | $`\log_2(25/9) \lt 1.5`$ bits |
| pairs with transfers (T2, N8) | $`mN`$ | $`N^2`$ | $`5.05R_{\rm s}N^2Q_h2^{-216} \lt Q_h2^{-194.3}`$ |
| lanes (Theorem 5, X9, N7) | $`Q_hm`$ | $`Q_hN`$ | $`Q_hN2^{-197.3} \lt Q_h2^{-192.6}`$ in the classes A′ to C′ |
| long keys (X1 (b)) | $`\binom{40m}{2}P^{-4}`$ | $`\binom{40N}{2}P^{-4}`$ | under $`2^{-156}`$, inside $`4/Q`$ |
| $`\iota_{\rm X}`$; the factor 1.007 | under 0.005 | the sum over $`H`$, at $`h \le T_{\rm s}`$; $`1.001e^{\iota_{\rm X}}`$ | under 0.008; 1.010 |
| stores beside an anchor (N2) | $`mR_{\rm s}`$ | $`NR_{\rm s}`$, in $`n_{\rm st}`$ and on $`3e^{-98}`$ and $`2^{-82}`$ | 40 starts keep $`n_{\rm st}`$ under $`2^{10}`$ |
| $`\varepsilon_{\rm link}`$ (the terms in Theorem M5) | $`n_{\rm L} \le m(T - 1)q`$; $`mL \le 31mq`$; on single links $`R_{\rm s}`$ for $`q`$ in these two | $`n_{\rm L} \le R_{\rm s}\max_rr(N - r)`$; $`R_{\rm s}N(N - 1)`$ | $`R_{\rm s}N(N - 1)2^{-109} \lt 2^{-89.7}`$ |

**Table 1.** The terms that read the number of honest places.<sup>rows 1, 2 and 7 [computed](../code/calc/variants/renewal_budget.py); the others from the third column</sup>

**Corollary 3 (the tied form).** Under (B″), Theorems 1 and 2 hold for [the tied form](glaze-renewal.md#10-a-tie-beside-any-old-cheaters) on its rows, with the changes of Lemma R7.<sup>proof, given the first claim of Lemma R7</sup>

## 2. Proofs

*One name for each session.* A task holds kid, and sid hashes the task. By Lemma R4 (a) all unexposed places under a certified kid hold one description, salt and key. So a session lies in one member, with one $`U`$, one $`i_0`$, one form, one layout, one set of pair keys and one set of matrices. Each later hash names sid or a digest of its chain, so sessions under two names share no input. A set has $`T`$ members or more and $`r \lt T`$. So $`i_0`$ exists, and one of the $`T - 1`$ signers after a cheater lies in $`H`$.

*Theorem 1.* (a) S replaces Lemma A5 by Lemmas S2 and S3, which read the layout and a chain of 4 to 23 bits, and the rows have 10 to 21. It reads a key through the task, the pair keys and the seed of the matrices. Lemma R4 (b) and (c) give the last two for each name, at the terms of Table R2. Its reading of Lemmas A6 and A7 hides the shares of $`i_0`$ alone, so it holds for each $`h`$.

(b) Table R2 changes Theorem A at the places that [the paragraph on other keys](glaze-tossed-proof.md#4-the-theorem) lists, at the store and the hash of fresh bytes, which the proof of Corollary B6 (a) bears, and in the range of $`h`$. Lemmas B1 to B5 are proved for each $`h`$. Lemma B1 counts $`h`$ secrets for a query, as $`\varepsilon_1`$ does in Table R2. Lemma B4 reads $`x_0`$ and $`G`$ at $`h`$. Lemma B5 (a) takes the honest signer above. With no cheater in the set $`w_{\rm deg} = 0`$, and each release is tied. A release takes its response from the pick loop, which reads the rests through Lemma R1 (b) alone. Roots and first parts read $`\kappa`$, which no message reads after Game 6. So the premise of Lemma R3 holds.

Heavy draws count under $`Z`$, by Lemma B5 (c), so no step asks a bound on $`G`$. The form is a function of the bytes of the description, as in Corollary B6 (b), so kid names it. In Game 8 give each block of a plain member the plain mode, at $`Z_b \le Z'_b`$. By (C1) the product over all blocks is at most $`Z'^{Q_a}`$, and each other term of (b) lies over its plain form. The proof of Corollary B6 (c) joins (a) and (b), and it reads a key through S only. ∎

*Theorem 2.* Follow the proof of Theorem R6 up to Game 2, with its aborts at a certification. A store is made under one kid, on its pair keys and under labels of its own, so it lies in one member. The reductions for stores, samples and sessions run births, Keys and these aborts on real values, and their simulators read no share of the signing key. So it is enough to prove the lemmas on stores and sessions for $`r \le T - 1`$, and to sum over names.

*Shares.* Lemma T (b), with its forms in Lemmas X8 and N2, is the one step that reads $`\lvert U\rvert = T - 1`$. The polynomial $`f`$ of an honest dealer has $`-w`$ at 0 and its points at $`T - 1`$ other places. Hand out $`f + wV`$. It vanishes at 0, equals $`f`$ on $`U`$, and its points at places of $`H`$ are uniform under hidden pair keys, so it is independent of $`w`$. Each value that goes to a place of $`H`$ has a uniform cover, which the game sets to fit. So $`\mathbf{f}_j = V(x_j)\mathbf{v}`$ plus a known vector. The proofs of Lemmas T, X8 and N2 use three properties of $`\mathsf{L}`$: it is 1 at 0, it vanishes on $`U`$, and its degree is under $`T`$, so that weights on $`T`$ points or more rebuild it at 0 and at the point of a joiner, and the dual word sends it to 0. $`V`$ has all three. Each set of $`T`$ dealers, holders or places that vouch meets $`H`$.

*Sessions.* $`\mathcal{F}_{\rm last}`$ hides the draws of $`i_0`$ and calls those of the other honest signers known. Lemmas 1 to 4, Q2 to Q5, X9 to X14, Y1 to Y5 and N3 read $`H`$ as a nonempty set with hidden pair keys, and the key of the store through Lemma T (b) and (c). The chains of all rows lie in the range of 6 to 23 bits that [the late form](glaze-lasting-pool.md#7-the-late-check) admits.

*Counts.* Each other use of $`m`$ is a union over verifiers, pairs, runs or hops. A name with $`R_e`$ starts at a place has at most $`M_eR_e`$ verifiers with a store, each toward $`r_e`$ cheaters, and $`\sum_eR_e \le R_{\rm s}`$. This gives rows 1, 3 to 6 and 8 of Table 1. In Lemma 1 (d) the means of $`\Psi - 1`$ and of $`\Psi^{\mathsf{b}}`$ add over these verifiers, which gives row 2. Lemma X3 speaks of one party and one run, and its factors multiply along a path, which gives row 7. The hop on $`\mathsf{MLWE}_{\rm last}`$ serves one store, whose name stands in the label of its vectors. On single links a start gives a place one link at most with each partner in each direction, which gives row 9. Lemmas M1 and M4 speak of one link or one pair, frames read calls only, and the term for transfers reads $`Q_{\mathsf{L}}`$ and $`Q_{\mathsf{C}}`$. A link has under $`2^{14}`$ samples, each with one verifier, so links add under $`2^{-60}`$ to $`\iota_{\rm X}`$.

*The join.* From Game 3 on, the proofs of the seven statements read the signing key through pair keys and $`\kappa`$ only, and they bound each block at its own $`h`$. So they join Table R2 as the steps of Theorem 1 do. A store is state of its place, and step 4 of [the rule on old shares](adaptive-mobile.md#4-the-rule) erases it with its marks and ends its sessions. So the last claim of Theorem R6 stands.

*Rows.* Hash-based proofs read a row through [the conditions of the joined form](glaze-joined.md#8-the-rows), which Theorem R6 asks, and Theorem 1 (b) reads $`G`$ on the row. In Lemma X10 (b) the sides of all equations but the last read no $`m_0`$ and do not rise as $`b`$ falls. The last is a congruence, which the choice of $`S`$ turns into the score for each $`m_0`$, as in Lemma A2 (a). Part (d) reads $`N_1 + 2^{15} \le 1{,}200{,}000`$, the limbs of the slack and the honest miss of Lemma A2 (c), Lemma X12 reads the margin, and Lemma X13 reads $`s_{\max} \lt 2^{32}`$. [The script on rows](../code/calc/variants/renewal_rows.py) tests $`b \le 45{,}200`$ and takes all five at the $`m_0`$ of the row. Lemma X11 reads the length in X10 (d). Lemma X14 reads an honest $`\kappa`$ through this length, and that of a cheater through X10 (b) and X12. Beside this Lemmas X13, X14, Q2 to Q5, Y1 to Y5 and N1 to N8 read a row through $`K_b`$, its coin and its count of slots, which the task tests. ∎

*Corollary 3.* Lemma R7 changes Lemma R4, which serves up to Game 2, Lemma R3, which serves Game 9, and the modulus of shares and responses. Row $`n + 100`$ has the numbers of row $`n`$. The steps of S, B, Q, T, X, Y, N and M read modulus and share through Lemma A10 and the length of Answer only, and of all else in a pass they read the stored pair keys alone. The reductions for their hops hold the key, so they run passes as they run births, and the premise of Lemma R3 holds as above. ∎

## 3. What the premises serve, and limits

- *(E).* Table 1 takes one set of constants for the whole line, which (E) gives. A pool on session keys next to a store is outside these theorems.
- *Single links.* In Lemma M2 the factor $`\varphi_q`$ is a sum over names, and that is why the constants Theorem M5 gives for many links do not apply here.
- *(C1).* At its early toss, a pool takes on the factor $`Z'_b`$ for every block, even if it gets no further.
- *(C2).* Starting a store is a new guess at the digits and adds one hop. A cap on each name does not bound the sum, because rounds 4 and 5 may be repeated on one birth.
- *A store for each kid.* A place read in one generation has revealed its digits, its trees and its own secret, and all of them would be usable in the next generation.

Nowhere in the protocol is premise (E) checked. Keys like these need a version byte and rows of their own, apart from those of [the specification of the lasting engine key](../specs/glaze-lasting.md#1-scope-and-conventions). The figures in the last column of Table 1 are for 25 places. The theorems are set in a model with static corruption and classical queries.
