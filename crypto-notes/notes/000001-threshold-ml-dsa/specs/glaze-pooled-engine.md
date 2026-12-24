# The engine of the pooled pick: specification

Step 1 of [the pooled pick](../proofs/glaze-pooled-pick.md#protocol) is the engine session in which up to 17 signers, at least one of them honest, make the kits of [the signer's Table 2](glaze-pooled-pick.md#4-a-ready-pool) under one MAC key, and this file is its specification. Definitions are given for the prime $`P`$ and the constants, for the task, for the session and its final check, for the kits and what each of them names, and for Fill, from which the kits take their inputs. Section 5 gives the properties that layout and program must have, the caps that the constants need and the scope. [The proof of the pick](../proofs/glaze-pooled-pick.md), which takes this session as its Premises E and M, and [the batch proof](glaze-pooled-proof.md) work from these definitions. [Products by carries](../proofs/engine-carries.md), on which Moulin in blocks rests, tests its first lemma and two of its attacks at the constants of Table 1.

The engine is [the engine of unaided Moulin](moulin-unaided-engine.md) at a different prime. The parts that differ (constants, encodings, layout and program) are the only ones given here.

"Section M4" is section 4 of the engine's specification. The symbols, steps and checks E1 to E7 found there hold unless this file changes them. $`P = 524{,}243 \cdot 2^{53} + 1`$, $`T = \lvert S\rvert \le 17`$ and n = 16,384.

## 1. Constants

| Symbol | Value |
|-|-|
| primes p0 to p4 | 2^43 - 175, 2^34 - 143, 2^34 - 207, 2^51 - 495, 2^51 - 559 |
| Q1; Q2; Q3 | all five, 213 bits; p0 p1 p2, 111 bits; p1 p2, 68 bits |
| the dropped part D | p0 p1, in place of p0 in M4.1; a ciphertext travels modulo p2 p3 p4, in 136 bits |
| rt | 3^((P - 1) / 2n) |
| Upsilon; bt | 5 * 2^53; 72 + ceil(log2 T) |
| lanes, digits, radix | 2, 13, 47, with digits in [-23, 23]; 38 claims, and low lists the parts 0 to 43 |
| nz; ym_1 | Chain(26; 36 * 2^66); Chain(31; 36 * 2^80) |
| pm; lg | Chain(64; 2^175); Chain(70; 3 * 2^191) |
| pb_1; bits of pr_1 | 23 * 2^182; 95 |
| h_L; m_L; b_L | 45 * 2^202; 2^192; 91 * 2^201 |
| bits of Ko; of its first move | 70; 64 |
| caps | 128 ciphertexts, 240 pairs, norm of B at most 6.5 |

**Table 1.** All other constants are those of M2. Shapes and numbers follow the table: $`\mathsf{cn}`$ and $`\mathsf{e}_5`$ have 44 entries, $`\mathsf{gm}`$ 38, $`\mathsf{iv}`$ and $`\mathsf{lg}`$ 26, digit $`k`$ of lane $`l`$ has the number $`13l + k`$, and the primes have the subscripts 0 to 4. Two scripts hold the constants of Table 1 as printed and test them. [One](../code/calc/variants/pooled_engine_figures.py) tests them against conditions of [the engine's proof](../proofs/moulin-unaided-engine.md) and of honest runs. [The other](../code/calc/variants/pooled_engine_fit.py) tests them against 26 conditions, and each of 17 planted changes fails one.<sup>computed</sup>

- *Values.* A value modulo $`P`$ takes 9 bytes and is refused at $`P`$ or above. A uniform value reads 9 bytes of its stream and reads again at $`P`$ or above. Candidates come in groups of eight, and once no group is left in twice the count plus 1,024 candidates the rest stay 0.
- *Labels.* Labels are the engine's with moulin-pooled/ for moulin-u/, but for those of a task and of its identifier. The task has the design glaze/pp, the kind of a batch, no attempts, the group's digest as its committee, the set as numbers from 1, and the name H_pool-task of the counts of fronts, searches and spares, $`\log_2K`$ and the radices, at 4 bytes each and as one part. H_name is the hash of [the signer's section 1](glaze-pooled-pick.md#1-conventions), under the label glaze-pooled/name. In H_pool-coins the task is one part, which holds its six parts as the coordinator sends them, each under encode_string of NIST SP 800-185, and the party is its number from 0. Echoes, zero-shares, commitments and the rows of $`\mathsf{V}_i`$ take a party's number from 1, not its rank. The seed of the escrow is 64 bytes of H_engine-crs(group), the key of a pair is the first 32 bytes of H_engine-pair(pair key), and H_pool-coins(own key, task, party, count (8 bytes), 64 fresh bytes) gives the long-term secret and the string of the coins, 64 bytes each. A start refuses fresh bytes that are all zero, and own and pair keys that are zero or equal.
- *Product shares.* In step 5 of Multiply a party forms the fraction $`\sum_g y_g/\mathsf{p}_g \bmod 1`$ with $`y_g = \mathsf{pf}\,(P\mathsf{Q}_1/\mathsf{p}_g)^{-1} \bmod \mathsf{p}_g`$. It adds, modulo $`2^{128}`$, $`2^{127 - \mathsf{bt}}`$ and for each prime $`y_g\lfloor w_g/2^{64}\rfloor + \lfloor y_g(w_g \bmod 2^{64})/2^{64}\rfloor`$ with $`w_g = \lfloor 2^{192}/\mathsf{p}_g\rfloor`$, and sends the top bt bits.
- *Roots.* For an opened slot the coordinator returns the root below $`P/2`$ in place of the square, and 0 if there is none. A party refuses a value outside $`(0, P/2)`$ (C7) and takes its square as the opened value. So only the coordinator takes roots.
- *The norm test* replaces the row sums of L1. Start from $`v_j = 2^{20}`$. In a sweep set each $`v_j`$ to the larger of $`v_j`$ and $`\lceil 2(\mathsf{B}v)_j/13\rceil`$, on the values from before the sweep. The layout passes if one of 4,096 sweeps changes nothing, with all values under $`2^{56}`$. Then $`\mathsf{B}v \le 6.5v`$ for a positive $`v`$, which bounds the norm.

## 2. Gadgets

Sign, Tie, Product and BySign are those of M5.2, and a bit is (1 + sign) / 2. A *carrier* is the mask of a tie that later enters products.

- *Keys.* Key ciphertexts come in pairs. $`\Delta`$ is slot 0 of the first pair. Each other slot in use ties its coordinate of $`\Delta`$, as in *Rows* of M5.2. A mask $`\mathsf{m}`$ in a ciphertext that meets both keys gives $`[\mathsf{m}]`$, and $`[x]`$ once it carries $`x`$. After a tie on a mask of part 8 in section 3 the share of $`x`$ keeps its own formula, and only its MAC reads the mask.
- *Test.* One slot of 11 ciphertexts holds eight *columns* and three carriers. The carriers take $`t`$, $`\Delta_0t`$ and $`\Delta_1t`$, and the first of them meets the keys. A party keeps each of the three as its carrier plus the tie. Each column is squared and meets the three carriers. It holds a source or carries a value $`x`$, so its three products give $`[tx]`$ with no further tie.
- *Multiplier.* $`t = s^2(2 + \sigma)`$ for a sign $`\sigma`$, by BySign on the hidden square of $`s`$, which is $`s^23^b`$ for its bit $`b`$. The last kind of test takes $`t = s^2(2 - \sigma\sigma')`$, by a second BySign with the sign $`\sigma'`$ of bit 48.
- *Star.* One slot of four ciphertexts holds a centre and three rays, with the products of the centre and each ray.
- *Cover for w values.* For each coordinate it takes (w + 1) / 3 stars, rounded down, and then one twin if w mod 3 = 1. The first centre, or for w = 1 the left factor, is $`\phi_j`$, each later one carries it, and the keys lie on the rays and right factors in order.
- *Travel.* One slot of four ciphertexts holds $`\phi^\circ_0`$, $`\hat\Delta^\circ_0`$, $`\phi^\circ_1`$, $`\hat\Delta^\circ_1`$. Each key meets its mask and the key ciphertext of its coordinate.
- *Release.* At each point the centre of a star carries $`\sum_j\phi''_ja^j`$, and the rays are the keys.
- *Products of the $`G_i`$.* For each $`i`$, the values $`G_j`$ with $`j \ge i`$ go in runs of eight into the columns of a test whose $`t`$ is $`G_i`$. Here $`\Delta_0t`$ and $`\Delta_1t`$ are the MAC of the mask $`G_i`$ in part 8, and read no carrier. This takes 1,072 slots.
- *Exp.* $`m`$ is linear in the 13 bits of $`j = 128j_1 + j_0`$, with $`j_0 \lt 128`$. $`\mathsf{T}[j_0]`$ is a polynomial in the signs $`\sigma_0, \dots, \sigma_6`$ of its seven bits. BySign gives $`\sigma_0\sigma_1`$, and a star whose centre carries $`\sigma_2`$ gives its products with $`\sigma_0`$, $`\sigma_1`$ and $`\sigma_0\sigma_1`$. These give 16 linear forms, one for each product of $`\sigma_3, \dots, \sigma_6`$. Four rounds halve them as low + $`\sigma_i\cdot`$ high for $`i = 6, 5, 4, 3`$: the first product by BySign, the next by two stars and a twin, by one star, and by one twin. Beside them four BySign form $`x = 2^{-(j_1 \bmod 32)}`$: for $`i = 8, \dots, 11`$ and $`h = 2^{-2^{i - 7}}`$, $`x`$ becomes $`\frac{1 + h}{2}x + \frac{h - 1}{2}\sigma_ix`$. A twin gives their product $`y`$, and BySign with the top bit gives $`Z`$ by the same step at $`i = 12`$ and $`Zb_{12} = 2^{-33}(y + \sigma_{12}y)`$.

## 3. Layout

A pool has F fronts, S searches and E spares, with S and E from 1 to F. A session with F over 1,012 passes here and then finds no [shape in the batch proof](glaze-pooled-proof.md#1-conventions), so the caller approves none. $`\log_2K`$ is 1 to 7, $`T`$ is 2 to 17, and the set rises and names parties below 128. The fast form has one to three radices from 2 to 8, with a product of $`K`$ or more. A party refuses any other request, and one in which F + E + S (steps of a search + 3) passes 6 F, or 10 F in the fast form. It builds the task from its loaded entry and the approved counts, refuses any other task, and refuses if the layout passes 128 ciphertexts or 240 pairs or fails the norm test. *Steps* are numbered through fronts (none in the fast form), searches and spares. *Tests* are numbered by kind, and inside a kind by step, search or front.

| Kind | Columns | Sign of the multiplier |
|-|-|-|
| 0, step | sources of bits 0 to 7 | $`\beta`$ |
| 1, step | sources of bits 8 to 14; carrier of $`\beta`$ | $`b_{15}`$ |
| 2, guard | six sources; two free | $`b_6`$ |
| 3, coarse test (fast form) | seven sources; one free | $`b_7`$ |
| 4 to 10, digits | the sources of the digit; from digit 1 on a carrier of the bit before; the rest free | $`\beta_d`$ |
| 4 to 14, leaves (fast form) | eight sources, or carriers of them if an earlier leaf reads this digit | its own bit |
| 15 to 18, joins (fast form) | carriers of the bits that it reads; the rest free | its own bit |

**Table 2.** The slots for the $`G_i`$ follow the last test.

A list of places fills *stacks*: place v is slot v mod n of stack v / n, rounded down, and a stack takes the next ciphertexts, as many as its width. Ciphertexts are numbered in this order.

1. *Tests*, of width 11: columns, then carriers.
2. *Sources with a twin*, of width 2: one for each test, then 11 lists of S for bit 48 and for bits 1, 3 to 6 and 8 to 12 of $`j`$.
3. *Squared values*, of width 1: sources with no twin, and then the $`s`$ of each test. The sources come list by list: 15 for points, 4 for coarse tests, 4 for steps, and for searches 37 of the fraction, 4 of the exact mask and bits 0, 2 and 7 of $`j`$. Sources and then the $`s`$ first take the free places: by column, the free columns of each kind and then the unused slots of the last stack of tests, and after these the unused left places of part 2.
4. *Stars*, of width 4: T + 3 for each release, four lists of S for exp kits (centres $`\sigma_2`$, $`\sigma_6`$, $`\sigma_6`$, $`\sigma_5`$), and those of covers.
5. *Twins*, of width 2: three lists of S for exp kits, those of covers, and two for each $`\phi''`$ if no class of covers has w mod 3 = 2. They first take the centre and first ray of unused stars. If such a class exists, $`\phi''_j`$ of search $`i`$ takes the last ray of the last star of coordinate $`j`$ in cover $`i`$ of the first one.
6. *Travels*, of width 4: those of fronts, and then those of searches in their order of use.
7. *Squared masks*, of width 1: $`r`$ and $`r'`$ by front and challenge.
8. *Masks*, of width 1: for inputs, 257 for each nonce, the low inputs (points, coarse tests, steps, guards, fractions, exact tests), the $`G_i`$ and four for the link; then for the ties of $`r^2`$ and $`r'^2`$, points, coarse masks, $`\rho`$, hi, $`b_{15}`$, guards, fractions, exact masks, last bits, $`m`$, $`Z`$ and $`Zb_{12}`$. They first take the first carriers of unused tests, and then unused places of part 7.
9. *Keys.* The first carrier of each stack of tests, each stack of travels and each ciphertext of parts 7 and 8, in this order, joins the first pair of keys under which the norm test passes, which may be a new pair, and the layout is refused if there is none. This test reads all pairs of parts 1 to 6, the squares of part 7 and the members so far. A pair uses as many slots as its fullest member.

The classes of covers are those of fronts, of exp kits and of the pool's check (w = 3), and then those of the levels, or of first steps (w = 2), later steps, verdicts and spares. Inside a class, places go by cover, coordinate and unit.

Lists and columns of sources go from the low bit up, and the carriers of a join stand in the order of its sum in [the signer's section 6](glaze-pooled-pick.md#6-the-fast-form). Steps, covers of later steps, releases and travels of searches go by search first. The free places of part 3 go column by column: for each column its free places by kind, then its unused slots. Columns that a run of the $`G_j`$ leaves empty stay unused. On twins, $`\phi''_j`$ of search $`i`$ takes number $`2i + \lfloor j/2\rfloor`$ of the twins for $`\phi''`$, on the left for even $`j`$. The masks of a nonce are those of the latent and then that of the dither.

The pairs are listed in this order: for each stack of tests and each column its square and its three carriers; for each stack of part 2 the square and the twin; the squares of part 3; the rays; the twins and both halves of each travel; and for each pair of keys and each member both keys, and its square in part 7. A pair names its lower ciphertext first. A slot of a square is opened just if it holds a source.

## 4. The session

Round 0 and the tosses are those of a batch in [unaided Moulin](moulin-unaided.md#31-rounds-and-the-digest) (its sections 3.1 and 3.3 and Table 4), on the task, coins and seed of section 1. Echoes and zero-shares are those of section 3.2 of that file, on the keys of pairs of section 1. Rounds 1 to 3 are those of M4.1 to M4.3, and the task names no form by carries. Nine rounds of ties follow, each one field of values under the pads of M5.1, and then the five rounds of M6. A party keeps its shares only if it passes the final check.

| Round | Ties, in order |
|-|-|
| 4 | keys, by pair and coordinate; $`s^2`$ of each test; carried bits, by kind and column; $`r^2`$ and $`r'^2`$; points; coarse masks; $`\rho`$, hi, $`b_{15}`$; guards; fractions; exact masks; last bits; copies of $`\phi`$; releases; $`G_i`$, then $`G_j`$; $`m`$; the four centres; $`\sigma_0`$ for BySign; $`\sigma_0`$ and $`\sigma_1`$ on rays; the first factor of $`x`$ |
| 5 | $`t`$ but in the last kind; $`s^2\sigma`$ in the last kind; $`\Delta_0G_i`$, $`\Delta_1G_i`$; $`x`$; $`\sigma_0\sigma_1`$ on its ray |
| 6 | $`\Delta_0t`$, $`\Delta_1t`$; $`t`$ in the last kind; $`x`$; the forms under $`\sigma_6`$ |
| 7 | $`\Delta_0t`$, $`\Delta_1t`$ in the last kind; $`x`$; the forms under $`\sigma_5`$ |
| 8 to 12 | the forms under $`\sigma_4`$; under $`\sigma_3`$; both factors of the twin; their product; $`Z`$ and $`Zb_{12}`$ |

**Table 3.** An entry with several lists gives one list after the other, but $`r^2`$ and $`r'^2`$ alternate as in part 7, and so do the two ties of a Product. Copies of $`\phi`$ go by class, cover, coordinate and unit, and the $`G_j`$ by slot and column. A Product opens its two ties search by search, the left one first, and its left factor is $`\sigma_6`$, $`\sigma_4`$ or $`\mathsf{T}[j_0]`$, on the three lists of twins in this order. The number of a form sums $`2^{i - 3}`$ over the $`\sigma_i`$ of its product. The high forms of a round go by rising number, each over all searches, and take the rays star by star. The first factor of $`x`$ is $`(3 - \sigma_7)/4`$.

**Fill.** The session leaves the kits with no input. For an input $`x`$ with the mask $`[\mathsf{m}]`$, [the batch proof](glaze-pooled-proof.md) opens the sum $`d`$ of $`x - \mathsf{m}`$, and $`[x] = [\mathsf{m}] + [d]`$. A low input is added to the point, fraction or mask of its kit. $`G_i`$ masks $`\Gamma_i`$, and $`[\Gamma_i\Gamma_j] = [G_iG_j] + d_i[G_j] + d_j[G_i] + [d_id_j]`$.

*What the final check leaves.* The final check reads only opened values. A cheater or the coordinator can therefore shift the shares of a product by a value that it knows and that does not depend on $`\Delta`$, provided that no tie reads the product or that it removes the shift from the tie's sum. A later tie that reads the product does so with public factors, so the adversary can, and must, remove the shift from that tie's sum as well. The shift thus remains only in the kit's own value or MAC, or in a product of a cover, a travel or a release, none of which has a MAC. Its effect is that of an error in a later opening, introduced in advance: the adversary either removes it from that opening again or the next check catches it.

The pool's identifier is sid, and its last digest is the digest after the reply to the empty echo. The kits name sid, last digest, group, set, party, entry and counts. Fill tests sid, group, set, party and entry, and the batch proof all seven. No share of zero is added to a kit, so each later message that reads one goes under pads on its view.

A party starts on its loaded entry, and refuses one for another group or set. The caller takes $`\log_2K`$ and the radices from the entry's row, which the batch proof tests before List. The caller gives each start a count that it raises on disk first, in one atomic act, and never repeats under one key, also on a new disk, and 64 fresh secret bytes, which it wipes after the start. It never copies or resumes a session, and drops all that a failed session made. Free columns, first carriers and one ray of a star hold values of other kits, so hidden products that no formula reads join two kits. A party erases them with the session, also after a session that passes. The rules of M7 hold, with $`2^{208}`$ for the squared lengths of E2.

## 5. Properties, caps and scope

[The engine's proof](../proofs/moulin-unaided-engine.md#2-one-mask-one-use) reads a layout through L1 to L5 of M5.3 and a program through its openings. Here they take the form below, in both forms of the pool and at all counts that section 3 admits, and an implementation must keep them.<sup>sketch</sup>

- *L1, caps.* At most 128 ciphertexts and 240 pairs, no pair twice, and the norm test. A pair lies inside one stack, whose list repeats none, or joins a member of part 9 to a key, and a member joins one pair of keys. Since $`\mathsf{B}`$ is symmetric and nonnegative, $`\mathsf{B}v \le 6.5v`$ gives $`\lvert x^\top\mathsf{B}x\rvert \le \sum_{j,k}\mathsf{B}_{jk}x_j^2v_k/v_j \le 6.5\lVert x\rVert^2`$.
- *L2, distinct slots.* Each place has one role, and each source is one bit of one kit: a bit of one point, step, guard, coarse test, mask, fraction or index $`j`$, which may also enter one multiplier, or the secret bit of one multiplier. A source may also be a factor of one twin or of three products with carriers, and a second test reads its bit through a column that carries it. The places that one part hands to another have no role in their own part, and each goes to one list, once: free columns and the columns of unused slots of part 1, unused left places of part 2, the centre and first ray of unused stars, the last ray of a cover with w mod 3 = 2, first carriers of unused tests and unused places of part 7.
- *L3, opened slots.* Sources lie in columns, in left places of part 2 and in part 3, which are all squared, and a slot opens just if it holds one. Formulas read only the squares of $`s`$, $`r`$ and $`r'`$.
- *L4, products.* Beside these squares a formula reads a source or left factor with its twin, a column with a carrier, a centre with a ray, a half of a travel, or a key with its member. Each is a listed pair at one slot.
- *L5, own masks.* Each tie of Table 3 has a mask of its own. This mask is no source and none of $`\Delta`$, the masks of inputs, $`r`$, $`r'`$, $`s`$, $`\phi`$, $`\phi^\circ`$, $`\phi''`$ and the keys of covers, travels and releases. The tie reads it once, with the factor $`-1`$, and no value that opens in the same or an earlier round reads it, even inside a product. Later values and kept formulas read it only as the gadgets of section 2 say.
- *Kits.* No value of a kit changes with the mask of a tie, and the shares of a front, search or spare read only its own places, the keys and their products.
- *Openings.* Each opened value is the square of a source or a tie, its factors read roots and ties of earlier rounds only, and each later key ties its coordinate of $`\Delta`$. The session has no private outputs and no receivers, so it has no C9 and no toss 4, and inputs enter only at Fill.

*Caps.* The constants of Table 1 are one joint fit, and the refusals of section 3 are part of it. The lift in E7 and the margin of E3 stand at 0.970 and 0.949 of their limits. The first passes its limit at 18 parties and the second from 135 ciphertexts on. Within the caps the terms of the engine's proof come to $`2^{-131.7}`$ a run for a false value, with $`P^{-2}`$ for the two lanes, and to the factor $`e^{2^{-75}}`$ a run for samplers and hints. E3 and E4 end 1.0% of the honest sessions at 17 parties.<sup>[computed](../code/calc/variants/pooled_engine_figures.py)</sup>

*Scope.* The engine's theorem, on paper and in Lean, is for its own prime, constants and programs. What the pick needs of this session is stated as [Premises E and M](../proofs/glaze-pooled-pick.md#setting-and-premises), with the caps on runs, on $`N`$ and on the number $`W`$ of listed rows. The premises are read in [the model of the pick](../proofs/glaze-pooled-pick.md#limits), with static corruption and classical queries. No step counts the runs, so the caller keeps under $`2^{64}`$ of them, one for each honest party and session, failed ones too ([the signer's section 10](glaze-pooled-pick.md#10-what-the-caller-must-ensure)). The seed of the escrow hashes the name g, so each listed row has matrices of its own, the premise pays for $`W`$ of them, and each g must be fixed when the public key shows ([the signer's section 3](glaze-pooled-pick.md#3-keys)). A party has one run under sid, and all honest parties that pass hold one task and one last digest. After the final check the adversary may know all shares but those of one honest party. The module of the escrow is that of M3. The ring-LWE instance is not the engine's: it has 129 samples modulo 213 bits at the same degree and noise, so [the price at 164 bits](../security/margins.md#instances) does not carry over.
