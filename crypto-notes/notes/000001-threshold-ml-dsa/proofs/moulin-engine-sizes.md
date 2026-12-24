# Unaided Moulin: the engine over modules at degree 1,024 and at lower ranks

This page specifies the sizes, constants, inputs, streams and bytes of rows 2 and 4 of [the file on blocks](block-sessions.md), and for both rows it proves the engine theorem, the bound on forgery and the lifts. It presupposes [the engine over modules](moulin-engine-modules.md) and sections 1, 3 and 6 of the file on blocks.

Moulin with sessions of one block has a form on modules over the ML-DSA ring. Its unaided engine, at degree 256 with ranks 64, 64 and 24, is row 3 of the file on blocks. There are two more sizes at which the same engine runs: row 2 has degree 1,024 and ranks 16, 16 and 6, and row 4 stays at degree 256 with ranks 52, 38 and 24.

A party sends less in both rows. For a threshold of 17 of 25, a later signature from blocks comes at 1.96 MB in row 2 and 2.07 MB in row 4, as opposed to 2.28 MB in row 3. The fixed part, 60.2 MB in row 3, is 16.5 MB in row 2 and 31.4 MB in row 4 (Table 4). Row 2's lattice instances have the dimensions, moduli and noise of row 3's, with the result that estimates ignoring the ring rate the two rows alike. In row 4 the escrow's instance is the only one that shares them. Since row 4's first two problems are smaller and we claim no level for them, the row 4 figures are for a form with no stated level.

Under the rules and constants of section 1, the three results proved for row 3 are valid for both rows, and their terms are all that changes:

- the engine theorem, against classical adversaries, in the setting in which the engine was proved, with all sessions of a history on one row;
- the bound on forgery of the file on blocks, and for batches unaided Moulin's bound;
- the lifts of that bound and theorem to further settings.

Table 3 and Theorem 3 give the new terms. The proof retraces the one for row 3 lemma by lemma and checks each step that turns on the degree or a rank. Section 6 explains what rules 3 and 4 and the digit in each name protect against.

In what follows, EM, BS and BL abbreviate the files on modules, on blocks and on [the lifts](block-sessions-lifts.md), and EP and MP the proofs of [the engine](moulin-unaided-engine.md) and of [unaided Moulin](moulin-unaided.md). Symbols, checks, games and lemmas have the meanings given there. A [script](../code/calc/variants/engine_sizes.py) produces all figures and includes row 3 as a control.

## 1. Sizes and steps

A row fixes the degree $`d`$ and three ranks, named by the modulus of their problem. The steps are those of sections 1 and 2 of EM, with these shapes: $`\mathsf{sk}, \mathsf{ck} \in \mathcal{R}^{k_1}`$; $`\mathsf{tk}, \mathsf{e}_0 \in \mathcal{R}^{k_2 \times k_1}`$; $`\mathsf{uk} \in \mathcal{R}^{k_1 \times k_2}`$; $`\mathsf{e}_1 \in \mathcal{R}^{k_1 \times (k_2 + 1)}`$; $`\mathsf{wk} \in \mathcal{R}^{k_2 \times 2}`$; $`\mathsf{rk} \in \mathcal{R}^{k_3}`$. So $`\mathsf{X}`$ has $`k_2 + 1`$ rows, $`\mathsf{ka}`$ is $`k_2`$ by $`k_2 + 1`$, $`\mathsf{V}'`$ has $`k_2`$ columns, $`\mathsf{U}`$ is $`k_3`$ by $`k_3`$, $`\mathsf{V}_i`$ is $`2k_2`$ by $`k_3`$, $`\mathsf{ca}`$ is $`k_1`$ by $`k_1`$, $`\mathsf{cb}`$ and $`\mathsf{cm}`$ have $`k_1`$ columns, and $`\mathsf{A}_j \in \mathcal{R}^{k_1}`$. The fields $`\mathsf{Ua}`$, $`\mathsf{Ub}`$ and $`\mathsf{Ca}`$ have $`k_3`$, $`2k_2`$ and $`k_1`$ elements, and each error has the shape of its field.

| | row 2 | row 3 | row 4 |
|-|-|-|-|
| $`d`$; $`k_1`$, $`k_2`$, $`k_3`$ | 1,024; 16, 16, 6 | 256; 64, 64, 24 | 256; 52, 38, 24 |
| pieces of a ciphertext; samples and pairs at the caps of L1′ | 16; 10,368, 11,648 | 64; 41,472, 46,592 | as row 3 |
| $`\mathsf{Ka}`$; $`\mathsf{Kb}`$; a triangle | 256; 272; 136 | 4,096; 4,160; 2,080 | 1,976; 2,028; 1,378 |
| $`\mathsf{Uc}`$; rows of $`\mathsf{V}'`$; unused places | 176; 88; 0 | 2,752; 1,376; 0 | 1,336; 668; 4 |
| widths of the blocks of each kind | four of 4 | eight of 8 | six of 8, then 4 |
| lists $`\Lambda`$; parts $`2\Lambda + 36`$; rows of $`\mathsf{cb}`$, $`\mathsf{cm}`$ | 13; 62; 8 | 21; 78; 39 | 19; 74; 37 |

**Table 1.** Counts of elements, unless a line names another unit.<sup>[computed](../code/calc/variants/engine_sizes.py)</sup>

Four rules depend on the degree or have no effect in row 3.

1. *Ring.* $`\mathcal{O}_0 = \mathbb{Z}[Z^{d/128}]`$, an element has $`d/128`$ parts, $`\mathsf{lift}`$ reads $`Z^{(d/128)(128 - k)}`$, and piece $`\iota`$ of ciphertext or pair $`m`$ has the number $`(\mathsf{n}/d)m + \iota`$.
2. *Parts.* $`\mathsf{cn}`$ and $`\mathsf{e}_5`$ lie in $`\mathcal{O}_0^{2\Lambda + 36}`$. The maps of $`\mathsf{Cb}`$ and $`\mathsf{Cm}`$ take $`\mathsf{low}(\mathsf{cb}\cdot\mathsf{ck})`$ and $`\mathsf{low}(\mathsf{cm}\cdot\mathsf{ck})`$, where $`\mathsf{low}`$ lists the parts element by element and keeps the first $`2\Lambda + 36`$. Two parts serve each mask $`\mathsf{ym}`$, and $`\mathsf{gm}_{\mathsf{c}}`$ is part $`2\Lambda + \mathsf{c}`$.
3. *Blocks* take the $`k_1`$ columns of $`(\mathsf{tk}, \mathsf{e}_0)`$ and the $`k_1`$ rows of $`(\mathsf{uk}, \mathsf{e}_1)`$ in order, at the widths of Table 1. All blocks draw their masks alike and have one bound. The claims 4 to 7 weigh the lists 2 to $`\Lambda - 1`$, and the claims 8 to 11 link list $`\Lambda`$.
4. *Unused places.* $`\mathsf{pack}_3`$ reads 0 past its last entry, on secrets and on masks. **E5 refuses a digit or rest other than 0 there,** and Definition 1M drops these values. In row 4 the places are the rest of element 1,334 and all three of element 1,335, counted from 0.

**Constants.** All sessions take $`\mathsf{ym}_1`$, $`\mathsf{pb}_1`$, the 68 bits of $`\mathsf{pr}_1`$ and $`\mathsf{m}_L`$ from the column for their degree in [Table 4 of BS](block-sessions.md#3-the-engines-lemmas-for-a-block). Row 4 takes all other constants from [Table 2 of EM](moulin-engine-modules.md#3-constants), and so does row 2 but for those of Table 2.

| Symbol | row 2 |
|-|-|
| $`\mathsf{ym}`$, $`\mathsf{pb}`$ and bits of $`\mathsf{pr}`$ for $`\mathsf{e}_6^+`$ | $`\mathsf{Chain}(6)`$, $`7 \cdot 2^{47}`$, 26 |
| $`\mathsf{kd}`$; $`\mathsf{kd}'`$ | $`\mathsf{Chain}(12; \lfloor 2.5\mathsf{a}_{12}\rfloor)`$; $`\mathsf{Chain}(13; 2\mathsf{a}_{13})`$ |
| $`\mathsf{dr}_{\mathsf{lk}}`$; $`\mathsf{dr}_{\mathsf{fk}}`$ | $`\mathsf{Chain}(14; \lfloor 1.5\mathsf{a}_{14}\rfloor)`$; $`\mathsf{Chain}(15; \mathsf{a}_{15})`$ |
| $`\mathsf{h}_{\mathsf{lk}}`$; $`\mathsf{h}_{\mathsf{fk}}`$ | $`2^{47}`$; $`2^{49}`$ |
| margins of E4: diagonal; other entries; $`\mathsf{on}`$ | $`11 \cdot 2^{14}`$; $`3 \cdot 2^{15}`$; $`9 \cdot 2^{15}`$ |
| $`\mathsf{b}_{\mathsf{ms}}`$; $`\mathsf{b}_{\mathsf{mr}}`$; $`\mathsf{b}_{\mathsf{lk}}`$; $`\mathsf{b}_{\mathsf{fk}}`$ | $`13 \cdot 2^{35}`$; $`21 \cdot 2^{39}`$; $`9 \cdot 2^{44}`$; $`11 \cdot 2^{47}`$ |
| cuts of $`\mathsf{Ko}`$ and of its first move; bits sent | 44, 50; 74, 68 |
| $`\beta_{\mathrm{di}}`$; $`\mathsf{m}_L`$ | $`22 \cdot 725`$; $`2^{136}`$ |

**Table 2.** Constants that differ from those of row 3.

**Inputs.** [C1 admits](block-sessions.md#1-the-program-of-a-block) the high digits 2 and 4 beside the low digits 0, 4, 5 and 6. Tables A and B of BS and [of EM](moulin-engine-modules.md#2-the-steps-that-change) bind as for row 3, with the counts of Table 1 and these changes. The pad of JointKey has one value modulo each prime of $`\mathsf{Q}_2`$ for each coefficient of a triangle. In row 2, $`\mathsf{Ko}`$ and its first move are wide sums of 74 and 68 bits. Reply 3 holds $`\Lambda`$ projections, as wide sums of 68, 21, 22, 23 (for each block), 26 or 27, and 23 bits. Check makes the test of rule 4, which reads public values.

**Streams.** [Table 7 of BS](block-sessions.md#appendix-names-and-numbers-of-streams) holds with the row's digit in each name of the reference string and the shapes above. $`\mathsf{V}_i`$ keeps the stride 128, piece $`\iota`$ takes the places $`d\iota`$ to $`d\iota + d - 1`$, $`\mathsf{ym}`$ takes the numbers 0 to $`\Lambda - 1`$ and $`\Pi_k`$ the numbers 1 to $`\Lambda`$, and the streams of the claims 4 to 7 give $`256(\Lambda - 2)`$ weights. No two entries of the matrices of rows 0 to 4 meet, and no two reads of a session in rows 2 to 4, in any kind and both forms of Multiply.<sup>[computed](../code/calc/variants/engine_sizes.py)</sup>

**Bytes.** Hosts take section 2 of [the order of bytes](moulin-engine-modules-bytes.md#2-the-order), OB below, with the counts and widths above and the row's digit in names. The degree $`d`$ stands for 256 where it counts coefficients or slots of an element (elements, places, $`\mathsf{ct}_j`$, entries of matrices). Projections, masks $`\mathsf{ym}`$ and their weights keep 256. In its Table 2 a value in $`\mathcal{O}_0`$ lists the coefficients of $`Z^{(d/128)c}`$, entry $`\mathsf{y}_{ab}`$ of a triangle has the number $`k_1a - a(a-1)/2 + b - a`$, and coefficient $`c`$ of part $`(d/128)e + k`$ is that of $`Z^{(d/128)c + k}`$ in element $`e`$. The blocks of columns, as matrices of $`k_2`$ rows, are the lists from 4 on, those of rows follow, and $`\mathsf{e}_6^+`$ and $`\mathsf{pl}_3`$ are the lists $`\Lambda - 1`$ and $`\Lambda`$. Parts that $`\mathsf{low}`$ drops are not sent.

**Lemma 1.** *Lemmas 1 to 4 of OB hold in rows 2 and 4, up to a collision of $`\mathsf{Hash}`$ as there, with rule 3 for the lists in (B4), and also beside runs of other rows or of the digit 5 on the same oracles.*<sup>proof; [computed](../code/calc/variants/engine_sizes.py)</sup>

*Proof.* Follow the proofs there. Formats read the high digit, which each digest fixes. A wide sum still has at most 111 bits. In row 2 a field that is cut at 44 or 50 bits lies below $`2^{74}`$ or $`2^{68}`$, since $`\mathsf{Q}_2 + 2^{49} \lt 2^{118}`$, and $`\mathsf{pr}_{\Lambda - 1}`$ fits 26 bits, since $`\sqrt{7 \cdot 2^{47}} \lt 2^{25}`$. All other widths and bounds are those of row 3. Samples reach the numbers 10,367 or 41,471 and rows of the escrow 16,287 or 16,331, so all fit two bytes. Each name ends in the row's digit, which fixes ring and primes. The orders above are one to one by division with remainder, the blocks part the columns and rows by rule 3, and an unused place holds no drawn value. The weights of a lane stay the longest stream that is read by rejection. $`\square`$

In OB, Table 1 lists the steps of sections 3 and 4 below and of BL that depend on the order, and the proof of Theorem 1 there goes through for rows 2 and 4 on Lemma 1 above.

## 2. The theorems

All secrets and errors come from $`D_{3.2}`$, over $`\mathcal{R}`$ at the row's degree. $`\mathsf{MLWE}^{(j)}`$ is module-LWE of rank $`k_j`$ modulo $`\mathsf{Q}_j`$, with the samples of Table 3.

| | row 2 | row 4 |
|-|-|-|
| samples of $`\mathsf{MLWE}^{(1)}`$, $`\mathsf{MLWE}^{(2)}`$, $`\mathsf{MLWE}^{(3)}`$ | 10,368; 88; 38 | 41,472; 668; 100 |
| $`\mathsf{Eng}`$, less $`256Q_c\mathsf{MLWE}^{(3)} + 2^{-300}`$ | $`3\,\mathsf{MLWE}^{(1)} + 68\,\mathsf{MLWE}^{(2)} \le 71\,\mathsf{MLWE}^{(1)}`$ | $`3\,\mathsf{MLWE}^{(1)} + 212\,\mathsf{MLWE}^{(2)}`$ |
| $`\epsilon`$; $`\iota`$ | $`2^{-130.5}`$; $`2^{-73.8}`$ | $`2^{-130.4}`$; $`2^{-73.7}`$ |
| $`\mathsf{Trap}`$; $`\Sigma_1 - Q_{\mathrm{run}}\epsilon`$ | $`2^{12}\mathsf{MLWE}^{(3)}`$; $`2^{-271}`$ | $`2^{14}\mathsf{MLWE}^{(3)}`$; $`2^{-270}`$ |

**Table 3.** In row 2 the first problem implies the second, by reduction to $`\mathsf{Q}_2`$ and fewer samples, and the third is $`\mathsf{MLWE}_{38}`$ of EP. In row 4 the ranks differ, so each modulus has a premise of its own.

**Theorem 1 (the engine).** *Let every session of the history run row 2, or let every session run row 4, on a layout within L1′ and with either form of Multiply. In the setting and at the caps of Theorem C, for classical adversaries and each event $`W`$,*

```math
\Pr\nolimits_4[W] \le Q_{\mathrm{run}}\epsilon + e^{Q_{\mathrm{run}}\iota}\bigl(\Pr\nolimits_5[W] + Q_{\mathrm{run}}\mathsf{Eng}\bigr).
```

*Reductions run the adversary once, and the simulator reads what that of Theorem C reads and adds no abort.*<sup>[proof](#3-proof-of-theorem-1); figures [computed](../code/calc/variants/engine_sizes.py)</sup>

**Theorem 2 (forgery).** *Take the model of [Theorem 1′](block-sessions.md#6-the-bound) with the high digit 2 or 4 beside the low digit 4, 5 or 6, and the order of bytes of section 1. Then Theorem 1′ holds with the terms of Table 3. For a group on the byte 0x20 or on the byte 0x40, in the same model with batches for blocks in its items 1 to 3 and no coin, Theorem 1 of MP holds with these terms, for both forms of Multiply. With all advantages zero and $`\alpha = 2^{14}`$ the term for one key is below $`2^{-65.4}`$ at the caps.*<sup>[proof](#4-proofs-of-theorems-2-and-3); figures [computed](../code/calc/variants/engine_sizes.py)</sup>

**Theorem 3 (lifts).** *Each result that BL proves for row 3 in its sections 2 to 5 holds in rows 2 and 4 under the same premises and on this order, with the terms of Table 3 where it cites Theorem C′ or 1′, and else with the bounds that its lemmas, theorems and Tables 1 and F2 give for row 3. In Lemma F3, $`\mathsf{Trap}`$ is that of Table 3, and*

```math
\mathsf{Eng}^\circ = Q_{\mathrm{run}}\bigl(4\,\mathsf{MLWE}^{(1)} + (4k_1 + 4)\mathsf{MLWE}^{(2)} + 2^{-130.3}\bigr) + 256(4k_2 + 1)(Q_c + 1)Q_{\mathrm{one}}\mathsf{MLWE}^{(3)} .
```

<sup>[proof](#4-proofs-of-theorems-2-and-3); figures [computed](../code/calc/variants/engine_sizes.py)</sup>

## 3. Proof of Theorem 1

Run the proof of Theorem C′ for row 3, which is the proof of Theorem M at the caps of L1′. A layout within L1 is within L1′, so we read each session at these caps. Cutting is a bijection on slots for each $`d`$ that divides $`\mathsf{n}`$, so L2 to L5 and Lemma 1′ stand, and $`\mathsf{B}`$ repeats $`\mathsf{n}/d`$ times and keeps its norm. Lemmas 1, 5, 7, 9, 9M, 11 and 16 read no degree and no rank. We go through the others. Pairs of figures give row 2 and then row 4.

- *(F3).* A row of a trapdoor has $`2k_3d = 12{,}288`$ coefficients in all rows, so the cap 4,050 stays.
- *Lemma 2M.* Each $`\mathsf{p}_j`$ has order $`d/8`$ modulo $`2d`$, the root of the slots has $`\mathsf{rt}^d = -1`$, and $`22d/\sqrt2 \lt \beta_{\mathrm{di}}`$. Parts are coordinates over $`\mathcal{O}_0`$, so (e) covers $`\mathsf{low}`$, and $`\mathsf{pack}_3`$ keeps integer weights. Equation (1), (g), (h) and the identities of Lemma 15M join no two ranks: they use $`\mathbf{u}^\top\mathsf{X} = \mathsf{sk}^\top`$, associativity and the symmetry of $`\mathsf{x}\mathsf{x}^\top`$.
- *Lemma 3M.* The ratios stay under $`2^{-21.4}`$ and $`2^{-7.4}`$, with the powers 6,144 and $`k_1d = 16{,}384`$ or 13,312. Both sums stay under $`2^{-93000}`$.
- *Lemma 4M.* By rule 4 both responses of a witness have 0 at the unused places, so the relation $`\mathsf{Uc}`$ holds with the map of rule 4. The inequalities read $`\mathsf{b}_z`$, $`\mathsf{b}_p`$, $`\mathsf{b}_c`$ and $`\Theta_2`$, which do not move. In $`\mathsf{Cb}`$ the difference for $`\mathsf{ck}`$ is 0 before $`\mathsf{low}`$ acts.
- *Lemma 6M (a).* In each of the eight fields $`\mathsf{sk}`$ has $`k_1d/8 = 2{,}048`$ or 1,664 coefficients on disjoint draws. The shortest list is $`\mathsf{sk}`$, which passes its $`\beta`$ with chance under $`2^{-444}`$ or $`2^{-361}`$. So Tail stays under $`2^{-261}`$, and off it $`\mathsf{od} \lt 2^{135.43}`$ or $`2^{133.44}`$, below $`\mathsf{m}_L`$.
- *Lemma 6M (b).* The $`\mathsf{a}_{\mathsf{w}}`$ sum to $`d/64`$. So the three moments are at most $`(1 - u^2)`$ to the powers $`-d/128`$ (up to a factor $`1 + 2^{-90}`$), $`-d/64`$ and $`-(2k_2 + 1)d/64`$. In row 2 Markov's inequality at $`u = 0.951`$, $`0.912`$ and $`0.411`$ gives $`2^{-176} + 2^{-170} + 2^{-150.75}`$. In row 4 no count and no power passes that of row 3. With Tail the sums are under $`2^{-150.7}`$ and $`2^{-151.9}`$.
- *Lemma 12M.* Outcome (a) is a union over $`\Lambda`$ lists, so $`\epsilon_{\mathrm{snd}} \lt 2^{-130.52}`$ or $`2^{-130.408}`$. Steps 1, 3 and 4 need each entry of $`\mathsf{wk}`$, $`\mathsf{X}`$ and $`\mathsf{uk}`$ in a list, which rule 3 gives. In step 5 the field $`\mathsf{Uc}`$ is $`\mathsf{V}'\mathsf{wk}^\ddagger + \Theta_2\,\mathsf{pack}_3`$ of the $`\ddagger`$ entries, with 0 at the unused places, plus $`\mathsf{e}_6^\ddagger`$, whose list holds all elements. The five inequalities read lengths $`\mathsf{len}`$ that are at most those of row 3. Step 6 needs row $`a`$ of $`(\mathsf{uk}, \mathsf{e}_1)`$ in one block and column $`b`$ of $`(\mathsf{tk}, \mathsf{e}_0)`$ in one block, at any width. Row 4 keeps the figures of row 3. In row 2 $`\mathsf{x}`$ is within $`2^{56.19}`$, $`\mathsf{y}`$ within $`2^{59.89} \lt \Upsilon`$, and $`\Upsilon\mathsf{x} - \mathsf{y}`$ within $`2^{116.71} \lt \mathsf{Q}_2`$. Step 7 has $`2^{157.81}`$ and $`2^{162.32}`$, or $`2^{155.81}`$ and $`2^{162.27}`$, below $`\mathsf{Q}_1/2`$.
- *Lemma 13.* With the tails and the term $`Q_{\mathrm{run}}^22^{-512}`$ of section 1 of EP, a run's part stays under $`\epsilon`$.
- *Lemma 8(c)′.* Each last weight of Table 2 is at most the next weight of its chain. A run has 1,388,032 small values, 727,870,920 table draws and 703,918,768 additions, or 2,488,832, 741,407,432 and 715,983,280. So $`\iota_{\mathrm{S}} \lt 2^{-73.86}`$ or $`2^{-73.82}`$.
- *Lemma 14M.* The norms are those of Table 4 of EM, read at $`d`$, at the norm 5.6 and on the row's lists, since its proof bounds each map root by root in the Frobenius norm. Each hint meets the precision of this table under the row's mask, and the part of a digit at $`k = 0`$ adds under $`2^{-31}`$. So all $`\sigma_0`$ and $`\sigma_\times`$ stay, only counts move, and $`\iota_{\mathrm{H}} \lt 2^{-80.4}`$ or $`2^{-79.6}`$. This gives $`\iota`$.
- *Lemmas 10M, 10′ and 18.* The widest mask is still $`\mathsf{lg}`$, a centre reads at most $`1{,}376\mathsf{n} \lt 2^{26}`$ normals, a run has under $`2^{26.8}`$ finite draws and a write of trapdoors under $`2^{26.9}`$. So the sums stay under those of row 3, inside $`Q_{\mathrm{run}}2^{-300}`$.
- *Lemma 15M.* E4 has one bit for each coefficient of the two triangles, and (B) sums over $`\Lambda - 2`$ projections. No hint and no value marked $`\dagger`$ reads an unused place.
- *Lemma 17M.* Game 4.5 takes $`k_1`$ samples for $`\mathsf{ca}`$ and two for each row of $`\mathsf{cm}`$, 32 or 126 in all, from $`\mathsf{MLWE}^{(1)}`$, with $`\mathsf{low}`$ as in Table 3 of EP. Stage 1 takes $`k_3 + 2k_2`$ samples and the guess among $`128Q_c`$ matrices. Stages 2, 3 and 4 go over the 2 columns of $`\mathsf{wk}`$, the $`k_1`$ rows of $`\mathsf{uk}`$ and the $`k_1`$ columns of $`\mathsf{tk}`$. Each is a secret of rank $`k_2`$ modulo $`\mathsf{Q}_2`$, under the rows of $`\mathsf{V}'`$, the $`k_2 + 1`$ columns of $`\mathsf{ka}`$ or its $`k_2`$ rows. Stage 5 takes one sample of $`\mathsf{MLWE}^{(1)}`$ for each $`\mathsf{A}_j`$. The readers of hard parts and the order of hops are those of row 3. Both directions give $`2(2 + 2k_1)`$ uses of $`\mathsf{MLWE}^{(2)}`$ and two of $`\mathsf{MLWE}^{(1)}`$, beside the one of Game 4.5.
- *Carries.* The proof of [Lemma 3 on forms](engine-carries-forms.md#3-blocks-modules-and-other-forms) reads the lemmas above and the hard sizes of honest runs at 128 parties. There the rest of $`\mathsf{Ko}`$ lies within $`2^{50.7}`$ or $`2^{49.8}`$, under half the gap, $`\Upsilon\,\mathsf{ms}`$ within $`2^{107.2} \lt \mathsf{Q}_2/2`$, and $`T\,\mathsf{sp}/\mathsf{Q}_1`$ within $`2^{-20}`$. Section 1 there serves histories that mix the forms.

The last two paragraphs of the proof of Theorem C′ read tasks, digests and the streams of section 1. Chain the hops as for Theorem M. $`\square`$

## 4. Proofs of Theorems 2 and 3

*Theorem 2.* Follow section 6 of BS. In Lemma J1 the interval masks of E4 have half-widths that are powers of 2 in row 2 and refuse no word, in row 4 they refuse with at most $`1/4`$ on 352,768 values, more than the ring's 16,384, and an element of degree 1,024 meets its cap of 3,072 words with chance under $`2^{-50000}`$. Lemma J2 reads the byte only through C1, which forms sizes, constants and names from it. In Lemma J3 a write is a hybrid over $`127 \cdot 2k_2`$ rows. Each step is module-LWE of rank $`k_3`$ with $`k_3`$ samples, which $`\mathsf{MLWE}^{(3)}`$ implies, and the cap on length fails with $`2^{-294}`$ for each 32 rows. Theorem 1 leads to Game 5. Lemmas J4 and J5 and Theorems A′ and B′ read slots, tosses and programs, and no ring of the engine. At the low digit 0, Lemmas J1 to J3, read with batches for blocks, [Lemma 1 (a) on forms](engine-carries-forms.md#2-unaided-moulin) and Theorem 1 give Game 5. Theorem B of MP and Theorem A of [the signing layer](moulin-signing.md) end the chain, as in section 4 of EM. $`\square`$

*Theorem 3.* BL reads row 3 in four ways.

1. It cites the lemmas with the letter M, Theorems C′ and 1′, Lemmas J1 to J5 and the order of bytes, which hold by the above and by Lemma 1. The test of rule 4 reads public values, with one outcome for each reply, and $`\mathsf{low}`$ and the dropped digits are functions of a field.
2. It counts draws, hints, streams, residues of the string, hops and rows of trapdoors. No such count passes that of row 3, so $`\iota^\circ \lt 2^{-73.2}`$, and the bounds on calls and on finite samplers stay.
3. A write of Game 4 there has $`128 \cdot 2k_2`$ rows, 4,096 or 9,728, which $`\mathsf{Trap}`$ covers. Item 1 of Lemma F3 asks the five inequalities of step 5 with honest values up to 100, and they keep 0.32 bit. Items 2 and 4 count $`2 \cdot 2k_2 + 1`$ hops at stage 1, and the hop for $`\mathsf{ck}`$ and stages 2 to 5 once in each direction, which gives $`\mathsf{Eng}^\circ`$. The tails $`2^{-150.7}`$ of row 2, paid twice, leave the added terms of a run under $`2^{-130.3}`$. In Lemma K2 an instance pays the tails once and loses under $`2^{-130.52}`$ or $`2^{-130.408}`$, so under $`\epsilon`$.
4. Theorem S names the bytes that share a row's names: row 2 shares them with 0x20, and row 4 with 0x40. $`\square`$

## 5. Bytes

| Row | fixed part | 2 of 3 | 17 of 25 | 67 of 100 | first signature | by carries, 17 of 25: later; first | key generation; resharing |
|-|-|-|-|-|-|-|-|
| 2 | 16.5 | 1.88 (1.68) | 1.96 (1.73) | 2.25 (1.99) | 262 | 1.71; 229 | 21; 20 |
| 3 | 60.2 | 2.19 (1.96) | 2.28 (2.02) | 2.62 (2.31) | 306 | 2.04; 272 | 67; 63 |
| 4 | 31.4 | 1.99 (1.77) | 2.07 (1.83) | 2.37 (2.09) | 277 | 1.82; 243 | 37; 35 |

**Table 4.** MB that one party sends, by the count of [Table 5 of BS](block-sessions.md#7-what-it-costs) at each row's own rate of failed checks. The three columns on sizes give a later signature from blocks, in brackets with the centred row. The last three are at 17 of 25, and resharing is for an old party.<sup>[computed](../code/calc/variants/engine_sizes.py), at the attempts given there</sup>

A party's own checks end a session with chance under $`2.21 \cdot 10^{-4}`$ in row 2 and $`1.35 \cdot 10^{-4}`$ in row 4. The bounds of E1 and E5 on sums keep nine widths of the masks, as in row 3. At the low digit 0 and 17 of 25, carries give 25.3 MB for a first signature from a batch of 4 and 3.97 for a later one from batches of 32 in row 2, and 40.8 and 4.79 in row 4.<sup>[computed](../code/calc/variants/engine_sizes.py)</sup>

## 6. What the rules are for, and limits

Rule 3, rule 4 and the row's digit in each name each guard against a particular fault. Rule 3 closes a way for $`\mathsf{Ko}`$ to reveal the engine's secrets, rule 4 makes the proof of Lemma 4M possible, and the digit separates the streams of different rows.

- *Rule 3.* A row or column held by no block may carry an entry larger than the mask and the cut of $`\mathsf{Ko}`$ (44 bits in row 2 and 43 bits in row 4), such as $`2^{45}`$ in row 2 or $`2^{44}`$ in row 4. In that case $`\mathsf{Ko}`$ reveals entries of $`\mathsf{sk}`$ or a column of $`\mathsf{uk}`$, as [Table 7 of EM](moulin-engine-modules.md#11-what-dropped-rules-give-away) records. That is why row 4 needs its short last block. In both rows, the projection of a block of 16 goes over the precision that Table 4 of EM gives it under its mask.
- *Rule 4.* Should the rest be free, the cross-multiplied difference in Lemma 4M no longer lies below $`\mathsf{Q}_2`$, and the proof of the lemma breaks down.
- *The digit in each name.* Were the names those of row 3, row 2 would read one stream in two rings, and the naming that Theorem S imposes on row 4 would have to precede each read by a key of row 3.

The limits, in order of importance:

- *Levels.* Row 2 has the same dimensions, moduli and noise as the engine's and the escrow's rows in [the table of instances](../security/margins.md#instances), set against losses of 70.2, 94 and 34 bits at the caps, with $`2^{23.3}`$ scalar samples at 164 bits as in row 3. Row 4 keeps those of the escrow's row. Its first two problems are of dimension 13,312 at 164 bits and 9,728 at 118 bits, against losses of 65.6 and 71.8 bits, and cost [302 and 308 bits in gates](../code/calc/margins/quoted.py); no level is claimed. Its escrow loses 94 and 36 bits. All these losses are those of Theorem 2, before the factor $`Q_{\mathrm{kg}}`$. Under adaptive corruption, $`\mathsf{Eng}^\circ`$ of Theorem 3 at $`Q_{\mathrm{one}} = Q_{\mathrm{run}}`$ raises the loss of 94 bits to 100.0 in row 2, as on the ring in [Table F2 of BL](block-sessions-lifts.md#2-adaptive-corruption), and to 101.3 in row 4, and that of 65.6 bits to 66.<sup>[computed](../code/calc/terms/merge_trees.py)</sup>
- A host on another order of bytes counts as corrupt.
- The constants are one joint fit, with the small margins named in [section 3 of EM](moulin-engine-modules.md#3-constants), and [the script](../code/calc/variants/engine_sizes.py) checks them on each row. The limits stated in BS and BL also apply.
- Of the order of bytes, the script tests orders and ranges only.
- No Lean theorem covers these rows, and no crate implements them. [A prototype](../code/prototypes/moulin-modules) runs them.
