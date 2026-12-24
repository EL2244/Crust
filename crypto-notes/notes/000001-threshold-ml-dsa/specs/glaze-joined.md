# Glaze in its joined form: specification

This file specifies the joined form of Glaze by listing what it changes in [Glaze's specification](glaze.md) and [its centred row](glaze-centred.md). That form combines in one signer the cheaper parts of Glaze, which are a shorter proof, links computed inside the engine, challenges from the coordinator, wider steering and a widened latent. The file lays down the rows and the numbers derived from them, the key tests and the hedge, the values drawn from the toss, the steering rule SteerJ, the argument, the program of the pool, the signing steps and the duties of the caller. [The page](../ideas/test-hidden/glaze-joined.md) gives the idea and [the proof](../proofs/glaze-joined.md) the security argument.

[The proof](../proofs/glaze-joined.md) covers these steps for a dealt key and for key generation in five rounds ([also on several descriptions](../proofs/glaze-lasting-second.md#4-proof-of-theorem-1)). The proofs for [the centred row](../proofs/glaze-centred.md), [counted rows](../proofs/glaze-counted.md), [the grid nonce](../proofs/glaze-grid-nonce.md), [small groups](../proofs/glaze-groups.md), [the lean statement](../proofs/glaze-lean.md), [the menu](../proofs/glaze-menu.md) and [the shaped form](../proofs/glaze-shaped.md) use the definitions in this file. [Glaze on a lasting engine key](glaze-lasting.md) takes its keys, rows, nonces, scores, rotations and steering from here, and [a further file](glaze-joined-forms.md) gives forms against quantum queries, cloned processes and adaptive corruption.

The *host* of a party is the machine with one store that runs it, with all parties and processes that use this store ([Table D of Glaze's proof](../proofs/glaze.md#the-deal-the-reservation-and-the-coordinator)).

## 1. What changes

In this file, "section G7" refers to section 7 of Glaze's specification and "section C3" to section 3 of the centred row, and similarly for other numbers. The conventions of those files apply here. H_name denotes the hash under the label glaze-joined/name.

Digests have 64 bytes, except those of the argument, which have 48 and are written H48. In a message an element of $`\mathbb{F}_P`$ takes 44 bits, packed with no gap, and a value of $`P`$ or more is refused. Each packed value goes lowest bit first. Unused bits at the end of a field are zero, and a reader refuses a field where they are not. In a hash or a message, a party takes 2 bytes, a block takes 4 and the place $`k`$ of an attempt in its block takes 2, unless a line names another length. Everything that this file does not name is as it is in those two files.

| Where | Change | Here |
|-|-|-|
| G3, C2, rows | rows of their own, with a widening, a slack, a comb and a scale | 2 |
| G5, C3, key check | the same program, on other numbers | 3 |
| G6, nonce and score | the widened centre and the square of the radius | 3 |
| G4, rotation | one for each party and block, rounded at 13 bits | 3 |
| G8, C5, steering | 32 centrings and 1,024 points; the coordinator steers, and a party steers only the attempt that is called | 4 |
| G10, argument | one polynomial, bits under bit masks, no salts in the tree, a test of shortness, a key block | 5 |
| G7, pool | no MACs; List, Toss and Link run inside the engine's session, with one link for four attempts | 6 |
| G9, session | one digest at Reveal, sent challenges, $`T - 1`$ verifiers, responses modulo $`2^{20} - 3`$ | 7 |

The joined form adds no round after the message, and a pool has $`n + 10`$ rounds in place of $`n + 14`$. A key takes this form when it is dealt or generated, and never later: no row of this file joins the list of a key that was dealt for the rows of C2, and no row of C2 joins a list of this file.

[The crate](../code/glaze/joined) implements every section, and its tests include the deal for $`N \gt T`$. The combination with key generation is in [Glaze's key generation crate](../code/glaze/keygen), behind a feature flag.

## 2. Rows

A row of the joined form has the columns of section C2 and four more: the widening $`m_1`$, the reserve $`D_0`$, the slack of the proved score and the points of the comb. All rows are centred, with cells of 11 bits, $`W = 3.5`$, 32 centrings and 10 moves. Table 1 lists all rows. [A program checks the proof's conditions on each row](../code/calc/variants/glaze_joined_rows.py).

| row | format, key widths | $`T`$ of $`N`$ | $`T'`$ | dev1 | dev2 | dev0 | $`B`$ | $`m_1`$ | $`D_0`$ | slack | $`\Lambda`$ | chain $`n`$ | $`K_b`$ | comb | bar |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| 201 | 87, (1.0, 0.663) | 7 of 10 | 7 | 97,500 | 24,000 | 50,000 | 4,646 | 160 | 164 | 911 | 1,141 | 9 | 3 | 128 | 1,008 |
| 202 | | 13 of 19 | 13 | 105,000 | 25,500 | 50,000 | 6,497 | 160 | 162 | 1,167 | 2,196 | 12 | 9 | 128 | 988 |
| 203 | | 17 of 25 | 17 | 107,500 | 26,500 | 55,000 | 7,438 | 157 | 160 | 1,305 | 2,883 | 14 | 18 | 128 | 958 |
| 204 | | 13 of 19 | 19 | 102,500 | 24,500 | 55,000 | 3,299 | 67 | 0 | 746 | 1,354 | 10 | 4 | 128 | 1,000 |
| 205 | | 17 of 25 | 25 | 102,500 | 24,500 | 50,000 | 3,670 | 62 | 0 | 788 | 1,733 | 11 | 6 | 128 | 1,000 |
| 206 | | 17 of 17 | 17 | 100,000 | 25,000 | 50,000 | 5,013 | 106 | 161 | 959 | 1,945 | 11 | 7 | 128 | 996 |
| 207 | | 5 of 5 | 5 | 95,000 | 23,500 | 45,000 | 3,146 | 129 | 163 | 730 | 647 | 8 | 2 | 128 | 1,010 |
| 211 | 65, (7.2, 1.475) | 7 of 10 | 7 | 117,500 | 27,000 | 55,000 | 9,225 | 320 | 163 | 1,577 | 2,262 | 13 | 10 | 128 | 988 |
| 212 | | 13 of 19 | 13 | 130,000 | 29,500 | 60,000 | 12,893 | 321 | 260 | 2,145 | 4,335 | 18 | 79 | 64 | 895 |
| 213 | | 17 of 25 | 17 | 135,000 | 31,000 | 60,000 | 14,828 | 315 | 0 | 2,450 | 5,692 | 22 | 306 | 64 | 795 |
| 214 | | 17 of 25 | 25 | 125,000 | 28,500 | 55,000 | 7,328 | 126 | 0 | 1,288 | 3,436 | 16 | 32 | 64 | 946 |
| 221 | 87, (0.7, 0.45) | 17 of 25 | 17 | 102,500 | 25,000 | 55,000 | 5,480 | 115 | 161 | 1,023 | 2,128 | 12 | 9 | 128 | 996 |
| 222 | | 13 of 19 | 13 | 100,000 | 24,500 | 50,000 | 4,745 | 117 | 162 | 923 | 1,606 | 10 | 5 | 128 | 1,000 |
| 223 | | 7 of 10 | 7 | 97,500 | 23,500 | 50,000 | 3,429 | 118 | 163 | 761 | 842 | 8 | 2 | 128 | 1,010 |
| 225 | | 17 of 25 | 25 | 100,000 | 24,000 | 50,000 | 2,556 | 44 | 0 | 670 | 1,212 | 9 | 3 | 128 | 1,008 |

**Table 1.** Units: $`B`$ is in $`10^{-5}`$, $`D_0`$ in $`10^{-4}`$, the slack in millions of units and $`\Lambda`$ in thousandths of a nat. The bar counts passes among 1,024 trials. Keys for $`N \gt T`$ take the variances of [Glaze's Table 3a](../proofs/glaze.md#theorem), in units of the squares of the widths. Where $`D_0 = 0`$, the condition on $`\kappa`$ gives the reserve. The rows at widths (0.7, 0.45) take a narrower key, with [an assumption, a margin and a loss of its own](../proofs/glaze-joined.md#a-narrower-key).

| row | 201 | 202 | 203 | 204 | 205 | 206 | 207 | 211 | 212 | 213 | 214 | 221 | 222 | 223 | 225 |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| $`m_0`$ | 19 | 27 | 30 | 14 | 15 | 21 | 13 | 38 | 52 | 60 | 30 | 23 | 20 | 14 | 11 |
| $`b`$ | 44,389 | 43,682 | 45,008 | 42,776 | 44,415 | 43,334 | 43,930 | 44,069 | 45,009 | 44,862 | 44,342 | 43,252 | 43,068 | 44,462 | 42,181 |
| $`N_1`$ | 1,100,565 | 1,083,036 | 1,115,912 | 1,060,573 | 1,101,209 | 1,074,407 | 1,089,184 | 1,092,631 | 1,115,937 | 1,112,292 | 1,099,399 | 1,072,374 | 1,067,812 | 1,102,375 | 1,045,820 |
| blocks of a full pool | 5,461 | 5,461 | 2,730 | 4,096 | 5,461 | 4,681 | 8,192 | 4,915 | 622 | 160 | 1,536 | 5,461 | 3,276 | 8,192 | 5,461 |

**Table 2.** Numbers that follow from each row. A *full pool* fills up to four groups of 16,384 coins with whole blocks: as many groups as keep it within the caps of section 6 and at 5,500 blocks or fewer, and at least one ([the program on rows](../code/calc/variants/glaze_joined_rows.py) gives the layout of each). A caller may take any count of blocks within the caps of section 6.

```text
Follow(row), in exact integers:   div, mul_div and "/" cut toward zero;   ms(a, b, s) = a b / 2^s to the nearest, a half away from zero;   down(x, s) = (x + 2^(s-1)) >> s
 LN2 = 12786308645202655660 and LN2W = 58966440806378323534486035691038621100     (ln 2 at 64 and 126 bits)
 m0 = ceil(4017 B / 10^6);   S = div(6 2^21 2^64, m0 LN2);   invS = mul_div(LN2W, m0, 6 2^21);   b = (S B // 10^5) >> 64;   N1 = ceil(25,998,000 b / 2^20)
 with 120 bits after the point (one = 2^120):
   t = mul_div(LN2W, m1, 3 2^22);   root = isqrt((one + t) one);   Bq = (b invS) >> 6;   B2 = ms(Bq, Bq, 120)
   L = the sum over i = 1..16 of (-1)^(i+1) (p_i / i), with p_1 = t and p_(i+1) = ms(p_i, t, 120)
   Ct = 257 (L / 2) - mul_div(B2, one, one + t) / 2;   room = mul_div(B2 - mul_div(one, D0^2, 10^8), one, one + t) >> 56
 C = down(Ct, 56) in units, rounded as level is in G3;   half_t = down(t, 25) and root96 = down(root, 24), at 96 bits;   lift = down(B2 / 2 + Ct, 40), at 80 bits
 for the key check:  S' = ms(S, root, 120);   invS' = mul_div(invS, one, root);   half_B2' = (room + 2^72 // 10^6) / 2
 cell, the variances, level, window and far are those of G3 and C2
record (216 bytes) = number, format (65 or 87), both widths in thousandths, T, N, T', 11, dev1, dev2, dev0, B, m1, D0, slack in units, Lambda, n, K_b,
                     comb, 5, 10, bar, m0, b, C, N1, far;   8 bytes each
```

All steps read $`B`$ as $`b/S`$, and $`t = 2^{21}u_0m_1`$.

## 3. Keys, nonce, score and rotation

**List, deal and entries** are those of section C3, with the rows of Table 1, all of one class. CheckList admits no other rows except those for [keys on small groups](glaze-groups.md). The seed of a deal is H_deal-list on three parts: 32 fresh bytes, the records joined, and the sets joined, 4 bytes each with no count.

Each party also gets an *own key* of 32 bytes. It sits at the party's own place among its pair keys, and once the dealer has erased its values nobody else holds it. For $`N = T`$, the stream H_deal on the 64 bytes of the seed gives, in this order, the $`N`$ pieces, then $`\rho`$, then 32 bytes $`K_{il}`$ for each $`i \le l`$, where $`K_{ii}`$ is the own key. For $`N \gt T`$, the own key is 32 fresh bytes.

The digest of an entry is H_entry(g, the version 1 and the party (1 byte each), record, set, D, share, rest, kappa, the keys of the members of the set by place, the own key among them), on ten parts with the lengths of C3. An entry has no field for the version, so the test that C3 makes on that field does not apply.

A build that changes the layout of an entry, or a test of the load such as KeyCheck, raises the version. An older entry then fails its digest on that build, and no stop is written. No call forms the digest anew, so such a key signs only on a build of its own version, or is dealt again. A load from a store with a test of its own, as after key generation or on small groups, reads no digest, and so no version.

The following tests join those of C3.

- The dealer refuses unless the scaled shares of a set lie under $`2^{40}`$ and sum over the integers to $`D(\mathbf{s} + \mathbf{u}_0)`$, for a vector $`\mathbf{s}`$ with entries in $`[-2^{13}, 2^{13})`$ whose image is $`\mathbf{t}`$.
- An entry holds the scaled share as its centred residue modulo $`p'`$ (section 7). A load refuses any other value. At $`N = T`$ it also refuses a share that is not the rest. Dealer and load refuse a scale other than the D of section C3. A share kept modulo $`q`$ would show its signs or its wraps in the releases.
- The dealer refuses unless two conditions hold: each pair key within the set is equal at both ends, and all keys that the members hold, own keys and keys toward parties outside the set included, are nonzero and distinct. A load tests that its keys within the set, the own key included, are nonzero and distinct. It also tests that the own key differs from the party's keys with all other parties, those outside the set included. A load lets through a pair key toward a party outside the set that is zero or equals another pair key, and its key never reads such a key.
- After KeyCheck, dealer and load refuse a rest whose squared length on a part of $`j`$ polynomials is under (256 j (w D)^2 v // 10^9) // 2. Here w is the width in thousandths. The factor v is 1,856 at 7 of 10; 2,246 and 389 for 13 and 19 signers at 13 of 19; 2,402 and 353 for 17 and 25 signers at 17 of 25; and 1,000 at $`N = T`$. An honest rest fails with probability under $`2^{-170}`$ on a part, or under $`2^{-162}`$ on row 223.<sup>[computed](../code/calc/variants/glaze_keygen_joined.py) for $`N \gt T`$, and [at <i>N</i> = <i>T</i>](../code/calc/variants/glaze_joined_fault_tests.py)</sup>
- On a recentred class the dealer also refuses a key $`\mathbf{s}`$ whose squared length on a part of j polynomials of width w (in thousandths) is under 256 j w^2 // 20,000, half its mean at the variance 100 rho^2. The test reads whole parts, so noise that is missing on a few polynomials passes.

These tests find faults, but not every fault. They miss a false rest of about the true length, such as two swapped rests. They also miss shares kept modulo $`q`$ with the last one formed by difference, which show all 3,840 signs of an honest share to $`T - 1`$ cheaters that hold the last one.<sup>[measured](../code/experiments/attacks-glaze/tests/joined_deal.rs) at 7 of 10</sup> At $`N \gt T`$ two swapped shares pass too, and the second seal of section 8 does not see them. A swap between an honest party and a cheater can give the cheaters the key with no signature. This holds on some lists of only four sets as well, since the cheaters solve the missing share from their other entries.<sup>[measured](../code/experiments/attacks-glaze/tests/joined_deal.rs) at 7 of 10, 13 of 19 and 17 of 25</sup>

Only the dealer's test on a recentred class bounds $`\mathbf{s}`$ from below, and no load does. A $`\mathbf{u}_0`$ with somewhat too little noise passes this test and gives a shorter key. A dealer that skips the test can deal a $`\mathbf{u}_0`$ with no noise, which gives the key zero, and no load refuses the entries. A deal takes no hedge, and a deal on known bytes gives a known key. The deal for $`N = T`$ refuses bytes that are all zero. The pieces and keys of the vectors at row 207 are dealt on such bytes, by the steps behind this test. At row 211, such bytes give the seed of the tests' deal.

**The key check** is the KeyCheck of section C3, with three substitutions: S' in place of S, half_B2' in place of half_B2, and the row's $`b`$ in (K3). So it tests $`(1 + t)\Gamma`$ in both conditions that hold $`\Gamma`$, and it takes the row's $`D_0`$. A load runs it again, as in section C3.

**Key generation.** For $`N \gt T`$, a key may come from [Glaze's key generation](glaze-keygen.md) on a description of version 2, which names rows of Table 1 with $`N \gt T`$. Three things there follow this file:

- CheckList, the records in cd, the numbers of KeyCheck and the test on the length of a rest (which round 3 also runs) are those of this file;
- the byte for the level is 192;
- the scaled share is kept modulo $`p'`$ in place of $`q`$.

Keys gives the tested values of this section, the pair keys and an own key that hashes kid, the party and all $`N - 1`$ pair keys of the body. A store of version 1 never serves these rows: its check was on other numbers, and at 17 of 25 its share modulo $`q`$ can show wraps in a release. A key has one version for life, since all names of a run hash the description.

**The hedge.** Each call of a signer that takes fresh bytes reads them through hedge(step, request, bytes) = H_hedge(own key, g, party (2 bytes), step (1 byte), request, bytes). It refuses bytes that are all zero. On uniform bytes the proof assumes nothing of the own key. On known or chosen bytes of starts and calls it [holds](../proofs/glaze-lasting-repeats.md#2-chosen-bytes) for classical queries, while this key stays secret and no count repeats.

**Nonce and score.** Steps 4 and 5 of section G6 read $`\kappa/S'`$ for $`\kappa`$, in $`\kappa^{-1}`$ and in $`\varphi`$ (with invS'), and each coefficient of $`\kappa^{-1}`$ then becomes ms(., root96, 96). So the centre is $`(1 + t)X\kappa^{-1}\mathbf{g}_0`$.

A build that omits the widening in $`\varphi`$ or in $`\kappa^{-1}`$ still produces valid signatures, and its releases reveal the rest. On toy instances running Glaze's rows with $`t = 0.02`$ at 8 of 8, both such builds made 200 valid signatures, with the variance along the multiples of the rest off by −0.042 and +0.018;<sup>[measured](../code/calc/variants/glaze_shaped_signs.py)</sup> on small rows, 300 releases revealed the line of the rest.<sup>[measured](../code/calc/variants/glaze_shaped_inputs.py)</sup> No proof inside the protocol checks the nonce. The vectors of section 9 reach both values only through draws in the crate's order, and [a test of the crate](../code/glaze/joined/tests/keys.rs) compares them with their formulas. On rows 211 to 214 [a refinement proof](../lean/ties/Refine/GlazeJoined/Proof/Widens.lean "Refine.GlazeJoined.Model.widens") shows that the crate's two values are those of the programs in the Lean model.

The score is that of G6 on the scale $`S`$, plus lift and less ms(mul(rho << 16, rho), half_t, 96), at 80 bits and before the dither. This is $`-\langle\mathbf{k}, \mathbf{g}\rangle - t\varrho^2/2 + C_t`$.

**The toss** (section 6) gives these values.

```text
lambda'_(p,j)  = 16 draws below(P) of H_link(toss), by place p and then j;   Upsilon of party i = 4 rows of 128 draws below(P) of H_tie(toss, i (2 bytes))
shifts of (i, a) = the first two bytes of H_shifts(toss, i (2 bytes), a (4 bytes)), each mod 32
rotation of (i, b) = the rotation of G4, under its label glaze/rotation, on the 64 bytes of H_rotations(toss), with i and b in 8 bytes each
O~ = the matrix of G4's second program before its last step, plus a word of 4 bytes mod 2^27 of H_rotation-round(toss, i (2 bytes), b (4 bytes))
     for each entry, by rows, shifted down by 27 bits
```

All attempts of a block use the block's one rotation.

## 4. Steering

The file, Centre and Make are those of sections C4, C5 and C6. The rule SteerJ keeps steps 1 and 4 of SteerC.

```text
 2  r_0 as in SteerC;   r_1 = (dev2 * 24 // 10) >> 6;   t' = (t0 + 32) >> 6
 3  as in SteerC, for b = 0..31
 5  near = the ten places of largest |lo|, in falling order of |lo|, the lower place first at a tie
 6  for choice = 0..1023:   m = 0, but at near_n where bit n of choice is 1:  m = 1 if lo >= 0, else -1
        w1 = hi + m mod 16;   ctilde = H(mu || w1Encode(w1));   c = SampleInBall(ctilde);   go on to the next choice unless c is admissible
        y = (lo >> 6) - 8184 m + c t';   g = 4092 - |y|;   a = max(r_1 - |g|, 0)
        score = the sum over all 256 k places of a^2 if g >= 0, else 2 r_1^2 - a^2
        if x[0][0] mod 256 = 0, stop at this first admissible choice
 7  the pick is the first choice of least score, with U, w1, ctilde and its score;   with no admissible choice the attempt is void
```

All sums are exact: y fits 16 bits, and a sum over 128 places fits 31. A build may stop a sum once it reaches the least sum so far. Rate runs SteerJ in place of SteerC. It has 1,024 trials, each on H_rate(bd, record, r in 2 bytes), with pd = H_rate-picks(all picks as one part). Install is that of C6, on the rows of the key's list.

The dealer, Install and the call that builds a group each refuse:

- a $`\mathbf{t}_1`$ or $`\mathbf{t}_0`$ that does not have $`k`$ polynomials;
- an entry of $`\mathbf{t}_0`$ outside $`(-4096, 4096]`$.

The dealer and the call that builds a group also refuse an entry of $`\mathbf{u}_0`$ of size $`2^{36}`$ or more.

A group takes only tables of its own $`\mathbf{t}_0`$. The name sn is the row's number and H_steer-name(record, bd, pd).

## 5. The argument

The argument keeps the commitment of section G10 ([pcs.rs](../code/glaze/proof/src/pcs.rs)), with no salt in the leaves of its tree, and changes what stands on it.

A *block* commits to a matrix of *places* in rows of 17. Place $`i`$ lies in row i // 17 and column i mod 17. A row takes its 17 values at the points $`1, \dots, 17`$ and five random values at $`18, \dots, 22`$, so it has degree 21. The polynomials are, in this order:

1. the *blind*, of degree 21 with uniform coefficients, which no constraint reads;
2. the rows;
3. five masks of degree 58, whose values at $`1, \dots, 17`$ sum to zero.

| | rows | layers | columns | columns of a layer | $`d_0`$ | constraints |
|-|-|-|-|-|-|-|
| a block | 49 | 2 | 70 | 35 | 55 | 434 |
| the key block | 76 | 3 | 97 | 33 | 53 | 1,290 |

**Table 3.** Both layouts have $`2^{14}`$ leaves, 21 positions, 17 polynomials in the degree test, 5 points and 5 combinations. A column holds 17 + 5 coefficients, and a mask takes four columns.

**Conventions.** Here str and num are encode_string and left_encode, and el(v) writes each element in 8 bytes. Fp reads 6 bytes, keeps the low 44 bits and draws again at $`P`$ or above. Here and in section 6, a hash that shows str takes its other parts with no lengths. A *context* ctx names a block (section 6). A transcript is the sponge of its label. It takes bytes as str(tag) str(bytes), elements as str(tag) num(count) el(v) and a number as str(tag) num(n). The stream stream(tag) is a copy of the transcript with str("challenge") str(tag).

```text
leaf of the tree = H48_tree-leaf(str(length of ctx in 1 byte, ctx and zeros, 137 bytes in all), position (4 bytes), el(values));   node = H48_tree-node(left, right), with no lengths
degree test      = 17 rows of 22 values Fp for each layer (44 or 66), from H_degree-test(str ctx, str root);   block digest = H48_block-digest(str ctx, root, el(test))
cap              = the 512 nodes at height 5, which the prover keeps
draws, in order, from H_block-coins(str ctx, str seed):
  a block:        27 bytes for the 215 bit masks (mask i is bit i mod 8 of byte i // 8);   Fp for each place from 132 to 832 that is no bit
  the key block:  Fp for the places 1,290 and 1,291
  both:           22 coefficients of the blind;   5 values for each row;   59 coefficients for each mask, less the mean of its values at 1..17
                  on the constant;   the draws of the commitment
salt of leaf a   = 32 bytes of H_leaf-salt(str ctx, str seed, str(a in 8 bytes));   leaf digest = H48_leaf(str ctx, a in 8 bytes, salt, el(267 values))
```

**The commitment.** Let a layout have rows of $`\mathsf{w}`$ places, $`n`$ points, $`q_0`$ positions and layers of $`n_{\rm c}`$ columns, with rows of degree $`\mathsf{w} + n - 1`$ and masks of degree $`3\mathsf{w} + 2n - 3`$, and put $`s = \mathsf{w} - n + 2`$. Here $`\mathsf{w} = 17`$, $`n = 5`$, $`q_0 = 21`$ and $`s = 14`$. These letters hold for this passage only. A column has the entries $`0, \dots, \mathsf{w} + n - 1`$, its value at $`e`$ is the sum over $`i`$ of $`e^i`$ times entry $`i`$, and coefficients go from the lowest.

- *Columns.* The blind and each row fill one column with their coefficients. A mask fills four. Its column $`c \le 2`$ takes the coefficients $`c\mathsf{w}, \dots, c\mathsf{w} + \mathsf{w} - 1`$ at the entries from 0, and its column 3 takes the others at the entries from $`s`$. Zero columns fill up the last layer.
- *Overlaps.* Mask by mask, for $`c = 1, 2, 3`$ and within it for $`i = 0, \dots, n - 1`$, draw one value. Add it to entry $`\mathsf{w} + i`$ of column $`c - 1`$, and subtract it from entry $`i`$ of column $`c`$, or from entry $`s + i`$ at $`c = 3`$. So the value of a mask at $`e`$ is the sum of the values of its columns times $`1`$, $`e^{\mathsf{w}}`$, $`e^{2\mathsf{w}}`$ and $`e^{3\mathsf{w} - s}`$.
- *Tree rows.* Layer $`k`$ holds the columns $`kn_{\rm c}, \dots, (k + 1)n_{\rm c} - 1`$. Layer by layer, and within a layer for $`i = 0, \dots, \mathsf{w} + n - 1`$, tree row $`i`$ takes entry $`i`$ of these columns at the points $`1, \dots, n_{\rm c}`$ and $`q_0`$ drawn values at the next $`q_0`$ points. The masks of the degree test come last, each drawn as $`n_{\rm c} + q_0`$ coefficients. Overlaps, these values and these masks are the draws of the commitment, in this order.
- *Leaf and test.* A leaf holds the values at its point of all tree rows and then of the masks of the test. Polynomial $`j`$ of the test is mask $`j`$ plus the sum of the tree rows under row $`j`$ of the coefficients, and the test lists these polynomials by their coefficients.
- *Opening.* Values go by point and then by column, with no zero column. Masked values go by point $`e`$, then by layer, then by $`t \lt q_0`$: each is the sum over $`i`$ of $`e^i`$ times drawn value $`t`$ of tree row $`i`$. Columns go by position and then by layer, and hold the values of the tree rows $`i \lt \mathsf{w}`$. The verifier forms the other $`n`$ from values and masked values, and the masks from the test. Nodes go by height from the leaves, and within a height by rising place: each sibling that the known nodes do not give.

**Places.** A *held* entry is the committed value itself. A *masked* entry is the committed uniform value plus a difference that is sent. At the place of a bit, the block holds a uniform bit $`u`$ and the prover sends $`d`$ = bit xor $`u`$. The constraints read the bit as $`d + (1 - 2d)u`$.

| Places | Entries | Kind |
|-|-|-|
| 0 to 127; 128 to 131 | $`\hat\kappa`$; $`\nu`$ | held |
| 272 to 528; 271, 134; 264 to 267; 529 to 532 | $`\mathbf{a}`$; $`j`$, $`j'`$; $`E_0, \dots, E_3`$; $`\mu`$ | masked, in the leaf, in this order |
| 533 to 602 | $`\mathsf{y}`$ | masked, before the matrix of the test |
| 136 to 263; 132, 133, 268, 269, 270 | $`\hat\phi`$; $`\varsigma`$, $`r`$, $`f'`$, $`n_1`$, top | masked, after the test, in this order |
| 603 to 817 | gap 17, $`H`$ 63, two ends of the radius 13 each, $`x`$ 17, $`x'`$ 17, $`n_1`$ 22, $`n_0`$ 20, slack 33 | bits |
| 135; 818 to 832 | spare | held, uniform, in no constraint |

**Table 4.** The 833 places of a block. Here $`\zeta_j = \psi^{2j + 1}`$ for $`\psi = 148483674554^{256}`$, of order 512, and $`\hat\kappa_j = \kappa(\zeta_j)`$ for $`j \lt 128`$. The number 148483674554 has order $`2^{17}`$, and the points of the tree take its eighth power $`w`$ as the root of order $`2^{14}`$: leaf $`p`$ has the point $`7^{1000003}w^{e}`$ with $`e`$ = 512 (p mod 32) + p // 32.

A range $`[0, R]`$ gives bit $`i`$ the weight w_i = (R + 2^i) // 2^(i+1), and [X] is the weighted sum of the bits of X. For $`n`$ bits $`R = 2^n - 1`$, but $`R = 2N_1`$ for $`n_1`$ and $`R = 2 \cdot \mathrm{slack}`$ for the slack. To split $`x`$, go up from $`i = 0`$: the bit is 1 if w_i > 0 and x >= w_i, and then w_i is taken off. The value is in range if nothing is left.

```text
Constraints of a block, in the order of their coefficients;   back(s) = (s - delta) mod 32, back'(u) = (u - delta') mod 32;   (f0, f') = O~ a
 0..214    u^2 = u at each bit                                   215       |a|^2 + [gap] = 4101^2
 216       sum of H = 1                                          217       top = sum over u of H_(31+u)
 218       sum over s < 31 of back(s) H_s + back(31) top = j     219       sum over u of back'(u) H_(31+u) = j' top
 220, 221  r - sum LOW_s H_s = [.];   sum HIGH_s H_s - r = [.]
 222       sum over j of c(zeta_j) c(1/zeta_j) kappa^_j^2 / 128 + varsigma^2 + [x] = b^2           223   2 varsigma = [x] + [x']
 224..351  phi^_j = (c(zeta_j) f0(1/zeta_j) + c(1/zeta_j) f0(zeta_j)) / 256                        352   f' = row 256 of O~ times a
 353       sum kappa^_j phi^_j + varsigma f' = 2^20 n1 + [n0] - 2^19                               354   n1 = [n1] - N1
 355       o - E_(a mod 4) - C + m0 r n1 + m1 r^2 = [slack] - slack
 356..359  mu_j + sum over p of lambda'_(p,j) E_p = l_j          360..363  nu_j + sum over i of Upsilon_(j,i) kappa^_i = t_j
 364..433  y_j + (G a)_j = z_j
Witness:   varsigma = isqrt(b^2 - |kappa c|^2);   n1 = (<k, f> + 2^19) >> 20, with k = (kappa c, varsigma);   r = rho rounded at 10 bits
Both sides refuse unless 0 < m0 < 2^7, 0 <= m1 < 2^11, 0 < b <= 45,200, |C| < 2^40, 0 < slack < 2^32, 0 < N1 <= 1,120,700,
           both shifts are below 32, and c has entries in {-1, 0, 1}

Proof(statement, block, leaf values, r, fresh bytes), on the transcript glaze-joined/proof:
 1  test all ranges, the link and the tie, open one verdict, and refuse at a miss
 2  take context, block (its digest), binding, attempt, row (m0, m1, b, C, slack, N1), challenge (256 bytes), rotation (2 bytes an entry, by rows),
    shifts;   for j < 4: lambda (lambda'_(j,0..3)), upsilon (row j);   tie, score, link, leaf, salt
 3  the test: on a copy take "masked y" and read G from stream("matrix");   keep the copy of the kept trial
 4  take z (as residues), later, bits (one byte each);   gamma = 5 rows of Fp, one value for each constraint, from stream("combinations")
 5  Q_k = mask_k + the sum, over rows and pairs of rows, of a weight polynomial of degree 16 times the row or the product, where the weights at 1..17
    are those of the constraints under row k of gamma, and a row is the committed row plus the polynomial of degree 21 that takes the sent
    differences of its masked places at 1..17 (0 at a held, spare or bit place) and 0 at 18..22;
    for each k in turn take "polynomial", the 58 coefficients 1..58 of Q_k
    (the constant follows, since the values at 1..17 sum to the combined right sides)
 6  d = 64 bytes of stream("work");   the least counter for which H_points(d, counter in 8 bytes), with no lengths, begins with 4 bytes whose low 8 bits are zero;
    its next bytes give 5 distinct points Fp of 2^20 or more;   take counter, values (all 5 x 70), "masked values"
 7  the same with H_positions and 14 bits;   21 distinct positions, 4 bytes mod 2^14 each, sorted;   the prover refuses at a counter of 2^24, in both steps
Wire:  root 48 bytes | test 952 | leaf 267 | salt 32 bytes | masked y 70 | z + 2^25 in 26 bits each | later 133 | 215 bits | Q 5 x 58 | counter 32 bits
       | values 5 x 65, by point, with no first column of a mask | masked values 210 | counter 32 bits | columns 21 x 34 | nodes, 48 bytes each
```

A constraint enters as its left side less its right side, as written here and with no other factor. Its terms with no entry form the right side, and for a bit these include the terms in $`d`$. The tags of the transcript are the words above. Context, block, binding, challenge, rotation, shifts, salt and bits are bytes. Attempt (the number $`a`$) and counter are numbers. The others are elements, with C and z as residues. A coefficient $`-1`$ of $`c`$ is the byte ff, and an entry of the rotation is in two's complement.

On the wire, counts with no unit are field elements. The whole is one stream of bits, with no gap before bytes, so the one unused bit is the last. It has 16,628 bytes plus the nodes that the positions ask for, at most 200. The verifier does the following:

- it repeats the transcript;
- it tests the squared length of $`\mathsf{z}`$ and the work of both counters (a counter may take any value of 32 bits, least or not);
- at each point $`e`$ it sets the first column of mask $`k`$ so that the mask has the value $`Q_k(e)`$ less the weighted sum of these rows at $`e`$;
- it checks the opening against the root.

It refuses a proof of another length and a proof whose unused bit is set. On a key block, it also refuses a byte after the nodes that is not zero. It returns the block digest and the leaf digest.

**The test.** Put $`\sigma = 60 \cdot 32 \cdot 4101 = 7{,}873{,}920`$. All of a trial is secret and runs in fixed time, the matrix too. Its verdict and the counts and places of second draws may show.

```text
SIZES  = the running sums of floor(2^31 p_0) and floor(2^32 p_x), up to x = 0, 1, ..., 189, for the masses p_x of the discrete Gaussian of deviation 32;
         the next sum, 2,147,483,548, ends the table
G      = 70 rows;   a row reads 257 words w of 4 bytes, then for each place in order further words until its w >> 1 is below 2,147,483,548;
         size = the count of SIZES at or below w >> 1;   the entry is negative if bit 0 of w is 1
trials read H_trials(ctx, a in 8 bytes, seed, the bytes of the call), on parts with lengths as in G2:   y_j = the rounding of G6, step 5, around sqrt(sigma^2 - 256) times a secret normal value of G6, with the centre within 2^-64 of the exact product
z = y + G a;   e = max(0, (|z|^2 - |y|^2) / (2 sigma^2 ln 2) + log2 6.5), with 100 bits after the point, rounded down by at most 2^-95
coin   = the lowest floor(e) of 128 bits are zero, and the top 120 of 128 more lie under 2^-frac(e) + 2^-110, with the power formed within 2^-110
keep if the coin holds, |z|^2 <= 5,251,282,789,294,080 and each |z_j| <= 4 sigma;   refuse after 2^12 trials
       a trial opens one verdict on all three tests, and never which test dropped it
```

**The key block** holds $`\nu`$ at places 0 to 3, the 16 bits of $`\kappa_0 + 29{,}524`$ in $`[0, 59{,}048]`$ from place 4, and the 10 bits of $`\kappa_t + 364`$ in $`[0, 728]`$ from place $`20 + 10(t - 1)`$, all with no mask. Its constraints are $`u^2 = u`$ at the 1,286 bits, then the four equations $`\nu + \Upsilon\hat\kappa = \mathsf{t}`$ of the tie. The transcript glaze-joined/key-proof takes context, block, binding (section 6), upsilon four times (one row each) and tie, and goes on from step 4 at "combinations". The wire is root, test (918), $`Q`$, counter, values (5 x 92, with no first column of a mask), masked values (315), counter, columns (21 x 51), nodes, and zero bytes up to 26,453 bytes in all.

## 6. The pool

A pool is one session of the engine, and its name is the session's identifier sid, of 64 bytes. It has $`B`$ blocks of $`K_b`$ attempts each, $`G = \lceil BK_b/4\rceil`$ *quartets* and $`4G`$ coins. Attempt $`a`$ lies in block a // K_b and in quartet a // 4, at place a mod 4 of that quartet. Coins from $`BK_b`$ on are never scored. The caller approves a request, a set and a number $`B`$ of blocks, and the party builds everything else from its key and the installed row. The caller also gives each start a *count*. It raises the count on disk before the call and never repeats it under one key.

```text
refuse unless:  the set rises, has the row's size T', lies below N and 128, holds the party and is the set of its key;   1 <= B <= 2^16;
                the layout has at most 176 ciphertexts and 192 pairs;   the key's g and row are those of the group and of sn;
                its keys, the own key included, pass the tests of a load on keys (section 3);   the coordinator's task is the own one
task         = design "glaze/jn", kind batch, attempts 0, committee g, signers (each party + 1),
               name H_pool-task(B, K_b, n and the points of the comb in 4 bytes each (one part), far (8 bytes), sn)
reference    = under the seed H_engine-crs(g);   channel keys = 32 bytes of H_engine-pair(pair key)
start        = H_pool-coins(the 64 bytes of hedge(0, task followed by the count (8 bytes), 64 fresh bytes)):  64 and 64 bytes for the engine, as in G7, then 64 bytes for List
ctx(i, b)    = sid, i (2 bytes), b (4 bytes);   the key block has b = ffffffff
```

Small pools use [layouts on squares](glaze-squares.md).

*Layout.* First come $`\lceil 4G/16384\rceil`$ ciphertexts with no pair, where slot $`4g + j`$ holds $`-\mu_{g,j}`$. Then come the groups of the kinds in Table 5, in the table's order, with units numbered as in G7. A group lists its sources and then its twins. Its pairs are the squares, the products of two sources (01, 02, 12), and the last source with each twin.

| Kind | sources; twins | units of a coin |
|-|-|-|
| one | 1; 1 | $`n - 1`$: chain bits $`0, \dots, n - 3`$, then sign 3 |
| pair | 2; 0 | 1: chain bits $`n - 2`$ and $`n - 1`$ |
| base | 3; 1 | 1: signs 0, 1 and 2 |
| upper | 1; 5, or 1; 3 with 64 points | 2: signs 4 and 5 |
| four | 1; 4 | 1: sign 6; none with 64 points |

**Table 5.** For 16,384 coins this gives $`2n + 22`$ ciphertexts and $`2n + 25`$ pairs, or $`2n + 13`$ and $`2n + 16`$ with 64 points. The largest row of the engine's $`\mathsf{B}^2`$ is 19. The comb of 64 points is [the table of the lean statement](../proofs/glaze-lean.md#4-two-savings-in-the-pool).

*Program.* The program is that of G7 with no MAC row and no opening of $`E`$. It runs in $`R = \max(n - 2, 5)`$ rounds, or $`\max(n - 2, 4)`$ with 64 points. In each round the chain's opening comes first, and those of the lines in the block below follow, by rising number of the value. Each opening runs over all $`4G`$ coins, rising, before the next begins. With 64 points the coefficients of G7 take the factor $`2^{-6}`$ in place of $`2^{-7}`$. Put $`w = 1`$ for 128 points and $`w = 0`$ for 64. Let $`F_A`$ be the sum, over the subsets $`U`$ of the signs 0 to 2, of the coefficient of $`A \cup U`$ times the product of the signs in $`U`$. Two values merge by a sign $`s`$ to the first plus $`s`$ times the second, and value $`j`$ of branch $`b`$ has the number $`2^{1 + w}b + j`$.

```text
round 0:        the product of signs 0 and 1, by sign 2
round 1:        for b = 0, 1 and j < 2^(1 + w):  A = {3 if b} + {4 + b if j >> w} + {6 if w = 1 and j is odd};   F_A + s_(5-b) F_(A + {5-b}), under twin j of sign 5 - b
round 2:        with 128 points only:  values 2j and 2j + 1 merge by sign 6, under twin j
round 2 + w:    values 0 and 1 merge by sign 4, values 2 and 3 by sign 5, under the last twin of each;        round 3 + w:  merge by sign 3

Pads:   for each other member, H_pads(pair key, sid, lower, higher) gives eight draws below(P) for each quartet, four on E and four on mu;
        the lower number adds them and the higher takes them off
List:   H_list(the 64 bytes, sid, party) gives a secret (32), the seed of the key block (32), nu (four draws below(P)) and B seeds of blocks (32 each)
        (direction, a, j, j') of attempt a come from H_fix(ctx, seed of its block, a in 8 bytes), as in G6, with no refusal on a long entry
        tree of a block:  its K_b leaf digests, padded with zero digests to a power of two;   node = H48_leaf-tree(str ctx, left, right)
        node of a block = H48_block(str ctx, block digest, root of this tree)
        send (listed):  B nodes, the digest of the key block, H_toss-commit(sid, party, secret)                           48 (B + 1) + 64 bytes
Toss:   the own entry stands at the own place;   dg = the session's digest after the reply that lists the entries of List;   send (listed) the secret
Link:   each secret opens its commitment;   toss = H_toss(g, sn, dg, all secrets as one part)
        send (summed) l_(g,j) = mu_(g,j) + sum over p of lambda'_(p,j) E_(4g+p), on the padded shares and with no pad of the engine;
        the program opens this form at place 4g + j, so toss 2 weighs it
        send (listed) t (22 bytes) and the proof on the key block, with the binding H_key-statement(toss, party, t)
then:   for the T - 1 members before the party in the cyclic order of the set, the proof holds for the listed digest;   keep their t and nodes,
        the own ones and all links;   run the final check;   at its pass the pool is ready, and last = the session's digest
```

Each step runs once and in order. A failure ends the session and wipes it. A party opens toss 2 only after the proofs on key blocks have passed.

## 7. Signing

A signer takes a ready pool only if the pool names the signer's own party, set, key, row and sn, and only if its sid is not that of the last pool. Heads name no family, so the signer takes only pools of section 6 and pools [on squares](glaze-squares.md). The crate enforces this through their type.

A block passes through the states fresh, committed, bound, scored, proved and spent, and never goes back. Each request begins with a *head* of 12 bytes: the first 8 bytes of sid, then the block. A request with another head, or for a block in another state, is refused and changes nothing. The same holds for:

- a request of another length at Commit, Reveal, Score and Prove;
- a call whose $`k`$ lies past the block, or whose scores do not decode;
- an approval for another key or set;
- a step on bytes that are all zero.

Score, Prove and Answer then take the state, so each later failure spends the block, a malformed Answer included.

A quartet can lie in two blocks, and the leaves of both read its shares, so the erasure of a block's coins in G9 is deferred. A party erases its shares of a quartet as soon as every block that holds one of its attempts has finished Prove or been spent, by a failure or by the caller, and not before. No failure identifies a party.

Put $`p' = 2^{20} - 3 = 1{,}048{,}573`$ and $`d = \lceil\log_2K_b\rceil`$. The cells of an attempt take cb = 2,112 or 2,816 bytes (ML-DSA-65 or ML-DSA-87), and $`\tilde{c}`$ takes hb = 48 or 64 bytes. Attempt $`k`$ of block $`b`$ has the number $`a = bK_b + k`$. The bytes of a call are the first 32 of hedge(step, request, 32 fresh bytes). The step is 2 for Commit, 3 for Score and 4 for Prove, and the request is ctx followed by the whole message, head included. So, unlike in G7, the other listed scores move the bytes of a proof. A path lists the siblings from the leaf up. **Leaf $`k`$ stands at place $`k`$ of its tree, and a path has exactly $`d`$ siblings, whose sides the bits of $`k`$ give, lowest first.** A party takes place and depth from $`k`$ and $`K_b`$, and from nothing that is sent.

```text
Commit:      D = H_commit(ctx, bytes);   seed = 32 bytes of D;   cm = H_pad-commit(ctx, seed);   for each k: radius, latent, nonce and cells from D (section 3)
             pad_k = 1,536 or 2,048 values, by format, 2 bytes each mod 2^11, of H_cell-pad(ctx, seed, k in 2 bytes);   send cm and the cells plus pad_k mod 2^11, at 11 bits
coordinator: no block unless the set of the pool has T' members;   sum_k = the sum of the padded cells;   leaf_k = H_sum-leaf(sid, b, k in 2 bytes, sum_k);   the tree is padded with zero digests to 2^d leaves,
             with node = H_sum-tree on left and right, with no lengths;   bound = H_bound(H_pads-listed(cm_1, ..., cm_T'), root)
Reveal(bound):  the application approved (g, set, M) for the key and set of this pool, and mu is the digest of M as in G9, step 7;
             content = H_content(last, toss, b, the set (2 bytes each, one part), mu, bound);   send seed
Score(ctilde_0, ...):  for each k:  c = SampleInBall(ctilde_k);   if c is not admissible, the attempt is void and o_k = 0;
             else o_k = E_a + the dithered score, with dithers from H_score(ctx, bytes);   keep ctilde_k, o_k and the radius at 10 bits, wipe the latents, and send all o_k
             (if some |kappa c| passes b, which (K3) excludes, nothing is sent)
Prove(k, sum_k, path, all seeds, all scores):  k < K_b;   the seeds give all cm, and these, leaf_k and the path give the digest bound;
             the own seed and the own score stand at the own place;   k is not void;   the scores sum into the window;
             steering on sum_k less all pads gives the kept ctilde_k
             binding = H_statement(content, party, k, ctilde_k, the nine values (o, l, t) in 50 bytes, the row's record)
             send l, the path of the leaf and the proof;   wipe the block's seed from List, cap, directions, radii and the other nonces, also at a failure that spends the block;   such a failure, here or later, wipes the called nonce too
Answer(all l;   for the T - 1 members before the party, the nearest first: the length (2 bytes) of path and proof together, path, proof):
             the own l stands at the own place;   all l sum to the link of the quartet;   each proof holds on the party's own content, k, ctilde_k,
             listed score and l, kept t, toss and row, and its digests and path give the kept node
             label = H_label(content, k, the packed scores, all l as sent);   mask of a pair = 256 values for each polynomial of y_1, 10 bytes each mod p', of H_mask(pair key, label)
             send y_1 + c share / scale + masks mod p', at 20 bits, where a mask is added toward the higher number
Combine:     a value of p' or more is refused;   z = the sum - c u_01 + U mod p', centred, with u_01 of G9 and U as centred integers;   hints and tests as in G9
```

The scale is inverted modulo $`p'`$. The label holds no $`\tilde{c}`$. Two honest builds that pick differently are stopped at Answer. A proof binds $`\tilde{c}`$, and since $`T' \le 2T - 1`$ on each row, one of any two members verifies the other.

The coordinator steers each attempt once. For an attempt with no pick it sends zero bytes (their challenge is admissible in neither format). Among the attempts whose scores sum into the window, it calls the first attempt of least steering score.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Commit | 12 | $`64 + K_b \cdot \mathrm{cb}`$ |
| Reveal | 76 | 32 |
| Score | $`12 + K_b \cdot \mathrm{hb}`$ | $`\lceil 5.5K_b\rceil`$ |
| Prove | $`14 + \mathrm{cb} + 64d + 32T' + \lceil 5.5T'\rceil`$ | $`22 + 48d + \pi`$ |
| Answer | $`12 + 22T' + (T - 1)(2 + 48d + \pi)`$ | $`640\ell`$ |

**Table 6.** Lengths in bytes, with $`\pi`$ the length of a proof. The message comes from the application and not from the request.

## 8. What the caller must ensure

Sections G11 and C8 apply, with sid in place of the pool id, except for three points of G11:

- its sentence that known or chosen bytes do no harm: here they do none, for classical queries and with no cloned process, while the own key stays secret and no start repeats task, count and bytes ([the proof](../proofs/glaze-lasting-repeats.md#2-chosen-bytes));
- the place of its count;
- its sentence on a party resumed after Score: Prove takes fresh bytes here, so such a party gives a second proof in other bytes.

The count goes into its own argument, never over the 64 bytes. The rules below join these, and [the proof](../proofs/glaze-joined.md) says what fails without many of them.

- The count of starts never repeats. Dropping the key keeps the count. A store that moves to another host takes a count above all earlier ones. A start on the bytes and the count of an earlier one repeats its draws, and then a coordinator alone can repeat sid. The signer refuses the last sid only for as long as it lives, so the count is the guard. Two proofs on one key block reveal $`\kappa`$ to the coordinator alone,<sup>[measured](../code/experiments/attacks-glaze/tests/joined_proofs.rs)</sup> and two releases on one nonce reveal the share to $`T - 1`$ cheaters.<sup>[measured](../code/experiments/attacks-glaze/tests/joined_copies.rs)</sup>
- One slip of the dealer can give the key away with no retry. A holder gets an entry for each set and row. So one handing that carries an honest party's entry beside the holder's own or in place of one for another set, or one seal under another holder's key, puts $`T`$ shares of a set in the cheaters' hands. A handing that carries it in place of the entry for the holder's own set gives the key where the list lets the cheaters solve the lost share, as on all sets.<sup>[measured](../code/experiments/attacks-glaze/tests/joined_deal.rs)</sup> So entries go unsealed only if each holder gets one, and if the dealer marks the holder for whom the keys of each handing were drawn and sends nothing more under a marked holder's keys, as [step 3 of the reservation](glaze.md#the-reservation) says. The dealer forms each seal a second time, from its caller's record of number and key, before it erases the coins. No call does this.
- The seed of a deal names no holder. So repeated bytes with another list of holders, or with the same list in another order, hand the same pieces to other holders.<sup>[measured](../code/experiments/attacks-glaze/tests/joined_deal.rs)</sup> The caller forms the 32 bytes as a hash of fresh bytes, the dealer's name and the holders in order with their keys. It refuses fresh bytes that are all zero before this hash, since the test of the deal sees only the hash: a source of zeros gave [8 forgeries in 8 deals](../code/experiments/attacks-general/tests/guards_zeros.rs).
- A nonce never shows, answered or not. Its covariance depends on the key, so no step, log or audit opens one.
- A dropped trial of the test is erased with its matrix. Only the count of trials and the counts and places of second draws may show.
- A block proves once and answers once, and a key block proves once. Two proofs on one block reveal shell, radius and direction, and two on one key block reveal $`\kappa`$.<sup>[measured](../code/experiments/attacks-glaze/tests/joined_proofs.rs)</sup>
- Each row of a block takes five random values of its own. All attempts of a block share its one mask and its one rotation.
- The mask $`\nu`$ of the tie is fresh for each pool. A verifier takes each tie and node from memory.
- A party takes $`T`$, the scale, the slack, the comb, $`D_0`$ and $`K_b`$ from its row, and the order of verifiers from the set.
- A false form or wire of the program of section 6 passes every check of a run if all honest parties share it. The vectors of section 9 pin this program only through two whole runs with 128 points, on the insecure engine and on draws in the crate's order. So a build runs two tests for each chain and comb of the rows that it serves.
  - The first test finds $`E`$ true on all pairs of a chain's count and an index, with unlike squares of the sources and with both values of each bit after the first zero.
  - The second test finds that each opened value is the square of a source or lies under a mask of its own, a twin or a $`\mu_{g,j}`$, and that no other value of its round or of an earlier round reads that mask. It also finds that a coin reads its own sources alone, also past the end of a group.

  The first test can miss these faults. Three of them leave $`E`$ true on all pairs at each of the ten chains and combs of the rows. A fourth, sources read from the first group, does not act on pools that end inside this group, and leaves $`E`$ true on one pool of 4,100 quartets at chain 9. The second test refuses all four. A twin that serves two products leaves 4 to 16 of 128 indices, or 4 or 8 of 64, so it reveals 3 to 5 bits.<sup>[computed](../code/calc/variants/glaze_joined_program.py)</sup> [The crate's tests](../code/glaze/joined/tests/program.rs) run both tests on each chain from 3 to 23 with each comb, which covers all rows.
- A pool lives in memory. For each block it keeps 24,576 bytes of cap, 32 of seed and $`80K_b`$ of leaves, shares and links. It also keeps 48 bytes for each block and each member whose nodes it keeps, the verified ones and the party itself. A committed block adds about 25 kB for each attempt (21 on ML-DSA-65) until it is called, by [a count](../code/glaze/joined/tests/support/stored.rs) that [a test](../code/glaze/joined/tests/stored.rs) checks against the allocator. Commit needs no approval, so the caller bounds the open blocks.
- The coordinator verifies a signature before it leaves, since a sum that wrapped modulo $`p'`$ can land inside the verifier's box.
- An approval names g and the set in rising order. An approval is for one party, and serves no other party of the host. The caller retires blocks of the pool that the signer holds, by a rule on public values.
- A coordinator may void, skip or drop attempts and blocks by any rule on public values. It can also make a pool ready with false coins, since the final check tests no hidden slot. To do so it moves a hidden product and takes the move out of all openings and links. No signature then forms on a quartet with a false coin, after approval and proofs, as [on squares](glaze-squares.md#5-what-a-build-and-its-caller-must-ensure).
- The long-term seeds behind a key of version 2 or 3 may serve several descriptions of versions 1 to 3 and nothing else, under the duties of [section 5 on key generation](glaze-keygen.md#5-what-the-caller-must-ensure) ([Corollary 4](../proofs/glaze-lasting-second.md#4-proof-of-theorem-1), under [premise (L) on seeds](../proofs/glaze-menu-descriptions.md#2-keys-beside-other-descriptions) and [the rule (H1) on names](../proofs/glaze-lasting-second.md#1-game-and-theorem), which hosts keep, and for static corruption and classical queries; [the bounds for quantum queries](../proofs/glaze-lasting-quantum-keys.md#7-rules-and-limits) take one description). Each doubling of the runs over these descriptions costs up to a bit, and a read of a seed opens the recorded runs on all its lists.
- A key serves no other design. The exceptions are pools [on squares](glaze-squares.md), and cases that the duties of [the lasting key](glaze-lasting.md#11-what-the-host-must-ensure), [the form on samples](glaze-lasting-samples.md#9-what-the-host-must-ensure) or [the levers](glaze-lasting-levers.md) allow. The digest of an entry has no key, so a dealer or a host could form entries of two files from one deal, and no step tests this.
- Numbers of rows repeat across files, so each list and each approval of a deal names its design.

## 9. Test vectors

[The crate's vectors](../code/glaze/joined/vectors/glaze-joined.txt) pin:

- the numbers and the record of each row;
- what one toss seed gives;
- a direction;
- three picks in each format under [the file *reduced*](reference/glaze-centred-reduced.bin);
- one block step by step at 5 of 5;
- two whole runs, at rows 207 and 211.

[The test](../code/glaze/joined/tests/vectors.rs) names the inputs. The vectors also pin a seed of a deal, an entry, trials of Rate, trees of three leaves, both combs, two layouts, a task, and one call at row 207 in the bytes that a verifier needs.

[A second program in Python](reference/glaze_joined.py) is written from this text. It forms every line, except the task and the proof on a key block, that needs no secret draw of the build, no engine, no dealer of coins and no deal for $`N \gt T`$. It also verifies the call and that proof. Its commitment follows [pcs.rs](../code/glaze/proof/src/pcs.rs). [Another program](../code/glaze/joined/reference) forms the other lines and the call. It follows the code in the order of secret draws, in the insecure engine and in parts of the commitment. It follows the tests in the dealers, the seeds, the meter and the order of steps.
