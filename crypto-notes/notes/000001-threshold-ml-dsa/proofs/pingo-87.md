# Pingo on small families and on ML-DSA-87's verifier: keys, turns and inputs

Pingo's proofs, and two of Glaze's, work with lists of worker sets on small families (teams, and pairs with a triangle), which this file writes out. Next the file states the public test that the list in a description must pass, and the public rule for turns, the six turns of blocks on pairs and a triangle included. It also specifies Pingo on ML-DSA-87's verifier: its keys, the narrow key among them at a price of 242.8 bits in gates, its rows and constants (section 2), the tests on its inputs (section 3) and what shows when a rule is dropped (section 4). This file is read by [Pingo's proof](pingo.md), referred to below as the base, by [its file on keys](pingo-keys.md), referred to as the keys, and by [its two-round form](pingo-two-rounds.md), [Glaze's keys on blocks](glaze-block-keys.md) and [Glaze with helpers](glaze-helpers-whole.md). Steps, letters, games and lemmas follow the numbering of the base. On this verifier, Games 7 to 9 of the base are proved [in Lean](../lean/Ml87/Pingo/Statement.lean) in an ideal game on attempts that has one dealt key and exact draws, leaves out approvals (a message is deemed signed once an attempt is steered on it) and does not count time. [A page](../ideas/test-hidden/pingo-87.md) explains the idea.

## 1. Keys

The setting, the nine steps, the engine for the coins and the relation do not change on the base's families, on its coverings or on a ramp, except in two points. The blocks of step 1 all have one size. In step 6 a signer refuses a context if it begins with "pingo/", since in this form the group's key is formatted as an identity key. The test uses the approval's context, as $`\mu`$ does in the base, and never a copy inside the request. A test on such a copy would still let a group that is a party in another description sign a certificate in the context "pingo/certify". The refusal brings with it a duty that no step can test: no one enrols a group's key as an identity key, or as [a key for claims](pingo-robust.md) in disputes, in this design or in any other. In addition to these changes and the verifier, the rows change, as do the widths of the key and the constants and lengths of the format (sections 2 and 3). Since the description names the format, the bits of a cell, the kind of key and $`g`$, the key's identifier fixes them. The labels all read the identifier, so no run reads a kind of key or a width other than the one its key was generated for. A key has $`\ell = 7`$ and $`k = 8`$ ring elements, that is, 1,792 and 2,048 coefficients.

**Table 1.** Two kinds of key. A *stock* key is one drawn as FIPS 204 draws it. Prices are in gates, beside 267.0 for a stock ML-DSA-87 key and 203.8 for a stock ML-DSA-65 key.<sup>[estimated](../security/margins.md#instances)</sup>

| Key | Pieces | Hidden part | The hidden part is an instance of | Price at its own widths |
|-|-|-|-|-|
| stock | uniform on $`[-2, 2]`$, on the base's families and coverings, on teams or on pairs and a triangle | a stock key plus other pieces | ML-DSA-87's MLWE (rung 2*) | 267.0 or more |
| narrow | a ramp | Gaussian, $`(\rho_1, \rho_2) = (1.0, 0.663)`$ | MLWE with continuous errors (rung 3) | 242.8 |

Rung 2* holds the MLWE instances of ML-DSA-87 and ML-KEM-1024, which have no known reduction from ML-DSA-65's instances. MLWE at other distributions or sizes forms rung 3. The narrow key is [Glaze's](glaze-variants.md#ml-dsa-87). Its hidden part is Gaussian, of deviation $`\rho_1`$ on the 1,792 coefficients of $`\mathbf{s}_1`$ and $`\rho_2`$ on the 2,048 of $`\mathbf{s}_2`$, and that distribution makes the key an instance of rung 3. An unmodified ML-DSA-87 verifier accepts its signatures. Its estimated price, 242.8 bits, trails the 267.0 of a stock ML-DSA-87 key by about 24 bits. In effect, the key uses the verifier of category 5 but does not reach that category's level.

Four more kinds of key sit on a ramp. Three of them are *lifted*, with widths $`(2.7, 2.03)`$, $`(3.0, 2.55)`$ and $`(3.6, 3.1)`$, and take their names from the bits that [the lift](../ideas/test-hidden/pingo-87.md#choice-of-widths) to ML-DSA-87's MLWE loses on them, which are 61, 10 and 1. The fourth, the *rebalanced* key, has widths $`(3.5, 0.9)`$ and is an instance of rung 3.

*A ramp.* The keys' Table 2 gives the variances of pieces and noises in units of $`\rho_j^2`$, and the weights of a rest. These numbers depend only on $`N`$, $`f`$ and $`T'`$, so they serve all widths, the narrow key's among them. Each variance is rounded up to whole squared steps of $`2^{-10}`$.

*Teams.* Cut the $`N`$ parties into $`f + 1`$ teams, each with one stock piece. This is a small family of the base: the blocks are the complements of the teams, any $`f`$ parties lie in one, and a worker set has one member of each team. *Pairs and a triangle,* from [the file on helpers](pingo-wider-check.md#5-rows-and-costs), serve $`N = 2f + 1`$ with one piece for each of $`f - 1`$ pairs and for each side of a triangle. A worker set has one member of each pair and two of the triangle. On both kinds images open as masked sums, as for the four sets, and by the keys' rule the holder with the least number carries a piece. Two builds that differ on this rule can leave the hidden piece out of the key.

The row lists the teams, or else the pairs followed by the triangle, in order and by party number, and the list is tested by (V1). As [on the keys](pingo-keys.md#2-key-generation), (V1) takes the numbers of a row only as a unit, from one whole line (of Table 2, for ML-DSA-87), since the adversary names the description. The $`B`$ of one key under the $`\Lambda`$ and $`n_E`$ of another can leave $`Z - 1`$ per attempt well above what its row allows. Teams must be $`f + 1`$ disjoint sets of numbers in the range 1 to $`N`$, each having 1 to $`g`$ members, that between them cover all parties. Pairs and a triangle must be $`f - 1`$ two-element sets plus one three-element set, pairwise disjoint and covering all parties. If the test were skipped, a description could put a corrupt holder on each piece, or name a team with more than $`g`$ members, whose root reads no seed, leaving its piece public. With teams among 25 or 27 the row has $`g = f + 1`$, and a party takes $`g`$ from the row, since a smaller $`g`$ leaves the root behind a set seed without any seed, and that set seed is then public. Seeds are then assigned to the sets of $`N - g`$ parties, as on the keys' row for 17 of 25, and a set seed is one seed. Step 4 in the proof of Lemma K uses only $`f \le N - g`$ and the fact that each group has 1 to $`g`$ members (a team by the test, one party, a pair, and the $`T - f = g`$ holders of a set seed). The size of these sets enters no other step. A party holds as many seeds as before. Under the base's seeds, which lie on the sets of $`f`$ parties, any $`f + 1`$ stores hold all seeds, and the key with them. Under these seeds one needs a store in each team, or $`N - f`$ stores. A team's root reads the seed of each set of $`g`$ holders containing the team, and a list of stores lacks such a seed if and only if it misses all the seed's holders. As a result, a list that misses a team and consists of at most $`N - g = N - f - 1`$ stores leaves out $`g`$ parties, the team among them, and lacks that team's root.<sup>proof; [Lean](../lean/Ml87/Pingo/Statement/Lists.lean "teams, pairs, seeds")</sup>

On these families, and on every key on ML-DSA-87's verifier, the limits of [the base](pingo.md#8-rules-attacks-and-limits) and of [the keys](pingo-keys.md#7-rules-and-limits) also hold. Images open as masked sums, so on teams and on pairs and a triangle one corrupt party can spoil a key undetected (the keys' limit 2). The worst limit on teams is that protection ends with the first corruption beyond $`f`$: the key can be rebuilt from $`f + 1`$ stores, one in each team. On nine pairs at 17 of 18, under the base's seeds, any nine stores give the key. At 17 of 25 on a ramp, any 14 stores recover the narrow or the rebalanced key, and at 13 of 19 any 11 recover the narrow key, one store fewer than in the base. They guess the 1,792 integer parts that the opened fraction fixes best, and $`\mathbf{t}`$ gives the others.<sup>[measured](../code/calc/variants/ramp_stores.py) on normal draws</sup> These counts are upper bounds. At 17 of 25, 13 stores leave 88 bits of entropy in these guesses on the narrow key, about 12 of them wrong, and 632 bits on the rebalanced key. At 13 of 19, 11 stores leave 26 bits on the rebalanced key.<sup>[computed](../code/calc/variants/ramp_stores.py)</sup> For the first, a meet in the middle takes at most about $`2^{44}`$ steps.<sup>estimated</sup>

*Turns.* On teams the request of step 1 names the active signers of the pool, so members take turns by pool. Each signer tests that the names are $`f + 1`$ distinct members of $`S`$, one in each team, and pid hashes them. On the other families no request names them, and the blocks take the turns below in cyclic order, each set in the order of places. On pairs and a triangle turn $`t \lt 6`$ takes the member of rank $`t \bmod 2`$ in each pair, and the triangle without its member of rank $`t \bmod 3`$, with ranks by party number from 0. On four sets the turns are the six worker sets in lexicographic order. On a plane take the first order $`p_0, \dots, p_4`$ of $`S`$, in lexicographic order, for which the five sets $`\lbrace p_t, p_{t+1}, p_{t+2}\rbrace`$ with indices modulo 5 are worker sets, and let turn $`t`$ take the set $`t`$. These lists have the least load, as the base asks.<sup>[Lean](../lean/Ml87/Pingo/Statement/Lists.lean "pairs, turns")</sup>

## 2. Rows and constants on ML-DSA-87

**Table 2.** The rows. They take the place of the keys' Table 3 and the base's Table 5. The deviations are those of the summed nonces, and $`b`$ is the number of bits of a cell.<sup>[computed](../code/calc/variants/nearer_costs.py); the same rows in [Lean](../lean/Ml87/Pingo/Statement/Rows.lean "rowValues")</sup>

| Key | $`T`$ of $`N`$, $`f`$ | $`T'`$ | deviations | $`b`$ | $`B`$; $`\Lambda`$; $`n_E`$ |
|-|-|-|-|-|-|
| four sets | 5 of 5, 2 | 3 | 102,500; 19,750 | 9 | 0.0659; 1.08; 12 |
| Fano plane | 5 of 7, 2 | 3 | 100,000; 19,750 | 9 | 0.0753; 1.23; 13 |
| affine plane | 5 of 9, 2 | 3 | 102,500; 20,000 | 10 | 0.0837; 1.37; 13 |
| covering | 7 of 10, 3 | 7 | 107,500; 20,250 | 10 | 0.0651; 1.62; 14 |
| covering | 9 of 13, 4 | 9 | 105,000; 20,750 | 11 | 0.0758; 2.14; 15 |
| pairs and a triangle | 9 of 9, 4 | 5 | 105,000; 20,250 | 10 | 0.0780; 1.65; 14 |
| pairs and a triangle | 13 of 13, 6 | 7 | 110,000; 21,000 | 10 | 0.0902; 2.27; 16 |
| pairs and a triangle | 17 of 17, 8 | 9 | 110,000; 21,500 | 11 | 0.0971; 2.77; 17 |
| teams | 17 of 18, 8 | 9 | 110,000; 21,250 | 11 | 0.0877; 2.50; 16 |
| teams | 17 of 25, 8 | 9 | 110,000; 21,500 | 11 | 0.0867; 2.48; 16 |
| teams | 17 of 27, 8 | 9 | 110,000; 21,250 | 11 | 0.0877; 2.50; 16 |
| lifted, 61 bits | 9 of 13, 4 | 9 | 105,000; 20,500 | 11 | 0.0665; 1.88; 14 |
| lifted, 61 bits | 13 of 19, 6 | 13 | 105,000; 21,000 | 11 | 0.0685; 2.33; 16 |
| lifted, 61 bits | 17 of 25, 8 | 17 | 110,000; 21,500 | 11 | 0.0697; 2.72; 17 |
| lifted, 10 bits | 9 of 13, 4 | 9 | 110,000; 21,000 | 11 | 0.0810; 2.29; 16 |
| lifted, 10 bits | 13 of 19, 6 | 13 | 112,500; 21,500 | 11 | 0.0834; 2.84; 17 |
| lifted, 10 bits | 17 of 25, 8 | 17 | 112,500; 22,250 | 11 | 0.0841; 3.28; 18 |
| lifted, 1 bit | 9 of 13, 4 | 9 | 110,000; 21,500 | 11 | 0.0961; 2.71; 17 |
| lifted, 1 bit | 13 of 19, 6 | 13 | 112,500; 22,250 | 11 | 0.0979; 3.32; 18 |
| lifted, 1 bit | 17 of 25, 8 | 17 | 112,500; 22,500 | 11 | 0.1011; 3.93; 20 |
| rebalanced | 7 of 10, 3 | 4 | 110,000; 19,750 | 10 | 0.0639; 1.21; 13 |
| rebalanced | 9 of 13, 4 | 7 | 112,500; 19,250 | 10 | 0.0475; 1.19; 13 |
| rebalanced | 13 of 19, 6 | 13 | 107,500; 20,000 | 10 | 0.0382; 1.31; 13 |
| rebalanced | 17 of 25, 8 | 17 | 112,500; 19,750 | 11 | 0.0374; 1.47; 13 |
| narrow | 7 of 10, 3 | 4 | 102,500; 19,250 | 10 | 0.0435; 0.82; 11 |
| narrow | 9 of 13, 4 | 7 | 102,500; 19,250 | 10 | 0.0320; 0.80; 11 |
| narrow | 13 of 19, 6 | 13 | 105,000; 19,250 | 11 | 0.0246; 0.84; 12 |
| narrow | 17 of 25, 8 | 17 | 102,500; 19,250 | 11 | 0.0258; 1.01; 12 |

At $`2^{72}`$ attempts, each row fulfils the base's conditions on a row: with the cut, $`2^{72}(Z - 1)`$ is at most 0.28; the coin's last case lies 7.3 nats or more from the window on both sides; $`n_E \le 21`$, and the word $`K^\ast = \lfloor(v_0 + v_1 + 8192)/512\rfloor`$ of the last case is under 32; half of each of the variances $`V_1 = \lfloor \mathrm{dev}_1^2/T'\rfloor`$ and $`V_2 = \lfloor \mathrm{dev}_2^2/T'\rfloor - \lceil 4^{23-b}/12\rceil`$, for the deviations $`\mathrm{dev}_1, \mathrm{dev}_2`$ of the row, lies above the bound for smoothing; and $`\sqrt{V_1/V_2}`$ is at most 6.21. This lets scores keep 13 bits. A total beyond 7.3 nats occurs with chance at most $`2^{-215}`$ per attempt, and $`2^{-202}`$ on the 1-bit key at 17 of 25.<sup>[Lean](../lean/Ml87/Pingo/Statement/Rows.lean "rowValues, rowLack, rowWindow, rowTail"), for exact draws</sup>

**Table 3.** Constants and lengths that the steps read.<sup>[Lean](../lean/Ml87/Pingo/Rate/Main.lean#L8 "Ml87.Pingo.Rate.Main.shaped, room, admits") for the test in integers and line 4 of Shape</sup>

| Place | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| an admissible challenge: root mean square of $`\lvert c(\zeta)\rvert^2 - \tau`$; the test in integers | 44.76; 1,001 | 54.9; 1,507 |
| line 4 of [Shape](pingo-fixed.md#3-the-programs) | 49 and 4,476 | 60 and 5,490 |
| $`\omega^2`$ | $`\max(1200^2/V_2, 32 \cdot 1183^2/V_1)`$ | $`\max(960^2/V_2, 32 \cdot 941^2/V_1, 1/99)`$ |
| cells; allowance in $`V_2`$ | $`2^{10}`$; $`\lceil 2^{26}/12\rceil`$ | $`2^b`$; $`\lceil 4^{23-b}/12\rceil`$ |
| a pad, per attempt | 1,536 values of 10 bits | 2,048 values of $`b`$ bits |
| a mask or a lock of a response | 1,280 values | 1,792 values |
| Sample | 44 lanes, 680 bytes a string | [60 lanes](../specs/rime-variants.md#2-the-ml-dsa-87-parameter-set), 952 bytes |
| a stock vector: $`\eta`$, coefficients; permutations of a covering | 4, 2,816; 2,816 | 2, 3,840; 3,840 |
| masks of key generation: modulo $`q`$; of ten bits | 1,536; 2,816 | 2,048; 3,840 |
| cov, in bytes: on a ramp; for other masked sums, and for each open image | 7,936; 4,416 | 10,688; 5,888 |
| the record, in bytes: on a ramp; otherwise | 8,224; 4,704 | 10,976; 6,176 |
| $`\tilde{c}`$; a response, in bytes | 48; 3,680 | 64; 5,152 |

Cells and pads are added modulo $`2^b`$. Since $`2^{13}`$ divides $`q - 1`$, each cell of $`[0, q - 1)`$ has $`w = (q - 1)/2^b`$ values, and an interval of high bits intersects at most $`2^b/16 + 1`$ cells. For the opened sum $`x`$, steering begins at $`wx + T'w/2`$, with the phase $`2^{15-b}(2x + T')`$, and a given string is a challenge input with chance at most $`2^{-8000}`$.<sup>Lean: [cells](../lean/Ml87/Pingo/Statement/Steer.lean "cellsUniform, cellsMeet, rare"), [the phase](../lean/Ml87/Pingo/Statement/Rules.lean "startPhase")</sup> At the 108 variances of these rows, Rime's sampler keeps its bound.<sup>[computed](../code/calc/variants/nearer_samplers.py)</sup> The relation holds $`\kappa`$, a direction of 257 entries and 13 bits, and none of these reads $`k`$ or $`\ell`$. The challenge comes into it via $`\kappa c`$, and the entries of $`\kappa c`$ grow by 60/49. The rows all have $`B \le 0.102`$, within the range $`B \le 0.17`$ where the base's lemmas apply, and for 17 signers the terms of (R5) to (R7) do not reach $`2^{191}`$.<sup>[computed](../code/calc/variants/nearer_terms.py)</sup>

## 3. Inputs on ML-DSA-87

For the base's nine steps, Tables A and B follow [the rule on tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). They record the departures from Tables A and B of [the keys](pingo-keys.md#2-key-generation) and from Table A of [the base](pingo.md#3-the-protocol). All remaining lines of those tables apply as printed, read with the rows, turns and lengths of this file. So do the rules stated with them: parties and places count from 1, and a step takes the state of its run, pool or block at once and uses it up whatever the result, with the exceptions named there. The tests (V1) to (V10) are those of the keys, and (C1) to (C14) those of [section 9 of the specification](../specs/pingo.md#9-the-session). The bound forms of [the specification](../specs/pingo.md#13-the-bound-form) and several descriptions under the same lasting keys are not part of this form. Corruption is static and queries are classical: [the base's proof for quantum queries](pingo-quantum.md) does not cover this verifier.

**Table A.** Description, key generation, store and verifiers.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| enrol | both lasting keys | trusted | drawn by the party for one description; never the key of a group; each run takes them from the party's own disk |
| round 1 | version, format | tested | version 87 and ML-DSA-87 |
| | kind of key (the first column of Table 2), $`T`$, $`N`$ | picked | one line of Table 2 |
| | widths, $`f`$, $`T'`$, deviations, $`b`$, $`B`$, $`\Lambda`$, $`n_E`$ | formed | this line and section 1, and $`K^\ast`$ by the formula of section 2; each copy in the description must be equal |
| | $`g`$ | formed | $`f + 1`$ on teams among 25 or 27, else $`N - T' + 1`$ |
| | numbers of a ramp; blocks; covering | formed | the keys' Table 2; [Table 1 on turns](rime-in-turns.md#1-setting-and-keys); the keys' section 6 |
| | teams; pairs and triangle | tested | the tests of section 1 |
| | none | formed | the sets of $`N - g`$ parties with seeds, dealers, carriers, variances, $`L`$, $`D`$ and the sets that can be active; on a family these are all sets of $`f + 1`$ parties in no block, which meet its bound (1 on teams, 5/4 on pairs and a triangle) |
| round 3 | none | formed | pieces, noises, (V5) and the contribution by Table 3; images are open on the two planes only, and elsewhere each of the 2,048 values of an image, and on a ramp each of the 3,840 values of a fraction, has its masks |
| rounds 4, 5 | cov | tested; free | (V6) to (V8), at the lengths of Table 3; on masked sums the values behind the cov of another party are free (the keys' limit 2) |
| step 19, each start, a verifier | record, certificate | tested | the length of Table 3; the record begins with did, has $`\mathbf{t}`$ below $`q`$ and hashes to kid; (V9) on all $`N`$ signatures; step 19 and each start also test (V1) but for the own keys, on the description, the name of the store and (V10), and a verifier tests (V1) but for the own keys on the description that it trusts, as in the keys |
| a verifier | public key | formed | pkEncode of ML-DSA-87 |

**Table B.** Signing.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 1 | kid | picked | a store that has passed step 19; version, row and lists come from it |
| | $`S`$ | picked | $`T`$ distinct parties of the key, itself among them, and a set that the caller serves |
| | count of blocks and their one size $`K`$ | as the base | (C1); pid hashes the request that the signer kept |
| | names, on teams only | picked | $`f + 1`$ distinct members of $`S`$, one in each team; in the order of places they are the active set of each block, and pid hashes them |
| | list of turns, on other keys | formed | from row and $`S`$, by section 1 on a family and by step 1 of the base on a ramp or a covering; a request with names is refused |
| 5 | none | formed | cells and pad: 2,048 values of $`b`$ bits per attempt |
| 6 | all cm; padded sum or its digest | as the base; free | (C6) on the own cm, and the others are free; the sum has $`256b`$ bytes per attempt; an active signer takes the sum as free and forms its digest, and an idle one takes the digest as free |
| | context and message | tested | those of the approval, and a copy in the request is dropped or must be equal; the context has at most 255 bytes, as in (C6), and does not begin with "pingo/" |
| | $`\mu`$, keepers, idle signers | formed | $`\mu`$ from the own public key, context and message; the keepers are the first $`f + 1`$ members of the active set in the order of its turn, which is cyclic and not sorted by place on a ramp with $`T' \lt T`$; the idle signers are the rest of $`S`$, all $`T`$ approve, and no request gives $`\mu`$ or a set of approvers |
| 7 | none | formed | the pick, by Table 3 and [section 13 of Glaze's specification](../specs/glaze.md#13-ml-dsa-87-cells-of-11-bits-and-more-signers-than-t) |
| 9 | $`\tilde{c}`$ | formed; free | 64 bytes; the own pick at an active signer, and free at an idle one |
| | none | formed | masks and lock of the response, 1,792 values each |
| the coordinator | replies | free | Combine takes the bounds of ML-DSA-87 |

## 4. What dropped rules give away

**Table 4.** Moves on a description, a request, a store or a build, with at most $`f`$ cheaters. [A toy](../code/calc/variants/nearer_inputs_toy.py) plays them at true sizes, with ML-KEM and the engine ideal. Each entry between semicolons is a move of its own. Each worked with its rule dropped, and none under the rule. Plays on teams take three teams among six parties and among seven (there with $`g = 3`$), two sizes that only the toy admits. "The key" ends in a forgery that a stock verifier accepted, and "a lack" is a computed $`Z - 1`$ per attempt above $`2^{-65}`$.<sup>[measured](../code/calc/variants/nearer_inputs_toy.py)</sup>

| Rule dropped | What showed or passed |
|-|-|
| the row: a smaller $`T'`$; widths of zero | the key |
| the row: a larger $`T`$; mixed numbers | an honest $`\kappa`$; a certified key with a lack |
| $`g`$: above $`N - f`$; under $`T - f`$ | the key; an honest $`\kappa`$ |
| printed blocks; covering; numbers of a ramp | the key |
| teams: numbers up to $`N`$; count; none empty; disjoint; at most $`g`$ members | the key |
| pairs and triangle: sizes; disjoint, or their count, each with the cover of all parties | the key |
| one carrier, under two builds: a team of $`g`$; a side | the key, in 1 of 4 plays and in 1 of 2 |
| masks on 2,048 and on 3,840 values | under the base's counts, part of an honest image or fraction |
| the record names did, at a load | the streams of a key were read at the widths of another row |
| $`N`$ signatures | a planted record, at a verifier that was given its kid |
| $`T`$ signers | among $`T + 1`$, an honest $`\kappa`$ |
| $`f + 1`$ names; a name in each team | a release among $`f + 2`$ with a lack; a release that does not fit $`\mathbf{t} - \mathbf{t}'`$, so that K4 fails |
| distinct names, with their count or with the teams | an honest score counted twice in a release |
| no names on other keys | an honest score counted twice; a release among $`T' + 1`$ with a lack |
| one list of turns, under two builds | nothing signed on four sets and on the planes |
| one list of keepers, under two builds | at 9 of 13 with seven active, a forgery on three honest approvals of five |
| pads of $`b`$ bits | under ten bits and 2,048 cells, one bit of each cell before the message |
| the length of the context; $`\mu`$ is formed | a forgery |
| no context under "pingo/" | a group that was enrolled as a party signed a certificate, and $`f`$ cheaters with this place held the key |
| the context is that of the approval | with $`\mu`$ on a copy in the request, a forgery; with the tests on this copy, the same certificate |
| masks, and locks, of 1,792 values | under 1,280, part of one honest response, at a release and behind a false score |

Against eight further rules the toy found no move. In the model a second description has to be refused, and the argument of section 5 invokes the rules that names lie in $`S`$ and that pid hashes them. Early refusals by the cover alone, the count of pairs alone, (V1) at a load or a verifier, did at a verifier and distinct names alone catch either what another test refuses or what only progress needs.

## 5. What is proved, and credit

Lean proves Games 7 to 9 of the base on the 28 rows, in the model of the opening. The proof has three endings, each joined to SelfTargetMSIS of ML-DSA-87 in its form with two hash calls: (a) [on stock pieces](../lean/Ml87/Pingo/Statement/Stock.lean "onPlanes, onCoverings, onPairs, onTeams"), ML-DSA-87's MLWE; (b) [on a ramp](../lean/Ml87/Pingo/Statement/Ramp.lean "onLift"), that same problem through [the lift](../ideas/test-hidden/pingo-87.md#a-standard-coefficient-inside-a-wide-gaussian), non-trivial on the nine rows of the lifted keys; (c) [on a ramp](../lean/Ml87/Pingo/Statement/Ramp.lean "onRamp"), MLWE with continuous errors of variances $`\rho_j^2 - 2^{-18}`$. The bound appears in [the guide](../lean/GUIDE.md#pingo-at-ml-dsa-87). Lean also [bounds](../lean/Ml87/Pingo/Rate/Statement/Rate.lean "Ml87.Pingo.Rate.Main.rampRate") the chance that a dealt key passes lines 1 to 4 of Shape. This bound works over unbounded integers with no narrower test, on all rows other than the two coverings. On the four rows of the narrow key the chance is at least 22% to 64%, depending on the row, and on the others it is at least 62%. The bounds are not tight. With these bounds, the three endings need [no premise on this chance](../lean/Ml87/Pingo/Rate/Main.lean#L13 "Ml87.Pingo.Rate.Main.rampRated, planesRated, pairsRated, teamsRated") on these 26 rows, for a dealer who redeals at no cost. When the chance is counted, (a) and (c) [lose](../lean/Ml87/Pingo/Rate/Main.lean#L18 "Ml87.Pingo.Rate.Main.inBits") up to 1.2 bits, or 2.7 on the narrow key. (b) loses up to 62.3, 10.9 and 1.6 bits on the three lifted keys. These losses, plus terms of at most $`2^{-94.8}`$, hold at $`2^{72}`$ attempts, $`2^{64}`$ releases and $`2^{128}`$ hash calls. The losses are computed at advantages summing to $`2^{-249}`$. That sum cannot be assumed at so many calls, and at a larger sum the losses are no larger. Messages, masks, locks, the engine, Tables A and B and key generation do not enter any of the Lean claims.

A sketch argues that key generation and Games 1 to 6 apply to this verifier as well. For teams and for pairs and a triangle, Lemma K relies on the tests on the list, one carrier for each piece and the seeds of section 1. A list that passes (V1) includes a piece held only by honest parties. This is because $`f`$ parties meet at most $`f`$ of $`f + 1`$ disjoint teams, and meeting all pairs and sides takes $`f + 1`$. The names designate a worker set in $`S`$ on which (V5) ran, so K4 and K5 hold whichever set is designated, and they are part of the layout that pid fixes in Theorem C. Lemma 6 works from one list of keepers common to all honest signers, which Table B forms. Whether a context is refused depends only on the approval, and all games apply that refusal. The verifier's inputs of 64 and 1,088 bytes match in length the calls that the identity keys make themselves. This is harmless for three reasons. The reduction for forged certificates sets no value of SHAKE256. Any input whose value is set begins with a $`\mu`$ under the group's key. Game 1 also reads the calls for $`\mu`$ and tr of identity keys.<sup>sketch</sup>

Pairs and a triangle are taken from [the file on helpers](pingo-wider-check.md#5-rows-and-costs). Teams are a small family as [the base](pingo.md) uses the term, and their lists, the test on them and the turns on them are developed in this file. As for the narrow key, it is [Glaze's key on ML-DSA-87](glaze-variants.md#ml-dsa-87).
