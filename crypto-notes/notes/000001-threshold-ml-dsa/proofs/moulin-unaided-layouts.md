# Unaided Moulin: the layouts keep the five rules

The proof of Unaided Moulin's engine assumes five layout rules, and this file proves them. Symbols, gadgets and Table 6 entries are all drawn from sections 5.2, 5.3 and 5.4 of [the engine's specification](../specs/moulin-unaided-engine.md#53-layouts), and those sections are meant to be read first.

In Unaided Moulin, the parties of a session run one program on shared random values and on products of those values. As a first step, [the engine](../specs/moulin-unaided-engine.md#53-layouts) puts each random value into a slot of a ciphertext. Nothing in [the engine's proof](moulin-unaided-engine.md#2-one-mask-one-use) is specific to one layout. The proof instead assumes five properties:

- L1 limits the numbers of ciphertexts and of pairs and the row sums of $`\mathsf{B}^2`$, and under L1 no pair is listed twice.
- Under L2 the values are placed with the row keys and row masks in distinct slots and with each slot carrying one value. Its full statement is in the specification.
- L3 excludes the opened slots, where the sources of signs are squared, from every formula except entry 1.
- L4 lists the pair that each product needs.
- L5 assigns each tie a mask that no other value opened in the same or an earlier round reads, the sums of C9 being the one exception. The specification spells it out completely.

The main theorem states that the specification's eleven layouts have all five properties. It is purely about placement and formulas. Holding on every full program view, true or false, it is unaffected by what a cheater opens. Section 5 drops L2 to L5 one at a time and exhibits what is revealed or which false value gets past, and it marks where L1 enters the engine's proof. The checks done by the script, the Lean development and the crate are described in section 6.

## 1. The claim

There are eleven layouts: key generation for the standard key and for the lopsided key, resharing, and batches of 4, 8, …, 32 attempts. The programs are those of Table 6, with the values that [the protocol](../specs/moulin-unaided.md#62-the-program) (sections 6.2, 7.1 and 9) and [the signing layer](../specs/moulin-signing.md#3-the-key) (sections 3 to 5) define. A formula *reads* a slot of a ciphertext if the slot occurs in it, alone or as a factor of a product, whatever its public factor is. We use three points of section 5.3. The rows of a resharing lie from place 0 on in the order of their list, as in key generation. Key sessions take one stack, and a batch takes the least number of overflow stacks, possibly none, that holds the cover rows left over. And the masks of a row are numbered in the order in which the protocol lists them.

**Theorem.** Each of the eleven layouts has L1 to L5 on each full program view, true or false, at each key set from 0 to 3 and each parameter set, and in both forms of Multiply.<sup>proof; L1 [computed](../code/calc/moulin/engine_layout_rules.py)</sup>

Lemma 1 works out the placement rule's result for any input. Lemma 2 proves that the premises of Lemma 1 hold for the eleven inputs, and L5 comes out of Lemma 3. Lemma 4 shows that the engine's Lemma 1 also holds for the lopsided key.

## 2. Places

A program reads five kinds of product: a key of a row times a mask at the same place, the two factors of a twin, a mask of a test row times its copy, the square of a square mask, and the square of a Trit's source. Entry 1 is the sixth kind, the square of a sign's source.

**Lemma 1 (the rule).** Let (P1) no place serve two rows, and each row lie in stacks of one $`\mathsf{wd}`$; (P2) test rows lie in stacks with $`\mathsf{wd} = 3`$, and masks of test rows with different numbers below 2,816 never share both the slot and the index $`g`$ of their mask ciphertext; (P3) step 4 find an empty slot for each plain value; and (P4) all formulas but those of entry 1 read only the five kinds of product. Then Layout gives L2, L3 and L4, and it lists no pair twice in either order.<sup>proof</sup>

*Proof.* *L2.* Mask number $`\iota`$ of a row has the place $`\lfloor\iota/\mathsf{wd}\rfloor`$ and the ciphertext $`\iota \bmod \mathsf{wd}`$, which fix $`\iota`$, and keys lie in other ciphertexts than masks. So by (P1) keys and masks of rows lie in distinct slots. A spare position $`(\mathsf{v}, l)`$ has a place that no row took, and it gives the slots of $`\mathsf{v}`$ in key ciphertext $`l`$ and mask ciphertext $`l`$ to one twin. The other twins have ciphertexts of their own, with one slot number for each. Copies have ciphertexts of their own too, and by (P2) a slot of a copy serves one mask number, so it carries one value. Plain values take distinct empty slots (P3). The runs take distinct slots that are still empty, and step 5 adds ciphertexts until these suffice. A source of BySign or Trit has the slot of its factor and no other. In a resharing $`\mathsf{R}`$ names $`\mathsf{M}`$ and takes no slot.

*L4.* The two factors of each kind share a slot number, and step 6 lists their pair. A key and a mask at one place lie in one stack, where all pairs (key $`l`$, mask $`g`$) are listed. A twin at a spare position lies in the pair (key $`l`$, mask $`l`$) with $`l \lt \mathsf{wd}`$, and each other twin in a twin pair. A mask of a test row lies in a stack with $`\mathsf{wd} = 3`$, so (mask $`g`$, copy $`g`$) is listed, and its copy has its slot number. A square mask has a free slot, which lies in a squared ciphertext, and step 5 squares each ciphertext that holds a source of Trit.

*L3.* A source of a sign has a free slot or is a source of BySign, so its ciphertext is squared, and exactly one slot of one pair squares it. These slots are the opened ones. The first three kinds of product have two distinct factors, and the other two square a value that is no source of a sign, by L2. So by (P4) only entry 1 reads an opened slot.

*No pair twice.* Step 6 joins a key and a mask ciphertext of one stack, a mask and a copy, two twin ciphertexts, or a ciphertext and itself. These kinds share no pair, and inside a kind the stack with $`l`$ and $`g`$, the stack with $`g`$, or the number of a ciphertext names the pair. $`\square`$

**Lemma 2 (the inputs).** The eleven inputs meet (P1) to (P4), and their layouts have L1.<sup>proof, [computed](../code/calc/moulin/engine_layout_rules.py)</sup>

*Proof.* (P1) In key sessions rows follow each other, on $`4{,}494 + 8 + 1 + 2{,}048 + 1{,}473 = 8{,}024`$ places in key generation and $`4{,}494 + 8 + 4{,}910 + 1{,}473 = 10{,}885`$ in a resharing, so in one stack. In a batch put $`\sigma_i = (i + 3) \bmod 12`$. Attempt $`i`$ takes the $`1{,}067 + 40 + 256 = 1{,}363`$ slots from $`1363\sigma_i`$ on in stack $`\lfloor(i + 3)/12\rfloor`$. The pair of stack and $`\sigma_i`$ fixes $`i`$, and $`12 \cdot 1363 \le \mathsf{n}`$. In stack 0 we have $`\sigma_i \ge 3`$, so attempts start at 4,089 or above, and key rows end at 2,945. The product row takes the places 2,946 to 3,927 of stack 0. A cover row takes one place that no row took.

(P2) Mask $`k \lt 2{,}816`$ of attempt $`i`$ lies at slot $`1363\sigma_i + \lfloor k/3\rfloor`$ of mask ciphertext $`k \bmod 3`$. As $`\lfloor k/3\rfloor \lt 1363`$, slot and index fix $`\sigma_i`$ and $`k`$. So attempts $`i`$, $`i + 12`$ and $`i + 24`$ share their copies, mask by mask, and $`2{,}816\min(n_a, 12)`$ copies are in use.

(P3) In key sessions spare positions have $`l \lt 2`$, so key ciphertext 2 is empty at the 8,360 and 5,499 places that no row took, for 5,901 and 2,952 plain values. In a batch a copy holds no row or twin and has at most $`12 \cdot 939`$ slots in use, so 5,116 are empty, for 2,946 plain values.

The caps of L1 are counts on each layout. The lopsided key's has 6 ciphertexts and 11 pairs: three keys times two masks, and the squares of ciphertexts 1 to 5. The rows of $`\mathsf{B}`$ sum to 2, 4, 4, 5, 5 and 2, so the largest row sum of $`\mathsf{B}^2`$ is $`2 + 4 + 4 + 2 \cdot 5 = 20`$. (P4) The column Result, the $`\mathsf{t}`$ and the $`y`$ of Trit, the trit itself, *Rows* and *Copies* are the only formulas with a product, and each reads one of the five kinds. $`\square`$

## 3. Masks

Call a value *free* if it is a source, a first key, a bare mask ($`\mathsf{m}`$ among them), $`\mathsf{m}''`$ or $`\mathsf{bl}`$. All other values of a layout are masks for ties: later keys, the other masks of rows, square masks, factors of twins that are no source, copies, and $`\mathsf{R}`$ in key generation. Table 1 gives what each opened value reads beside its own mask. It takes each result from the gadget's formula, and each tied value from its own formula, as section 5.2 of the specification asks.

**Table 1. What each opened value reads.** Rounds in brackets are those of the lopsided key, where $`\mathbf{s}`$ reads signs in place of trits. A trit reads $`a`$ and $`a^2`$ only.

| Entry | Round | Free values | Masks of entries (their rounds) |
|-|-|-|-|
| 1 | 3 | one source | none |
| 2 | 4 | $`\mathsf{bl}`$; in R also $`\mathsf{m}, \mathsf{m}', \mathsf{m}''`$ | in G, 27 (17) |
| 3 | 4 | a first key | none |
| 4; 5 | 4; 5 | the source $`a`$ | none; 4 (4) |
| 6, 7, 8 | G 6 [4], R 4 | sources of $`\mathbf{s}`$ and $`\pmb{\kappa}`$; in R, for entry 6, $`\mathsf{m}`$ | none |
| 9; 10, 11 | 4 | $`\mathsf{m}'`$; $`\mathsf{m}`$ | none |
| 12 | 4 | the 21 sources of a coordinate | none |
| 13 | 4 | $`\mathsf{m}`$; the masks $`\phi`$ | none |
| 14 | 4 | two bits | none |
| 15; 16 | 7 [5] | sources of $`\mathbf{s}`$; none | 8 (6 [4]) |
| 17 | 5 | $`\mathsf{m}', \mathsf{m}''`$ | 3, 10 (4) |
| 18 | 5 | signs of the block | 12 (4) |
| 19 | 6 | sources of BySign | 18 (5) |
| 20 | 7 | none | 11 (4), 19 (6) |
| 21 | 5 to 9 | bits of one number | 14 (4) on it, 21 (earlier) of this comparison |
| 22 | 5, 6 | seven bits of a candidate | 14 (4) on it, 22 (5) in round 6 |
| 23 | 10 | bits of the candidate | 14, 21 (4 to 9) on it |
| 24 | 11 | bits of the picked candidate | 8 for $`\Gamma'_0`$, 16 for the sum of squares |
| 25 | 11 | bits of the attempt | 14, 21, 22 (4 to 9) |
| 26 | 12 to 16 | bits of the picked candidate | 14 (4) on it, 26 (earlier) of this comparison |
| 27 | 17 | sources of $`\mathbf{s}`$, $`\chi`$ | 3, 8, 15 (4 to 7) |
| 28 | 17 | bits of the picked candidates | 14, 26 (4 to 16) |

**Lemma 3 (own masks).** The programs have L5 on their layouts.<sup>proof, [computed](../code/calc/moulin/engine_layout_rules.py)</sup>

*Proof.* *A mask of its own.* The column Mask of Table 6 names no free value, since ties take the numbers below 1,280 of a conversion row, those from 3 on of a key row, and cover rows 4 to 429. By L2 no mask shares a slot with a free value. Entries take masks from disjoint sets. The test row gives the numbers from 0, 2,816, 3,072 and 3,200 on to entries 19, 20, 13 and 25, a key row the numbers from 3 and 6 on to entries 9 and 17, and in each program each other kind of row, twin or copy serves one entry, later keys entry 3 and $`\mathsf{R}`$ entry 27. Inside an entry the numbering is one to one. Square masks are taken in turn, and on each view the runs hold as many as the ties take: $`132 + 127 + 234 + 156 = 649`$ in key generation and $`320 + 611 + 234 = 1{,}165`$ for an attempt. These counts read no opened value, since Less makes each And whatever its public digits are, and void attempts open entries 14, 21 and 22 too.

*No early reader.* A tie opens $`\mathsf{x} - \mathsf{m}`$. In Table 1 each value $`\mathsf{x}`$, and each value with no mask, reads only masks whose ties opened in an earlier round, but for entry 2 in key generation, which L5 allows. So $`\mathsf{x}`$ does not read $`\mathsf{m}`$, the tie reads it once and in no product, and no other value of the same or an earlier round reads it.

*Picked candidates.* By Table 1 the bits of a candidate of key generation are read by entries 1, 14, 21 and 23 on this candidate, by its own sum in entry 24, and by entries 26 and 28. The two picked candidates differ, so neither sum reads the candidate of the other. The masks of entries 14 and 21 on a candidate are read by entries 21 and 23 on it, and by entries 26 and 28.

*One role.* The lists of section 5.3 give each source to one sign, bit or trit.

*Views.* Opened values enter formulas as public factors, which do not change what a formula reads. They choose a formula only through entry 23, where C7 admits bits alone: these pick two candidates in key generation, and in a batch one candidate or none for each attempt. Table 1 holds for each choice. A void attempt drops entry 25, so its masks there stay unread. $`\square`$

*Proof of the theorem.* Lemmas 1 to 3 give L1 to L5. The key set enters a layout only through the kind of key in key generation. Scales and caps of a parameter set are public factors and constants. The [narrower dithers](../specs/moulin-unaided-three-rounds.md#5-narrower-dithers) change draws that a party makes alone after the final check. [Multiply by carries](../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional) changes how round 3 forms the shares of a pair, and takes pairs, opened slots and programs from the layout as they are. $`\square`$

## 4. The lopsided key

**Lemma 4.** Lemma 1 of the engine's proof, parts (a) and (b), holds for the three programs at key sets 1 and 2, with its clauses on Trit and on cubes empty.<sup>proof, [computed](../code/calc/moulin/engine_layout_rules.py)</sup>

*Proof.* A batch and a resharing have the layouts and formulas of the standard key. Only the scales change, and the 128 masks of $`\mathsf{m}`$ that face $`\Gamma'`$ face $`\Gamma`$. Key generation has one layout for both sets, no entries 4 and 5, entries 6 to 8 in round 4 and entries 15 and 16 in round 5.

*Items 1, 3, 4 and 6.* Item 1 is L2 with the last sentence of L5. By Table 1 only entry 2 reads $`\mathsf{bl}`$, and no formula reads a wide integer or a dealt coefficient, so Deal gives item 3. Entry 3 runs over all later keys in round 4, before any bit opens. Entry 1 holds the squares, 23 and 24 have no mask, 2 holds the sums of C9, and all others are ties.

*Item 2.* L5 gives it in the order of rounds, but for entry 2, which follows entry 27 in the order of the lemma. The moved values follow entry 24 in their old order. Their masks are read by moved values of later rounds and by entries 26 and 28 alone, and they read no other masks. The tested values read masks of entries 8 and 16, which are not moved and open in rounds 4 and 5. The sources of a picked candidate are read by moved values, by its own sum and by entries 26 and 28.

*Item 5* speaks of the formula of each opened bit, and of carried and tested values where the opened bits and sums are true too. C7 makes each sign $`\pm1`$, so $`\mathbf{s}`$ is the vector of [the signing layer's appendix](../specs/moulin-signing.md#appendix-the-variant-with-a-lopsided-key). Product on slots, with the public weights $`g_1^2`$ and $`g_2^2`$, gives $`\Gamma`$. The ratio $`g_2/g_1`$ is 5 or 6 and $`g_1`$ is a unit modulo $`P`$, so $`\Gamma/g_1^2`$ is the integer polynomial $`\Gamma'`$ of the key test. Less and the rows do not read the key set. TestBit reads it only through the caps, which lie below $`P`$, and both its thresholds are at most $`P \lt 4^{22}`$.

*Part (b)* reads a program through part (a). Its step 1 chooses a root for each sign, the 12,544 signs of the key among them, and its steps 2 to 4 stand. $`\square`$

## 5. What each rule is for

**Table 2. What shows or passes with one rule dropped.**<sup>proof</sup>

| Rule | With the rule dropped |
|-|-|
| L2 | if a source $`a`$ also masks a tie, $`a^2`$ and $`\mathsf{x} - a`$ leave two values for $`\mathsf{x}`$ |
| L3 | the square of a Trit's source beside $`a^3`$ gives $`a`$ and so the trit; a party's share of an opened slot is 0 in both forms of Multiply, so a formula that reads this slot has a false value |
| L4 | a formula reads the product of other values, and E7 passes, since it tests formulas and not their meaning |
| L5 | two ties under one mask show $`\mathsf{x} - \mathsf{x}'`$, and two tests under one candidate show the difference of the tested values |

L1 bounds the sums over pairs in Lemmas [6](moulin-unaided-engine.md#3-tools), [12](moulin-unaided-engine.md#5-a-false-value-fails) and [14](moulin-unaided-engine.md#6-the-messages-hide-the-shares) of the engine's proof, and its Lemma 11(g) reads L3 and L4.

## 6. What the script, Lean and the crate check

[The script](../code/calc/moulin/engine_layout_rules.py) applies the rule to place the values of all eleven layouts and runs each program on true views, with all values held by one holder. It runs no false view, and these rest on the paragraph *Views* alone. L1 and L2 are tested during placement. On each run the script tests L3 to L5, along with items 1 to 4 and 6 of Lemma 1(a) of the engine's proof, round by round and in the lemma's order. Counts are set against Table 6, and results against the values of the signing layer. The script treats a linear map as reading all of its inputs and an entry of a block as reading all 21 groups of its sources, which can only add readers. The runs consist of all 15 pairs of picked candidates for the standard key and for both sets of the lopsided key; batches in which the attempts take the first candidate, the second or none, in rotation; and a batch of four at each pair of scales.

On four tapes of [the crate's vectors](../code/moulin/unaided/vectors/programs.txt), covering both keys, a resharing and a batch of four, the script's opened values have the same hashes as the crate's in each round and in each entry other than entry 2. That comparison is how the script tests that no trit or number is used twice. At least one fault is planted for each of L1 to L5, for items 1 to 6 and for the comparisons, and all planted faults are found.<sup>[computed](../code/calc/moulin/engine_layout_rules.out)</sup>

**Table 3. Other checks.**

| Source | What it covers | What it leaves |
|-|-|-|
| Lean, [placing_ok](../lean/MoulinUnaided/Programs/Main.lean#L16 "MoulinUnaided.placing_ok") | L2, L4, the cap on pairs and a norm of at most 5 for $`\mathsf{B}`$, which row sums of 24 imply, on [closed forms of the places](../lean/MoulinUnaided/Layout/Placing.lean) | the lopsided key |
| Lean, [placing_ruled](../lean/MoulinUnaided/Programs/Main.lean#L20 "MoulinUnaided.placing_ruled") | its table of squared ciphertexts follows step 5 | steps 1 to 4 and 6 |
| Lean, [layouts_fit](../lean/MoulinUnaided/Programs/Main.lean#L17 "MoulinUnaided.layouts_fit") and [the theorems on programs](../lean/MoulinUnaided/Programs/Main.lean#L12 "MoulinUnaided.keygen_gives") | the premises of the engine's theorem in Lean, and what the redraw gives | L3 and L5 as statements; the lopsided key |
| the crate's test on [the rules](../code/moulin/unaided/tests/rules.rs) | L2 to L5 by rounds, on one true play of the crate's programs in each of the eleven layouts, at key sets 0 and 1 and with batches at the small standard set | one role, the order of the engine's Lemma 1, other picks, chosen void attempts, key set 2 |
| its tests on [placement](../code/moulin/unaided/src/placement/tests.rs), [provenance](../code/moulin/unaided/tests/provenance.rs) and [sources](../code/moulin/unaided/src/shared/audit.rs) | the counts of Table 5, with no row sum for the lopsided key; distinct slots, chosen picks and void attempts; separate sources | L3 and L4 as rules, L5 by rounds, the order of the engine's Lemma 1, key set 2 |

Lean's closed forms for rows, twins, copies, pairs and the numbers of square masks are copied into the script, the copy having none for plain values and sources of signs. On the ten layouts the script finds the copy equal to the rule. On all eleven layouts, the script's pairs and opened slots take the values that the crate pins in these tests and in [its vectors](../code/moulin/unaided/vectors/layouts.txt). The script's free slots do too, on the ten layouts for which the crate pins them.<sup>[computed](../code/calc/moulin/engine_layout_rules.out)</sup>

The theorem is about these eleven layouts with the openings of Table 6. [Blocks](../specs/moulin-block.md), which have layouts and openings of their own, are handled instead by [L1′ and Lemma 1′](block-sessions.md#3-the-engines-lemmas-for-a-block).
