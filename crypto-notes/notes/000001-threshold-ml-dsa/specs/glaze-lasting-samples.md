# Glaze on a lasting key with commitments by one sample: specification

Specified here are the changes to [Glaze on a lasting engine key](glaze-lasting.md) for the case in which a party commits to its values with one sample for all verifiers and each pair rounds that sample to MACs under small digits. The idea is explained in [the page](../ideas/test-hidden/glaze-lasting-samples.md). [The proof](../proofs/glaze-lasting-samples.md) covers these steps, [a further file](../proofs/glaze-lasting-samples-bound.md) extends it to the calls below in a single bound, and [a crate](../code/glaze/lasting-samples) implements sections 2 to 5 and 7. Sections 6 and 8 are the base that [the six levers](glaze-lasting-levers.md) amend; [the signer's crate](../code/glaze/lasting-levers) implements the amended sections.

*Words.* The *host* of a party is the machine that runs it and keeps its records, with all parties and processes that use its store. The *caller*, which approves and gives the host its words, is a role of its own.

## 1. What changes

This section lists, for implementers, what changes in [the specification of the lasting key](glaze-lasting.md) when commitments are made by one sample. The conventions of that specification apply here. "L6" denotes section 6 of that specification, and "J7" section 7 of [the joined form](glaze-joined.md). Everything this file does not name, labels included, is as there. S_name is the hash of J1 under the label glaze-samples/name.

| Where | Change | Here |
|-|-|-|
| L2, constants | an own secret, 20 columns, arithmetic modulo $`Q_2 = PQ`$ | 2 |
| L3, rows, covers and columns | samples, counters, tags and keys, joined digits | 3 |
| L4, store | long and joined keys and tags | 4 |
| L5, steps 6 to 11 | two trees for a column, differences on the own secret, samples of the shares | 5 |
| L6, Upload, early test, Check | claims on samples | 6 |
| L8, merged block | a relation of degree 4 on samples, checked toward each verifier | 7 |
| L9, List, Prove, Answer | nodes over leaves of samples; proofs in a listed and a handed part | 8 |

Set-up, load and pools refuse a key whose row and entry name another form than the plain one at level 192, and Check has five lanes. A handed message that holds counters has no fixed length. It rides *beside* the fields of the channel, after the length of message and tag together in two bytes, and enters no digest. Its tag covers all its bytes, and so its length. In a set-up the two bytes give the length of the counters, which lie inside the link, and a prover refuses above 65,535.

This form retains readings (c) and (d) of L1, which Lemma Q9 covers, and the second key of each pair, which adds one $`\mathsf{PRF}`$ to $`\mathsf{Pair}`$ in Theorem X15. Tags at Upload and on a proof are computed over the digests cx1 and context in place of the fields themselves, and the stop on collisions covers this. The hash of sums names neither key nor step, but the tag names both, and a pair uses a given context in one test only. [Table 2 of the bound for these calls](../proofs/glaze-lasting-samples-bound.md#3-the-departures) lists the departures from the tables of the proof that are new in this form, each with its reason. In a set-up the samples are sent before the trees, and the refusal on the length of counters reads the counters only, which Lemma X3 covers. Seeds of chains carry no name. The last term of Theorem X15 accounts for this in sessions, calls and blocks, and the stop on seeds in the proof of Lemma X8 accounts for it in a set-up.

## 2. Constants and arithmetic

| | value |
|-|-|
| $`Q_2`$; $`\mathsf{ce}_P`$, $`\mathsf{ce}_Q`$ | $`PQ`$, below $`2^{176}`$; $`Q`$ and $`P`$ |
| own secret; columns; trees of a column | rank 39 at degree 256, so 9,984 entries; 20; depths 6 and 5 |
| bytes of the form | 2, 32, 39, 6, 5 (number, rank, rank of the own secret, depths) |
| $`\mathsf{os}`$; $`r_x`$; $`\mathsf{er}`$; $`\mathsf{dt}`$ | $`\mathsf{Chain}(1; 0)`$; $`(1; 10)`$; $`(6; 70{,}400)`$; $`(11; 305 \cdot 10^6)`$ |
| $`\mathsf{wd}`$; $`\mathsf{cut}_P`$, $`\mathsf{cut}_Q`$; bits of a sample | $`47 \cdot 10^9`$; 117, 28; 59 and 148 |
| chunk; shifts; stride | 28 places; 256; 97 |
| bits of a difference; of a long key or tag | 14; 24, with the sign |
| lanes | five hashed at $`P`$, two tossed at $`Q`$, four on the own secret |

**Table 1.** The constants that join or replace those of L2, from sections 1 and 2 of [the proof](../proofs/glaze-lasting-samples.md). An extra weight of 0 takes no draw. Rows, their columns and digits of 11 bits on one tree fall.

**Residues.** A residue modulo $`Q_2`$ lies in $`[0, Q_2)`$ and takes 22 bytes, lowest first. A value of $`Q_2`$ or more is refused. A *draw modulo* $`Q_2`$ reads the number in 22 bytes, and reads again at $`Q_2`$ or above.

**Labels and places.** A label names the sid of the set-up, the sid of the run, the prover, a use and a number. In a set-up both sids are that of the run. The uses are 0 set-up, 1 upload and 2 block, and the last names its block. *Place* $`x`$ of a use is coefficient $`x \bmod 256`$ under the number $`\lfloor x/256\rfloor`$. With T as in L3, on the label glaze-samples/vector:

```text
fields        = sid of the set-up, sid of the run, prover (1 byte), use (1 byte), block (4 bytes; 0 for the first two uses)
entry u of va = 256 coefficients, lowest first, from T(fields; number + 2^32 u, 32 zero bytes):
                a block of 136 bytes holds six numbers of 22 bytes and four bytes that are not read;   a number of Q2 or more is skipped
[x]           = the coefficient at the place of the sum over u of va_u x_u in Z[X]/(X^256 + 1), modulo Q2
```

So TurboSHAKE256 also expands the vectors of the new instance, and the proof reads it there as a programmable random oracle. All fields are formed: the sid of the set-up from the store, the sid of the run from the channel, and prover, use, block and number from the step. No time or address shows an entry of $`\mathsf{x}`$ or a value $`[\mathsf{x}]`$.

## 3. Samples, counters, tags and keys

A place has the modulus $`p = P`$ or $`p = Q`$, which its step names, and ce $`= Q_2/p`$. A list of places stands in the order that the step gives, and its *chunks* are the places 0 to 27, 28 to 55 and so on, with a shorter last one. Column $`c \lt 20`$ of an ordered pair has the digit $`\Delta_c`$, the long tag $`\mathsf{lt}_c`$ and the long key $`\mathsf{lk}_c = \Delta_c\mathsf{os} - \mathsf{lt}_c`$.

```text
Commit:   cm = [os] + ce w + er in [0, Q2);   sample = floor(cm / 2^cut);   centre = 2^cut sample + 2^(cut - 1);   rs = cm - centre
shift(t)  = floor(ce / 256) (97 t mod 256);   mg = 47 10^9 + 1024 |rs|
prover:   dt = the draw (name, 20 h + c) toward verifier h, one value for each place of the list;   nb(t) = [lt_c] + dt + shift(t) in [0, Q2)
          counter of a chunk and column = the least t with mg <= nb(t) mod ce < ce - mg at all places;   tag = floor(nb(counter) / ce)
verifier: key = floor(x / ce) for x = Delta_c centre - [lk_c] + shift(counter) in [0, Q2)
```

Then key = tag + $`\Delta_cw`$ modulo $`p`$, but for a chance under $`2^{-64}`$ for a place and column (Lemma X2). A chunk bars 252 shifts at most, so a counter exists. Time shows the counter, and not the place that barred a shift. Time and addresses show no digit, key, tag, value, noise or dither. The step gives the name of the draw, which serves one list toward each verifier.

**Bytes.** Samples take 59 bits ($`p = P`$) or 148 ($`p = Q`$), lowest bit first and packed with no gap. Counters run by column and then by chunk. A counter $`t`$ is $`t`$ one bits and then a zero bit, lowest bit first, and zero bits fill the last byte. A reader refuses unless the bytes hold just the formed count of counters, each below 256, with no further byte or one bit.

**The column test.** Each lane assigns every place in the list a weight, which is 1 at that lane's [mask](../proofs/glaze-lasting-samples.md) (an extra place holding a uniform value) and 0 at the remaining masks. The prover opens $`\bar{u}_l`$, the weighted sum of the values in lane $`l`$, and forms the like sum of tags for each column and lane. The verifier forms the like sum of keys less $`\Delta_c\bar{u}_l`$. The sums run by column and then by lane.

**Joined digits.** Modulo $`Q`$, digits, tags and keys join with the factor $`2^{11c}`$ on column $`c`$. Over $`\mathbb{K} = \mathbb{F}_P[X]/(X^5 - 2)`$ the factor is $`2^{11(c \bmod 4)}X^{\lfloor c/4\rfloor}`$. An element of $`\mathbb{K}`$ is packed as five residues, the lowest coefficient first.

**One verdict.** The hash of a message is 64 bytes of S_sums(context, prover and verifier in one part (one byte each), the message before the hash, all sums of its tests as one packed list). The step names the context and the order of the sums. The *digit test* compares this hash with the one that the verifier forms from its keys, in fixed time, and outside a set-up its verdict opens only after the write of marks (L4).

| What comes in | Read as | Source and test |
|-|-|-|
| places, $`p`$, chunks, verifiers | formed | the step; the label names both sids, prover and use |
| $`\mathsf{er}`$, $`\mathsf{dt}`$, masks | formed | draws of the run or call (L2); $`\mathsf{dt}`$ names list, verifier and column; counters on a list are formed once for a verifier |
| samples | tested | count formed, unused bits zero; listed ones enter the digest, or a hash that the tag covers, and handed ones stand under the tag; else free |
| counters | tested | under the tag; one form, count formed, each below 256; else free |
| weights, joined digit | formed | the step; the own store |
| $`\bar{u}`$, hash | tested | under the tag; residues below $`p`$; the digit test on all columns and lanes |

**Table 2.** The inputs of each commitment and test.

## 4. The store

Tags are those of L4, under the labels glaze-samples/store and glaze-samples/marks. A *part* holds 20 long tags or keys in a row, each entry in three bytes with its sign, and then 8,192 joined ones on the share of $`\mathsf{sk}`$.

```text
store = form (5 bytes: 2, 32, 39, 6, 5), g (64 bytes), party, T and N (one byte each), name, sid, the share (143,360 residues),
        os (9,984 entries, each plus 256 in two bytes),
        for each partner, rising:  the part of tags, 20 digits (each plus 1,024 in two bytes), the part of keys;
        tag_store(all bytes before it)
```

A store has 28.8 MB at 19 parties and 37.6 MB at 25. Load is that of L4, and it refuses unless each entry of $`\mathsf{os}`$ lies in $`[-256, 256)`$ and each digit in $`[-1024, 1024)`$. Marks and drop are those of L4, with the digit test for the column test.

## 5. The set-up

The set-up is that of L5, with 220 transfers for trees in each direction ($`c = 220`$ in L5.1, so $`\rho`$ is 600 and 384 there, and the corrections in the table of L5.1 take 1,950 and 1,248 bytes) and the changes below. It has 24 rounds. Put $`n_{\rm o} = 9{,}984`$ for the entries of $`\mathsf{os}`$.

```text
task  = that of L5 with the design "glaze/ss" and the name S_setup-task(T (1 byte), form (5 bytes), one part with the numbers
        256, 132, 10239, 1, 20, 12, 24, 13, 18, 216, 28, 97, 14, 24, 117, 28 (2 bytes each), the first factor of b_W in step 8 of L5 and wd (8 bytes each),
        and for os, a leaf, er and dt the first number of the chain (1 byte: 1, 1, 6, 11) and the extra weight (8 bytes))
start = that of L5 under S_setup-start
draws = those of L5 but M0 and M, and os, mask (192 bytes), mu (2 residues) and er, each under the number 0, and dt (section 3);   root gives 40 nodes
values = the share of sk (8,192), Y (12), M = zero(mask-pad; dg_2), mu (2):  8,207 places of the use set-up, with p = Q and sid for both sids
wide(48 bytes) = their number modulo Q2;   the four mask values are wide of the parts of mask
```

| Round | On the channel | Beside it |
|-|-|-|
| 12 | 8,207 samples, listed | links |
| 15, 18 | | links, where a message with step 6 follows the length of its counters in two bytes |
| 20 | four residues modulo $`Q_2`$ and two modulo $`Q`$ (121 bytes), listed; 12 claims; 96 bytes, handed | |
| 22 | the echo key-commit; one residue, listed; 96 bytes, handed | |

Links of rounds 11 and 12 read $`\mathsf{dg}_2`$, and those of rounds 13 to 18 read the digest after round 12.

6. *Keys and samples.* A prover grows 20 *deep* trees of depth 6 under the tree use 0 of L3, on roots 0 to 19 and transfers 0 to 119, and 20 trees of depth 5 under the new tree use 3, on roots 20 to 39 and transfers 120 to 219. Tree $`\tau \lt 40`$ serves column $`c = \tau \bmod 20`$, and all its names take this $`c`$. Leaf $`x`$ has the *number* $`x - 32`$ in a deep tree and $`x`$ in the other. It gives the stream T(glaze-samples/tree-leaf; sid, prover, verifier, use; name($`c`$, depth, $`x`$), leaf), with the prefix of L3. The first 192 bytes give four residues by wide. Each further 16 bytes give a draw $`g_0, g_1, \dots`$ of Gauss, and $`r_{x,i} = g_{2i} + 10g_{2i+1}`$. The tag of a tree is the sum of number times vector, over the integers, and the like sum of residues modulo $`Q_2`$. The message holds the trees (10,240 and 8,960 bytes). Then it holds, tree by tree, $`\mathsf{os} - \sum_xr_x + 2^{13}`$ in 14 bits an entry and the four mask values less the sums of residues in 22 bytes each. The counters on all places come last. A verifier whose missing leaf is $`\delta`$, with the number $`\nu`$, forms $`\sum_x(\delta - x)r_x`$ plus $`\nu`$ times the difference, and the same on residues. Long tags, long keys and digits are 32 times those of the deep tree plus those of the other. A prover sends nothing unless each difference lies in $`[-2^{13}, 2^{13})`$ and each entry of a long tag in $`[-2^{23}, 2^{23})`$, and a verifier refuses a long key outside this range.
7. *Toss A.* S_toss-a(the digest after the echo, the total) gives four lanes $`\chi'`$ of $`n_{\rm o}`$ residues modulo $`Q_2`$, two lanes of 8,205 residues modulo $`Q`$, and then $`\pmb\omega_l`$ as in L5.
8. *Claims.* A party lists $`\chi'\mathsf{os}`$ plus the mask values, and $`\bar{u}`$. The hash toward a verifier is that of section 3, on the context dg and the listed entry. Its sums are $`\chi'`$ times the tag plus the tag on the mask value, by tree and lane in 22 bytes each, and then the 40 sums of the column test. The verifier forms $`\nu`$ times the listed value less the like sum on keys.
9. *Toss B* is that of L5 under S_toss-b.
10. *Tie.* $`\rho_j`$ is $`\mathsf{M}`$ plus the share under $`\lambda_j^{[N]}\sum_l\chi_l\pmb\omega_l + c_j\pmb\omega_0`$ plus $`\langle\chi, Y\rangle`$. The hash, on the context dg, holds the listed entry and the like sum of joined tags, and the verifier forms the like sum of joined keys less the joined digit times $`\rho_j`$. All $`\rho_j`$ must add up to $`\sum_l\chi_lW_l`$ modulo $`Q`$.
11. *Store.* As in section 4. Joined tags and keys stay on the share of $`\mathsf{sk}`$ alone.

A residue obtained by wide lies within $`2^{-208}`$ of uniform, so it needs no rejection step, whose timing could reveal a missing leaf.

| Round | What comes in | Read as | Source and test |
|-|-|-|-|
| 11 | $`\mathsf{os}`$, mask values, $`Y`$, $`\mathsf{M}`$, $`\mu`$, $`\mathsf{er}`$; places, $`\mathsf{va}`$ | formed | draws of the run, each under its name and once for all verifiers; pair keys on $`\mathsf{dg}_2`$; sid and the own number |
| 12 | listed samples | free | 8,207 for each member, the own at the own place; they enter the digest; unused bits are tested where they are read |
| 11 to 18 | lengths of counters, messages on links | tested | the parts fill the reply; the tags of all partners, on round and digest, before any is read |
| 15, 18 | differences on mask values; counters | tested | below $`Q_2`$; count formed, one form in bytes; else free |
| | sums of levels, marks and hash | tested | 40 trees of the form's depths; the check of L3, on transfers of a run that has ended here |
| | differences on $`\mathsf{os}`$ | free | 14 bits each; then each long key in 24 bits, with one verdict |
| | names of trees, labels of leaves, dithers | formed | sid, prover, verifier, use, column; dithers name verifier and column |
| 19 | openings | tested | as in L5.2; the own opens only with all trees, differences, samples and counters in hand |
| 20 | listed values | tested | four below $`Q_2`$ and two below $`Q`$, the own at the own place; they enter the digest |
| | hashes | tested | the tags of all partners, on dg; then the test on all trees and columns of all partners, with one verdict |
| 22 | $`\rho_j`$, hashes | tested | one residue each, else as in round 20, on joined keys and the joined digit; then the sum over all $`N`$ |
| end | joined tags and keys | formed | from those of step 6; trees, leaves, all tags and keys of the run that section 4 does not store, noises and dithers are erased |

**Table 3.** The rows of the table of L5.2 that change. A failed test ends the run and leaves no mark.

## 6. The session

A session is that of L6 with $`\ell = 5`$. Rows, covers and leaves fall, and three steps change. All values have $`p = Q`$.

**Places.** The label has the use *upload*. Put $`h = 3 + 10g`$. Places 0 to 47 are listed and hold $`\mathsf{y}`$. Slice $`k`$ holds the places $`48 + kh`$ to $`48 + kh + h - 1`$, and it is handed to the partner of rank $`k`$ among the other members in rising order. Toward one partner the places are counted again from 0: the 48 listed ones, the pad $`\mathsf{pe}`$ at 48, two masks at 49 and 50, and then for each group $`Y + \zeta`$ and $`\zeta'`$, five values each. Pads and $`Y`$ are those of L6. Below, a sum on *tags* reads the joined tags of these places and of the store, and the verifier forms the like sum on its keys less the joined digit times the sent value.

```text
1 Upload, on the digest dg after the nonces, beside the steps of L6
  masks = draw (cm, partner), 2 values mod Q;   er = draw (er, 0) on the listed places, draw (er, 1 + partner) on a slice;   dithers under the name dt
  list the 48 samples;   cx1 = S_upload(dg, these 888 bytes)
  hand, beside, step 1, context cx1:  the h samples as one list, then the counters on all 48 + h places
  on the reply: the range of the sums;   frames and lengths;   all tags, each on the entry of its sender as listed;   ranges;   keys
5 Early test, on toss 2 and the digest dg after it
  chi as in L6;   two lanes of 48 + h residues each from cSHAKE256 (glaze-samples/early-columns) on the same 64 bytes, then 1 at place 49 + l and 0 at the other mask in lane l
  rho  = <chi, y> + pe - <G^T chi, ax>;   ubar_l = <lane l, the values>
  sums = the 40 sums of the column test;   <chi, tags on y> + tag on pe + lambda_i <W, tags on x>,   W = the weights on x of -<chi, G <a, x>>
  hand, step 5, context dg:  rho, ubar_0, ubar_1, then the hash on dg, these 50 bytes and the 41 sums as one list
  on the reply: no mark in S, tags, ranges, all digit tests, the write of marks;   then no test has failed, and
  K4: sum_j rho_j + pe_i = <chi, z - z_i> - <G^T chi, rest>
Check: cx, lanes, beta, omega, lw and K9 as in L6
  sum l = (tags on Y + zeta) + beta (tags on zeta') in lane l, plus lambda_i <W_l, tags on x>,   W_l = the weights on x of -Lin_l(<a, x>)
  hand, step 12, context cx:  omega, then the hash on cx, these 83 bytes and the five sums as one list
  on the messages: no mark in S, tags and ranges;   then all digit tests, in one act with those of the proofs (section 8);   the write of marks;   K9
```

After the digit tests of step 5 a party erases values, tags, keys and pads of the places 0 to 50 and all that stands by column. The key of draws, which forms $`\mathsf{y}`$ and the masks, goes at Multiply. The pair keys, which form the pads, stay. A call erases those of its group. A party lists 888 bytes and hands $`\lceil 18.5h\rceil + 34`$ and the counters to each partner at Upload, 146 in the early test and 179 in a Check.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 1 | labels, places, slices | formed | the set-up's sid from the store, the prover, sid, the use; rank in $`S`$ and $`g`$; each place carries one sample |
| | $`\mathsf{er}`$, $`\mathsf{dt}`$, masks | formed | the key of draws; a number for the listed places and for each partner, and for each partner and column |
| | listed samples | free | 888 bytes for each member, the own at the own place; they enter the digest |
| | handed samples, counters | tested | one frame from each partner; its tag on step 1 and cx1, which holds the sender's listed samples as the party took them; $`h`$ samples with unused bits zero; counters in their one form; else free; kept as keys |
| 2 | own piece of toss 1 | as the base | it leaves only after these tests |
| 5 | $`\chi`$, $`W`$, lanes | formed | toss 2, under two labels; the masks serve this one message |
| | $`\rho_j`$, $`\bar{u}`$, hash | tested | one message from each partner, under its tag on step 5 and the digest after toss 2; three residues below $`Q`$; before these, no member marked; the digit test of each partner, also after a failure; the write of marks; then K4 |
| Check | $`\omega_j`$, hash | tested | one message from each partner, under its tag on step 12 and the own cx; five residues below $`Q`$; before these, no member marked; the digit test on keys that step 5 has tested; the write of marks; then K9; the call that sent on this cx serves once |

**Table 4.** The rows of the session's table in L10 that change. In its other rows the words on differences, covers, $`\xi`$, $`\xi'`$ and the second hash fall, and all other fields stay.

## 7. The proof of a score

All values of this section lie modulo $`P`$. A block has one use, which names it. Its places 0 to 399 serve the leaf, 400 to 465 the first stage, those from 466 on the second stage, and $`557 + 20i`$ to $`576 + 20i`$ the masks of *slice* $`i`$. So the number of a place fixes its stage and its verifiers. ctx is the name of the block (J6). A row is taken if $`0 \lt m_0 \lt 2^7`$, $`0 \le m_1 \lt 2^{11}`$, $`0 \lt b \le 45{,}200`$, $`\tau \in \lbrace 49, 60\rbrace`$, $`\lvert C\rvert \lt 2^{40}`$ and $`2^{28} \le s_{\max} \lt 2^{32}`$, for its constant $`C`$ and slack $`s_{\max}`$.

| Stage | Values, in the order of their places |
|-|-|
| leaf, 400 | $`\mathbf{a}`$ (257), $`\kappa_0, \dots, \kappa_{127}`$, the five bits of $`j`$ and of $`j'`$ (lowest first), $`E`$, $`\mu`$ (4) |
| first, 66 | $`\mathsf{y}`$ (59), $`\mathsf{e}`$, $`g_1, \dots, g_6`$ |
| second, 91 or 90 | top, the products $`p_0, p_1, p_2`$, $`r`$, $`\beta`$, and the limbs of the eleven ranges below, lowest limb first |
| masks, 20 | three elements of $`\mathbb{K}`$ by their coefficients, and five masks of the column test |

**Table 5a.** The values. $`E`$ and $`\mu`$ are the padded shares of L9.

*Ranges.* A range is its least value plus limbs under weights. In their order: gap (3 limbs), kgap ($`[0, 31]`$), low (7), high (4), $`x_1`$ (8), $`x'_1`$ (8), $`n_{\rm a}`$ (10, and one more of weight 450,475, from $`-1{,}200{,}000`$), $`e_{\rm a}`$ (8, from $`-2^{15}`$), $`n_{\rm b}`$ (8, from $`-2^{15}`$), $`n_0`$ (10, from $`-2^{19}`$) and slack ($`[0, 2s_{\max}]`$, from $`-s_{\max}`$). A count $`n`$ stands for the weights $`1, 4, \dots, 4^{n-1}`$. An interval $`[0, R]`$ has a *free bit*: $`n`$ is least with $`2 \cdot 4^n \gt R`$, the last weight is $`w = \min(4^{n-1}, \lfloor(R - 4^{n-1} + 1)/3\rfloor)`$, and the bit weighs $`w' = R - 4^{n-1} + 1 - 3w`$.

```text
split:    coins = the bytes of S_split(toss seed, the last six bytes of ctx), low four bits first, one coin u for each entry by rows;   O1 = floor((O + u) / 16),   O2 = O - 16 O1
witness:  g_1, g_2 and gap from 4101^2 - |a|^2;   g_3, g_4, g_5 and kgap from floor(b^2 / tau) - |kappa|^2;   g_6 and high from hi - r;   each g is the integer root of what is left
          low = r - lo;   pad = isqrt(b^2 - |kappa c|^2), x = the rest, beta = x mod 2, x_1 = floor(x / 2), x'_1 = pad - x_1 - beta;   k = (kappa c, pad)
          f1 = <k, O1 a>, f2 = <k, O2 a>;   n_a = (f1 + 2^15) >> 16;   n_1 = (16 f1 + f2 + 2^19) >> 20;   e_a = f1 - 2^16 n_a;   n_b = n_1 - n_a;   n_0 = 16 f1 + f2 - 2^20 n_1
          slack = o - E - C + m0 r n_1 + m1 r^2, centred;   refuse unless each entry of a and kappa lies in [-2^13, 2^13), r in [0, 2^15), j and j' in [0, 32), each range holds and the link is true
limbs of v:  take the least value off;   if v > 3 (sum of weights), take w' off;   from the top, each limb is the least that leaves v <= 3 (sum of the weights below)
```

Here $`\lVert\kappa\rVert^2 = \kappa_0^2 + 2\sum_{t \ge 1}\kappa_t^2`$, $`\kappa c`$ is the product with the self-adjoint element of G5 ($`\kappa_{256-t} = -\kappa_t`$, $`\kappa_{128} = 0`$), $`O`$ is the rounded rotation of J3, and lo and hi are the ends of the shell that the shifted indices name.

**Constraints.** A name of a range stands for its value with no free bit, and fit($`t`$) is $`t(t - w')`$. Let $`\mathsf{I}`$, $`\mathsf{lo}_1`$, $`\mathsf{hi}_1`$, $`\mathsf{lo}_2`$ and $`\mathsf{hi}_2`$ be the polynomials of [Table 5 of the proof](../proofs/glaze-lasting-samples.md#6-the-proof-of-a-score), each of degree 1 in every bit. In a term of these polynomials that holds bits 0 and 1 of $`j`$, bits 0 and 1 of $`j'`$, or bits 2 and 3 of $`j'`$, the value $`p_0`$, $`p_1`$ or $`p_2`$ stands for both. Each line below must be zero, and the order is that of the weights.

```text
each limb d:  d (d - 1) (d - 2) (d - 3)          each of the ten bits and then beta:  t (t - 1)          e^2 - 1          p_0, p_1, p_2 less the product of its bits
top - I(j)          r - lo1(j) - top lo2(j') - low          hi1(j) + top hi2(j') - r - g_6^2 - high
|a|^2 + g_1^2 + g_2^2 + gap - 4101^2          fit(floor(b^2 / tau) - |kappa|^2 - g_3^2 - g_4^2 - g_5^2 - kgap)
|kappa c|^2 + pad^2 + 2 x_1 + beta - b^2, for pad = x_1 + x'_1 + beta          <k, O1 a> - 2^16 n_a - e_a          <k, O2 a> - 2^20 n_b - n_0 + 16 e_a
fit(m0 r (n_a + n_b) + m1 r^2 - E - slack + o - C)          mu_i + lambda'_i E - l_i (4)          y_i + e (G x)_i - z_i (59), for x = (a, kappa, g)
```

**Steps.** Draws are those of L2, under a key from 64 bytes and sid. Noises are of the chain $`\mathsf{er}`$, and a hash takes the samples of a stage packed as one list.

```text
block draws:  on S_block-draws(ctx, seed of the block);   call draws:  on S_call-draws(ctx, bytes of the call);   D = the stream S_trial(ctx, bytes of the call)
leaf of the attempt with number a:   salt = 32 bytes of draw (salt, a);   400 samples under the noise (leaf, a);   leaf = 48 bytes of S_leaf(ctx, a in 8 bytes, salt, samples)
trial t = 0 .. 4095:   y from D as in J5, at sigma = 3,427,648;   e = 1 - 2 (lowest bit of 8 bytes of D);   66 samples under the noise (first, t)
          G = 59 rows of 391 values from S_matrix(statement, leaf samples, first samples), each row read as in J5;   v = G x;   z = y + e v
          A = |v|^2, B = |<z, v>|;   ex(x) = ms(2^14 x, 87,629,727,456,289,083,434,027,389,325,180, 64), which is x / (2 sigma^2 ln 2) at 100 bits
          lg1 = ex(2 B - A) - 2^4,   lg2 = 2 (ex(2 B) + 2^4);   coin 1 has the chance 2^-max(lg1, 0), drawn from D as in J5, with no added 2^-110;   each power of 2 is formed within 2^-108, and 2^0 exactly;
          coin 2 is u (1 + 2^-lg2) 2^-min(max(-lg1, 0), 1) < 1 for the top 120 bits u of 128 more, at 120 bits;   keep if both hold, |z|^2 <= 838,744,748,261,826 and each |z_i| <= 4 sigma
then:     the second samples under the noise (second, 0);   listed = path, salt, all samples as one list, z_i + 2^24 in 25 bits each
          S_weights(statement, leaf samples, first samples, z as sent, second samples) gives pd (64 bytes), then five draws mod P for each weight chi
          context = S_proof-string(pd, path and salt in one part)
toward h on slice i:   20 masks = draw (mask, i), their samples under the noise (masks, i);   counters and tags on all listed places and the slice, with the dithers (dither, 20 h + c)
          S_columns(pd, prover and h in one part (one byte each), samples of the masks, counters) gives five lanes, each one draw mod P for each place but the last five
          handed = samples of the masks, u bar and U_1, U_2, U_3 (20 residues), counters, the hash of section 3 on context;   its sums are those of the column test and then U_0
```

The two coins keep a trial with the chance of the signed test at $`\mathsf{M} = 2`$, rounded up by a factor under $`1 + 2^{-94}`$. Time shows the count of trials, the second draws for $`\mathsf{G}`$ and the count of tries of the sampler of $`\mathsf{y}`$, and nothing else of a dropped trial.

**The check.** Let $`F(K, \Delta)`$ be the sum of all constraints under their weights on elements $`K_v`$ of $`\mathbb{K}`$, where a term of degree $`d`$ takes the factor $`\Delta^{4-d}`$. For joined tags $`M_v`$ and values $`w_v`$ let $`F(M + \Delta w, \Delta) = \sum_eF_e\Delta^e`$ as a polynomial in an unknown $`\Delta`$, with $`F_e`$ in $`\mathbb{K}`$ and $`F_4 = 0`$ on a true witness. Mask $`s \lt 3`$ has the value $`\mu_s`$ with the coefficients $`5s, \dots, 5s + 4`$, and the tag $`M'_s = \sum_iX^iM_{5s+i}`$ in $`\mathbb{K}`$, and its key joins alike. The prover puts $`U_e = F_e + M'_e + \mu_{e-1}`$, with the terms that exist. The verifier solves $`U_0 = F(K, \bar\Delta) + \sum_s(K'_s\bar\Delta^s - U_{s+1}\bar\Delta^{s+1})`$.

A listed part has 4,325 bytes beside its path, or 4,318 with 15 limbs of slack. A handed part has 322 bytes, the counters (81 in the mean) and its tag.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| all | numbers, challenge, rotation, shifts, $`\lambda'`$, toss seed, labels | formed | row, the kept $`\tilde{c}_k`$, toss seed and both sids; the row is taken, and the challenge has $`\tau`$ signs |
| List | $`\mathbf{a}`$, $`j`$, $`j'`$, salt, noise | formed | the block's seed; the noise and the salt name the attempt; all leaves take the same places, and no sample leaves |
| Prove | witness | formed | leaf values as at List, $`r`$ from Commit; all ranges and the link are tested before the first trial, with one verdict |
| | $`\mathsf{y}`$, $`\mathsf{e}`$, coins, masks, noises, dithers | formed | the bytes of the call; a noise names stage and trial or slice; dithers and counters come after the kept trial, once for a verifier |
| | $`\mathsf{G}`$, pd, both kinds of weights, context | formed | the three hashes and the string |
| Answer | path, salt, 400 samples | tested | lengths formed; they give the leaf under the own ctx and attempt, which section 8 tests |
| | 66 and 91 or 90 samples | tested | through pd, under the tag; count from the row, unused bits zero; else free; read once, for hashes and keys |
| | $`\mathsf{z}`$ | tested | 59 entries of 25 bits, unused bits zero; the bound, on integers; through pd, under the tag |
| | statement, $`\mathsf{G}`$, pd, weights, split, tables | formed | the own statement; toss seed; all constraints in their order |
| | 20 samples, 20 residues, counters, hash | tested | counts formed, residues below $`P`$, one form of counters; the tag on the own context (section 8); then the digit test, on all places and columns, with the own number and slice |

**Table 5b.** The inputs of the proof.

## 8. Pool and signing

A pool is that of L9 in its plain form. Rounds, heads, states, Commit, Reveal, Score and Weigh stay, and these lines change.

```text
refuse unless:  the tests of L9, but for the range of kappa;   the key has the plain form at level 192;   section 7 takes the numbers of the row, and they are those of the own group
task    = design "glaze/sp", name S_pool-task(B, K_b, g, n, d, tree in 4 bytes each (one part), far (8 bytes), sn, name of the store, form (5 bytes))
start   = S_pool-coins(...) on the hedged bytes of L9;   draws = S_list(the 64 bytes, sid, party):  the secret of Toss (32), B seeds of blocks (32 each)
List    = B nodes and the commitment of J6 to the secret;   node = 48 bytes of S_node(ctx, root of the tree of J6 over the leaves of section 7)
round 1 = commitments to two tosses, List, the engine's samples, the samples of y;   beside: one message for each partner, rising
Prove:    the tests, l, V1 and df of L9;   statement = S_statement(content, dg, party, k, ctilde_k, the five values (o, l) in 28 bytes, the row's record)
          send l, df, the listed part of section 7, and for i = 0 .. T - 2 the handed part toward the member at place + 1 + i, on slice i,
          under its tag (step 13, the context of section 7), each after its length;   then, also at a failure that spends the block, wipe as in L9, and wipe directions, indices and radii of the block, the bytes of the call and this proof's witness, y, e, v, masks, noises, dithers and tags on samples;   a failure wipes the called nonce too;   key, store and session stay
Answer(the messages of Check, rising;   the listed parts of the T - 1 members before the party, the nearest first;   their handed parts, each after its length):
          for each proof: counts, ranges and the bound on z, on the own statement;   path and leaf give the kept node;   the tag
          the tags and ranges of Check;   then the digit tests of all proofs and of Check in one act, the write of marks, K9;   label, masks and response as in L9
```

Places count modulo $`T'`$. Each refusal at Answer ends the pool, once the first tests of L4 and L9 have passed (the load of the pool, no write owed, no verdict that waits) and the request names a block in its state. A witness that misses a range or an equation at Prove spends block and group, and nothing leaves.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Prove | that of J7, plus 2 | $`22 + \mathrm{db} + \mathrm{lb} + (T - 1)\mathrm{hb}`$ |
| Weigh | $`12 + 22T' + \mathrm{db}`$ | $`179(T' - 1)`$ |
| Answer | $`12 + 179(T' - 1) + (T - 1)(\mathrm{lb} + \mathrm{hb})`$ | $`640\ell_{\rm z}`$ |

**Table 6.** Lengths in bytes, with db and $`\ell_{\rm z}`$ as in L9, lb the length of a listed part with its path, and hb that of a handed part with tag and length.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | kind of proof, places, verifiers | formed | the store's form and the design in the task name this proof; $`T`$ from the key, the order from the set; the duty on one form for a key (section 9) stands for a word in the row's record |
| 1 | $`\kappa`$; $`\tilde{E}`$, $`\tilde\mu`$, seeds | trusted; formed | the loaded key; as in L10; a leaf is formed at List and again at Prove, and only the called one leaves |
| | entries of List | tested | as in L10; the nodes are kept |
| | messages beside the channel | tested | one for each partner, with lengths that fill the bytes; then section 6 |
| Prove | $`k`$, group, sum, seeds, scores | as the base | L10; the state of the block is taken first, and it spends all places of the block |
| | verifiers, slices, long tags | formed | the $`T - 1`$ places after the own one; the load of the pool |
| Answer | listed and handed parts | tested | one of each from the $`T - 1`$ members before the party, and no other; lengths formed or framed; section 7; path at the place and depth that $`k`$ and $`K_b`$ give; the tag on the own context |
| | messages of Check | as the base | section 6; their tags before any digit |
| | verdicts | formed | all digit tests run, also after a failure; one bit for each partner joins its proof and its Check, so one refusal and the mark show, and not which test failed; one write; then K9 |
| coordinator | replies | free | it tests lengths, frames, and the ranges of links and differences |

**Table 7.** The rows of L10 on pool and signing that change. Rows on the tossed form fall.

## 9. What the host must ensure

Section L11 applies, except for the duties of the tossed form and the item on pools of the joined form. [A sample host](../code/glaze/lasting-levers/support/host.rs) meets the duties on disk, counts and order, with the same exceptions as in L11. It writes a word for the form beside its counts. An empty folder accepts this word whatever the key has already served, so the caller also records the word outside the disk when it takes on the key, and checks it at each opening, including an opening by a host of another form. The caller also keeps both counts outside the disk and passes them at each opening, as L11 specifies. The sample's file of counts and its file with the number of openings each carry a digest, as [the definitions](definitions.md#stores) ask, and the sample refuses a count lower than one seen in the same opening. A damaged file bars the opening until the operator removes the folder and passes the kept counts, which loses the store. The duties below are in addition to those of L11. The rule against rollback carries more weight here than in L11: twenty lost marks give all digits of a pair,<sup>[measured](../code/calc/security/randomness-glaze-samples-restores.py) at full size, in about 20,000 sessions</sup> and at 17 of 25 [the bound](../proofs/glaze-lasting-samples-state.md#2-lost-marks) is void from 14 at the cap on set-ups, and from 16 after one ([section 10](#10-limits-costs-and-test-vectors)). Each clone made before a digit test counts as a lost mark.

- *One form for a key.* A key that serves this form serves no pool of the joined form, no store of L4 and no set-up of L5, before, beside or after, and one count of set-ups serves the key. A set-up counts as serving. The record of a row has no word for this proof, so no test stands for this duty. The crates of both other forms would take the key. So the trial of key generation runs on the store, after a set-up for this kid. All parties set the same word before they run the key, under each record of a description. It is kept for $`g`$, the party, $`T`$ and its $`N`$ keys, and it outlasts the disk, each drop of the key and each loss of its name, as the count of set-ups does.
- *Which keys.* The key was made for the plain form. The test reads the form that row and entry name, so the entry's form comes from the store of the key and never from the list of the call alone. The key comes from a deal or from versions 2 and 3 of key generation, since the theorem does not name version 4.
- *The store stays secret for as long as recordings matter,* also after a drop. The sample host writes it in the clear and erases it by best effort, so it does not meet this duty alone. [Section 10](#10-limits-costs-and-test-vectors) says what an open store reveals.
- *No start comes twice.* Known, chosen or repeated bytes are borne [by the hedge](../proofs/glaze-lasting-samples-state.md#6-chosen-bytes) while the own key and the draws with no hedge stay secret, counts never repeat and the bytes beside the list of marks hold the numbers of opening and write (section L11). A repeat of bytes and count breaks this duty, and so does a copy of a live process, in a session, a proof or a set-up. A count that falls within one opening, beside a stuck or chosen source, repeats a start. So a host refuses such a count and bars the opening on a damaged file of counts or openings, as the sample host does. [Section 10](#10-limits-costs-and-test-vectors) says what a repeat reveals.
- *One build.* Two builds that differ in a formed value, such as a table, a range, an order or a vector $`\mathsf{va}`$, keep valid tags and mark an honest prover for good, and so does a fault in a verifier's digit or key. In [the attack tests](../code/experiments/attacks-glaze/tests/lasting_samples.rs), a build that moves one entry of each rotation ([the variant](../code/experiments/attacks-glaze/variants/lasting-samples-other-build.toml)) marks an honest prover and is itself marked, and one digit or one entry of a long key off by one marks an honest prover. So parties run only builds that pass the vectors, and each change of a formed value takes a new number of the form. A build for real keys can pass only part of them ([section 10](#10-limits-costs-and-test-vectors)).

## 10. Limits, costs and test vectors

This form's limits follow in order of severity, with the most serious first. Why they hold is set out in [the proof](../proofs/glaze-lasting-samples.md#9-rules-and-limits), and the limits of L12 apply here as well.

- A store, once opened, exposes its holder's past. The store's own secret opens every sample its holder has sent, so that with recordings it discloses $`\kappa`$, directions, radii and shares in all opened leaves, together with the share of $`\mathsf{sk}`$.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_samples.rs) on the form for use: direction, $`\kappa`$, radius and five shares of one leaf, the 47 masks of a session in class A of the levers, and the share (8,192 values); [computed](../code/calc/variants/lasting_samples_toy.py) on toy sizes</sup> [Section 9](#9-what-the-host-must-ensure) gives the duty that guards against this.
- Repeating bytes and count, or copying a live process, sends two samples at the same place and exposes the difference of their values. From copies of a process, six proofs on one block recover $`\kappa`$ and the direction using only listed bytes, fresh bytes included,<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_samples.rs), with a lattice step</sup> and [eight](../proofs/glaze-lasting-samples-state.md#7-repeats-and-clones) suffice with elimination only.<sup>proof</sup> A single repeat in a set-up lets a corrupt partner obtain two long keys under two digits and, through them, all of the own secret.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_samples.rs) on the form for use: all 9,984 entries, then share and engine key at T = 2; [computed](../code/calc/variants/lasting_samples_toy.py) on toy sizes</sup> For the attack, a coordinator must play back a recording of the honest partners, and the party whose start repeats must hold no store at its second start, as on a disk that is put back.
- The first lost mark removes [9.3 bits](../proofs/glaze-lasting-samples-state.md#2-lost-marks) from a pair, more than in L12. Twenty lost marks reveal all digits<sup>[measured](../code/calc/security/randomness-glaze-samples-restores.py)</sup> and from there, alongside $`T - 1`$ cheaters, [both keys](../proofs/glaze-lasting-samples-state.md#4-from-lost-marks-to-the-keys).<sup>proof, but for an estimated count of releases and a [measured](../code/calc/variants/lasting_levers_key.py) decoding</sup> If every mark is kept, a guess of digits passes with probability $`2^{-82.8}`$ at 17 of 25 and the cap on set-ups, multiplied by the number of key-generation runs on a generated key, and a pool's run errs with probability under $`2^{-131.2}`$.
- An honest prover can be marked without a fault, with probability below $`2^{-41}`$ per session and the same again per call when $`N = T`$. When $`N \gt T`$, the missed-key term is below $`2^{-48}`$ for a session of 25 at the caps and $`2^{-54}`$ for a call, with a dealt key or a single key-generation run, in addition to the other terms of [the theorem](../proofs/glaze-lasting-samples-state.md#5-false-marks-and-progress). This term rises with the number of starts, reaching under $`2^{-19}`$ for a party among 25 at $`2^{32}`$. A verifier with a fault or [another build](../code/experiments/attacks-glaze/variants/lasting-samples-other-build.toml) will also mark it.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_samples.rs)</sup> Its sole way back is a new set-up among all $`N`$.
- The store doubles in size, and a second long-term module-LWE instance is added per party and start of a set-up. Under [adaptive corruption](../proofs/glaze-lasting-samples-adaptive.md#1-the-game-and-the-results) both instances lose up to 21.0 bits to a guess at 17 of 25. With one key-generation run the bound then keeps ML-DSA-65's level in gates: on row 142 for 12 corrupt parties and approvers after one start, for 7 after $`2^{10}`$ starts with one store and for 4 after $`2^{10}`$ stores; on row 147 for 11, 7 and 4; and on row 211 for none.<sup>[estimated](../code/calc/variants/glaze_lasting_samples_adaptive.py)</sup> A coordinator with no accomplices can use up starts and force further stores and runs.
- At 25 parties an honest set-up ends with probability close to $`2^{-19}`$, which happens when a difference exceeds its 14 bits.<sup>[estimated](../code/calc/variants/lasting_honest_rates.py), on a normal tail</sup> [Checks in the engine itself](moulin-unaided-engine.md#7-checks-and-rules) end an honest set-up more often, with probability of roughly 0.5% at 25 parties.<sup>[computed](../code/calc/moulin/engine_layouts.py)</sup> Every end of this kind uses up a start.
- The key may not be used by any other form. Hence a veto through $`\mathsf{tr}`$, a mark, a lost party or the cap on set-ups can end a key that is in use, not just the form.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_samples.rs) for the veto: the coordinator of a set-up adds one to the square and all parties store; a pool under another coordinator ends at the test of squares, and one under this coordinator signs</sup> Before any use of the public key, trial pools should sign under a second coordinator, both on sets covering all $`N`$ and on one set per party that leaves that party out, because a dealer of false points can help the sets containing it to sign. Errors fitted to the set of a trial nonetheless pass it.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-veto-dealer.out) on the base form at 7 of 10: 8 of 120 sets stay sound, and one without the cheater signs</sup>
- Because a proof convinces only the single verifier it is made for, a failed proof identifies its sender at most to that party, and only under the conditions of Theorem 5 (b) of [the proof on state](../proofs/glaze-lasting-samples-state.md#5-false-marks-and-progress).

A set-up used 24 rounds, 45.9 MB sent, 36.4 MB received and 44 core-seconds at 17 of 25, and 37.2 MB, 30.3 MB and 34 core-seconds at 13 of 19.<sup>[measured](../benchmarks/designs/glaze-lasting-levers.md), with AVX2, on five keys each</sup> With no lever, the first signature of a set on row 142 (17 of 25, on fours) needs 149 kB sent and 185 kB received over 17 rounds.<sup>[computed](../proofs/glaze-lasting-samples.md#8-rounds-and-prices)</sup> [The specification of the levers](glaze-lasting-levers.md#6-duties-limits-costs-and-test-vectors) gives the measured costs of signing.

[The crate's vectors](../code/glaze/lasting-samples/vectors) come in one file per part (arithmetic, samples, set-up and relation). Sections 6 and 8 have vectors only as [the levers](glaze-lasting-levers.md#6-duties-limits-costs-and-test-vectors) amend them. Complete runs use a form that only tests have, with small ranks and, apart from the set-up at 4 of 4, low trees. There is a proof at every $`\tau`$. Reduced modulo $`P`$, samples and tags lose the noises and dithers of section 7 to rounding. For that reason the last lines of [relation.txt](../code/glaze/lasting-samples/vectors/relation.txt) contain digests of the rests (four proofs, two of them after dropped trials) and of the dithered numbers in all 20 columns (two proofs). These lines require the feature for tests. One further line of that file contains a $`\mathsf{G}`$ with a second draw. Because the set-up runs on an insecure test engine, none of the vectors shows the lattice engine. The set-up is run at 3 of 5, 4 of 4 and 13 of 19; two squared ciphertexts, two groups and a deal at $`T \gt 13`$ appear nowhere but in the vectors of L12. The weights of step 10 are fixed by two lines at the full form, at 17 of 25 and at 2 of 32, the second being the size at which they read the most coefficients of $`\gamma`$ (step 9 of L5). At $`N - T \gt 6`$ no run reads them. [A second program in Python](../code/glaze/lasting-samples/reference), written from this text, forms every line again apart from the inputs in relation.txt, which it treats as given. It mirrors the code in the order of a party's own draws and in the insecure engine, and the tests in keys, dealt stores, small forms and seeds. The crate's tests switch on a feature for tests. A [build without it](../code/experiments/lasting-without-lab) covers just the four tasks at the full form and its own vectors on one run at 5 of 5, which are written by the build with the feature, are formed by no second program and show no noise or dither of section 7. It follows that no build for real keys covers all vectors, and such a build can fulfil the duty of section 9 only on these four lines and this run.
