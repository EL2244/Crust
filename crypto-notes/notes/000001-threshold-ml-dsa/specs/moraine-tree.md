# Tree Moraine: specification

In [tree Moraine](../ideas/aggregate/merging.md), inner proofs merge in pairs, in any order and by parties that hold no signature, before one outer proof ends the chain. This file gives what differs from [two-layer Moraine](moraine-two-layer.md), whose terms, hashes and verifier steps it keeps. The inner proofs are those of [the ring digest](two-layer-variants.md#1-the-ring-digest), in the form for [one message](two-layer-variants.md#3-inner-proofs-on-one-message). The *middle proofs* use the inner format of section 2, parts of which [the form near category 3](two-layer-variants.md#2-the-form-near-category-3) uses as well; it relies on section 7 of [the outer proof](aggregate-proof-system.md#7-the-verifier) and on [the inner proof's round form](aggregate-inner-proof.md#1-parameters-and-round-forms). The outer proof is [two-layer Moraine's](aggregate-proof-system.md), over a table of its own and with `lu = 5` in some layouts (section 7): a bank then has `2^lu` instances, a front row has `fv = lu + 1 + lf` coordinates in the round order `u_3..u_(lu-1), j, bk, u_0, u_1, u_2`, and `logical(p) = p[lu..lu+6] || p[0..lu] || p[lu+6..mu]`. Outer tree and round calls are keyed as in two-layer Moraine. [The proof](../proofs/aggregate-tree.md) states the relations and the bound, and [the code](../code/aggregate) implements the calls.

## 1. Interface and classes

The version byte is `0x6f`. All signers sign one message. `Wrap`, `Join` and `Aggregate` take only proofs that passed `CheckInner` or `CheckMiddle` under their header and `M'`.

| Call | Output |
|-|-|
| `Register, Open` | as two-layer Moraine, with the ring digest's matrices and the classes below: $`N \le 16{,}384`$, and `H = 2^ln` keys a shard |
| `ProveInner(tables, M', signatures)`, `CheckInner` | an inner proof of one shard |
| `Wrap(header, M', inner proof)` | a middle proof of one tuple |
| `Join(header, M', middle, middle, sw)` | a middle proof whose tuples are the sums of the children's tuples in the order `sw` |
| `CheckMiddle(header, M', middle)` | accept, or a refusal |
| `Aggregate(header, M', middle proofs, parameter set)` | an aggregate over one to four middle proofs (of three, the last is repeated), whose depth byte `dp` is the least that their levels admit |
| `Verify(header, M', aggregate, need, max_depth)` | the signers' indices, or a refusal |

| $`N`$ | `(lc, ln)` | shards | keys per shard, `H` | signers per inner proof | system bytes, `k = 1; 2; 4` |
|-|-|-|-|-|-|
| 1 to 256 | 8, 8 | 1 | 256 | 240 | 157, 159; 161, 163; 165, 167 |
| 257 to 1,024 | 10, 10 | 1 | 1,024 | 1,008 | 173, 175; 177, 179; 181, 183 |
| 1,025 to 16,384 | 14, 10 | 16 | 1,024 | 1,008 | 205, 207; 209, 211; 213, 215 |

The system byte is `8 lc + 93 + 4 log2 k + 2 f`, for an outer proof over `k` middle proofs, with `f = 0` for the small set and 1 for the fast one. Here `nu = ln` and `ht = lc - ln`, so an inner proof at `lc = 14` carries four siblings and has 757,025 bytes. A stack `(MU, MR, lty)` has `2^lty` tables and `NV = MU + MR + 2 + lty` coordinates, and `lty` is the third integer of its term list. A key's label is [that of the outer proof, section 6](aggregate-proof-system.md#6-tables), with `0x6f` for `0x7d` and `lc` for `nu + ht`, but `0x6f + 2^8 lc + 2^16 ln` for the middle system (section 3), which has no system byte. A key's prefix is the one given there, with `lu` for 6, `lty` for the 4 after `MR`, and 45 for `NV`. The middle system's prefix has one word 0 for `5, gm`, each level as `k, rate, grind, ecap`, the count of families and the families, and kind 2 for tables 0 and 1.

## 2. The inner format

The *inner format* is section 7 of [the outer proof](aggregate-proof-system.md#7-the-verifier) with challenges in $`\mathbb{E}_4`$, the inner transcript, no nonces before rounds, and the opening below. `Plain` is [the inner proof's round form](aggregate-inner-proof.md#1-parameters-and-round-forms), and `rev_f` reverses `f` bits. Its steps, in order:

```text
Core(system, code, stmt, proof):                # code is the table number, 0 or 1
 1  refuse unless stmt[0] = 1, |stmt| <= 2^sl, and stmt[1] is odd and below 2^16.  Init(stmt[1]); absorb code, stmt[1..]
    ReadK (a salt); cap_0 = ReadDigests(2^capb_0)
 2  Keccak: as 7.1 of the outer proof over E_4 with ChalE and ReadE, with no Pow, and with the top point
    zeta = ChalE, t = ChalE, r0 = (t, t^2, t^4, ...)
    ring switch: ch_0, ch_1 = 2 ChalE; xi_0 = 1, xi_(i+1) = xi_i frob^i(ch_(i div 32))
    T_bits = sum_(i<64) xi_i sum_z X^z frob^i(s_z)
 3  rows: tau = (t, t^2, t^4, ...) with m coordinates, t = ChalE; the rounds of step 5 of the outer verifier; va, vb, vc = 3 ReadE
    require wl (va vb + vc) = claim; rs = 2 ChalE; T_rows = sum_(i<3) eq(rs, i) (va, vb, vc)_i
 4  ts = (t', t'^2, t'^4, ...) with sl - 1 coordinates, t' = ChalE; m1, m2 = 2 ChalE
    low_i = Y^(i mod 4) (1, ts_0)[i div 4] for i < 8 (ts_1 is not used); word 8 j + i of the statement weighs low_i eq(ts[2..], j)
    T_st = sum over the statement's words of weight times word; claim = T_bits + m1 T_rows + m2 T_st
 5  p = Open(claim); at its final point vM = ReadE and
    w0(p) = sum_(i<64) xi_i eq(frob^i(rp), p) + m1 vM
            + m2 (sum_(i<8) low_i eq(q[0..3], i)) eq(ts[2..], q[3..sl]) eq(q[sl..mu], (2^mu - cut - 2^sl) >> sl),  q = logical(p)
 6  the fresh claim: P = logical(p) || 0^(MU - mu) || rx || 0^(MR - m) || rs || (code, 0, 0, 0), value vM
    refuse unless every word was read
```

*The opening.* Level `i` has `(k_i, rate_i, grind_i, ecap_i, fam_i)`, with `t_i = sum_(f in fam_i) 2^f` queries, `wq_i = ceil(t_i / 3)` index words and a cap of `2^capb_i` digests, `capb_i = fam_i[0] + ecap_i`. Rows are `Enc` of the columns as in section 7.2 of the outer proof, hashed with `dom` 1 and the tag. Nodes hash two children with `dom` 2 up to the cap. Rows above level 0 are elements in turn, four words each. Caps are sent in pairs: pair `j` holds entries `2 rev(j)` and `2 rev(j) + 1`, with `rev` on `capb_i - 1` bits.

```text
Open(claim):
  for each level i:
   1  k_i Plain rounds; cf = their challenges, the last drawn first
   2  not last: cap_(i+1) = ReadDigests(2^capb_(i+1)); z_i = ChalE; v_i = ReadE.   last: G = ReadList(2^n_i)
   3  Grind(grind_i); iw = wq_i ChalW; gamma_i = ChalE
      query q of family f, member j: x_q = ((iw_(q mod wq_i) >> 21 floor(q / wq_i)) mod 2^(depth_i - f)) + 2^(depth_i - f) rev_f(j)
   4  for each query in order: take its row and its path by Hint; require the path to the cap
      claim += sum_j gamma_i^(j+1) val_j, with val = (v_i if not last), then FoldRow of queries t_i - 1 down to 0
  n_last Plain rounds; p = all challenges in reverse order; require p_b != 0 for b < n_0; gp = G~(p[0..n_last]); require gp != 0
  w = w0(p) + sum over levels of gamma_i prod_(b<n_i) (1 + p_b + z_i^(2^(n_i - 1 - b))) (not last)
                               + the next powers of gamma_i times prod_(b<n_i) (1 + p_b + p_b cm(x_q >> b)), queries t_i - 1 down to 0
  require w gp = claim
FoldRow(row) = sum_j eq(cf, j) row_j, over words of K at level 0 and elements of E_4 above
```

## 3. Middle proofs

A *tuple* is a bitmap `b` over the list's $`2^{lc}`$ indices, a count `nl` of inner proofs, a count `ns` of signers and a *digest sum*: the sum, entry by entry and as integers, of parts of the digest words of its inner proofs. A middle proof holds two tuples, which may share indices. Its *level* is 65 for a wrap and above both children's for a join, where an honest prover takes the higher child's plus 2. So a middle proof of level `63 + 2 d` has depth at most `d`.

*The digest sum.* Of an inner proof's 2,928 digest words ([the ring digest](two-layer-variants.md#1-the-ring-digest)), a digest sum keeps three parts: `Y1` (18 bits) and `Y2` (26 bits) for each of the 4,096 coefficients of `c1` (the digest's part $`\mathsf{D}`$), and `Y4` (26 bits) for each of the 2,816 coefficients of `c2` (its part $`\mathsf{D}'`$). Column `w = 4 p + u` (part `p`, `u < 4`) holds coefficient `x = 64 u + 16 a + i` of part `p` at bit `4 i + a`, and coefficient `x` of part `p` is coefficient `16 x + p` of the ring element. Bit `e` of `Y1` is in word `64 e + w`, of `Y2` in word `1,152 + 64 e + w`, and of `Y4` in word `2,816 + 44 e + w`: 3,960 words. A wrap takes `Y1` from planes 28 to 38 plus 2,046 times plane 39, `Y2` from planes 40 to 58 plus 523,895 times plane 59, and `Y4` from planes 80 to 98 plus 523,895 times plane 99 of the digest words. Then, modulo $`P`$, `c1 = 2^14 Y1 + RX Y2 + e1` and `c2 = RX Y4 + e2`, with remainders in `[0, 25,590]` and `[0, 67,084,670]` <sup>[proof](../proofs/aggregate-tree.md#2-digests-and-ranges)</sup>.

*The statement of a middle proof* has these words, with `wb = 2^lc / 64`.

| Words | Content |
|-|-|
| 0; 1 | 1; the level |
| 2..9; 9..16 | the key of the class's *middle system*; `top` |
| 16..23; 23..32 | `sg_0..sg_6`; zeros |
| 32..216 | the accumulator: 45 coordinates from the highest down, then the value |
| 216.. | `b^0` (`wb` words), `words(M')` (27), `nl^0, ns^0`, digest sum `Y^0` (3,960), `b^1` (`wb`), `nl^1, ns^1`, `Y^1` |

*The middle system* of a class has the stack (20, 19, 4) and two circuits, in the inner format (section 2) under $`H_{\mathrm{in}}`$ with the statement's salt. Its term list also holds the inner proof's tables at 8 to 13. A proof of level `lv` runs its transcript and trees under the tag `lv`, and its fold of claims under `lv XOR 1`. A fold in the tree absorbs `J`, the key of its own system and then its claims, no message digest, and has no fixed coordinate. The outer circuit's fold absorbs `J`, its own key and the middle system's key before its claims. A circuit verifies a child under table 0 or 1: the lowest bit of the table number is a witness word held to 0 or 1, and the three higher bits are the constant 0. Each of the two circuits has its rule on its own level, which fixes that bit. Word 0 of a child's statement is the parent's constant 1, and words 23 to 31 are the constant 0. No witness word stands for them, since a free word 0 would void each constant of the child's circuit.
- *The wrap* (table 1) states: the inner verifier accepts on `com`, `words(M')`, the bitmap and the digest words; the descriptor of `com` climbs to `top` along `ht` witness bits, each held to 0 or 1; the level is 65; tuple 0 has the inner proof's bitmap at the place of the shard that these same bits name and zero in all other words, `nl = 1`, `ns = s - 16 >= 1` for the inner statement's word `s` (16 plus the bitmap's weight) and the digest sum of its digest words; tuple 1 is zero; the accumulator folds the inner verifier's five claims.
- *The join* (table 0) states: both children's middle proofs verify; their key, `top`, salt words and `words(M')` are the statement's; each has a level that is odd and from 65 to 127; its own level is of the same kind and above both; for a bit `sw`, its tuple `r` is the first child's tuple `r` plus the second child's tuple `r XOR sw`, where the two bitmaps share no index, the sums of counts and digest sums carry out of no top bit, `nl <= 64` and `ns <= 6,048`; the accumulator folds four claims, each child's accumulated one and then its fresh one.

*Bytes of a middle proof:* a byte (1 for a wrap; 0 for a join that sends tuple 0 alone; 2 for a join that sends both), the level byte, the bitmap of each sent tuple (`ceil(N/8)` bytes each), then `nl`, `ns` (one word each) and the digest sum of each sent tuple in turn, the accumulator (184 words) and the proof. An unsent tuple is zero. A proof has 23,215 words at `lc = 8` and 23,635 at `lc = 10` and 14.

```text
CheckMiddle(header, M', bytes):
 1  Unsupported: a header of another version
 2  Length: the bytes do not have the length that their first byte (two tuples if it is 2, else one), N and the class give
 3  Bitmap: a bit from N on, or a sent tuple with no bit set
 4  Proof: an even level, or one outside 65 to 127; a first byte other than 1 at level 65, or other than 0 and 2 above it;
    nl outside 1 to 64, or ns above 6,048 or other than the bitmap's weight, in a sent tuple
 5  build the statement; Proof unless Core(the middle system, code: 1 at level 65, else 0) accepts,
    and Tab at its fresh point and at the accumulator's point give their values                        # section 2
```

## 4. The aggregate

*Statement of the outer proof:* as in two-layer Moraine, with the accumulator of the middle system's 45 coordinates carried whole, and after it the bitmap, filled with zeros to `wb` words, `words(M')`, the middle system's key and the word `64 + 2 dp`. Its circuit states that word 1 is 65535 and, for each of `k` middle proofs: the middle proof verifies in the inner format (section 2); its level AND NOT `0x3e` is 65, and its level is below `64 + 2 dp`; the key in its statement is the middle system's key that this statement names, and its `top`, salt and `words(M')` are this statement's. Each bitmap word is the OR over both tuples of all middle proofs, and overlaps are allowed. The accumulator is the fold under the tag 65534, proof by proof, of each middle proof's accumulated claim and fresh claim (`J = 2 k`).

*Bytes:* the system byte, the depth byte `dp`, the bitmap (`ceil(N/8)` bytes), the accumulator (184 words, as in the statement) and the outer proof. The outer proof's system has the stack (18, 17, 1), (19, 18, 1) or (20, 19, 1) for `k = 1`, 2 or 4, and the point `P` of its step 7 ends in one zero.

```text
Verify(header, M', bytes, need, max_depth):
 1  Unsupported: a header of another version, a malformed message or need, or max_depth outside 1 to 32
 2  Length: no 2 bytes, the bitmap and whole words, or more than the class's longest aggregate
 3  Bitmap: a bit from N on, or no bit set
 4  TooDeep: dp > max_depth.  BelowNeed: the weight of the bitmap misses the need
 5  Proof: the first byte is no system byte of the class
 6  Proof: fewer than 184 words.  Take the accumulator and build the statement
 7  Proof unless OuterVerify(system, id, statement, proof) accepts, with Tab of the system's own table in w0
 8  Proof unless Tab of the middle system at the accumulator's point equals its value
 9  return the set indices
```

`dp = 0` gives the word 64, which no middle proof's level passes. The longest aggregate of a class has `2 + ceil(N/8) + 8 W` bytes, where `W` is the class's largest count in section 7 (8,951, 8,981 or 9,011), the accumulator included.

## 5. What the caps allow

A tuple holds at most 64 inner proofs and 6,048 signers, and an aggregate at most eight tuples. A join refuses an overlap in both orders exactly if one tuple of one middle proof shares an index with each tuple of the other. Any 11,088 indices in at most 32 disjoint inner proofs fit two tuples of 16, in one middle proof of depth 6: sort the inner proofs by size and deal them to the tuples in turn, so that the two sums differ by at most 1,008 and each is at most 6,048 <sup>sketch</sup>. A middle proof of level `63 + 2 d` holds at most `2^(d - 1)` inner proofs.

## 6. What the caller must ensure

[Section 11 of two-layer Moraine](moraine-two-layer.md#11-what-the-caller-must-ensure) holds, with these additions. Its item 6 covers both term lists that `Verify` reads, the outer system's and the middle system's, with the keys of [the pinned values](aggregate-pinned-values.md#3-tree-moraine).

1. At each check that counts, an application passes a `max_depth` of 7 by default, the depth of a balanced tree over 64 inner proofs. The format admits depths up to 32. The default rests on a model of cost in which circuits have no addressed memory and hash calls cost near their full price. Under the errors of the inner premise (one gate a call, proved terms for advice), the bound supports depth 3 or less at 16,384 keys <sup>[estimated](../security/recursion-tree.md#advice)</sup>. We know of no attack at any depth.
2. Anyone can prove a set again at a larger `dp`, so all checks of one application pass one `max_depth`. `Aggregate` checks its own output, but only a party's own call of `Verify`, with its need and its `max_depth`, counts.
3. Anyone can send one middle proof to many mergers, and its set may be new to each. An index stands in at most two inner proofs under any middle proof, so at most eight joins that take the sent proof as a child enter one aggregate. No liveness is claimed for mergers that join all that comes, or that have not agreed who takes which indices. Anyone can also raise a middle proof's level or fill its second tuple, so a middle proof shows both. A merger picks middle proofs by them and by their sets and counts. It merges no deeper than the cap of the checks that will read the aggregate, less the joins that are still to come after this merge, which the application counts for each place or round.
4. The claims hold for at most 16,384 honest keys over the life of all lists under the version byte. The depths of item 1 are read at that count, and [fall with more keys](../security/recursion-tree.md#supported-depth-at-concrete-parameters).

## 7. Parameters

Layouts are `(mu, lu, nb, na, m, sl, cut)`. Levels of the middle system are `(k, rate, grind, ecap; families)`, and levels of an outer proof `(k, rate, gq, t)`.

| | `lc = 8` | 10 | 14 |
|-|-|-|-|
| middle system: layout | 20, 6, 128, 29, 19, 13, 344064 | 20, 6, 149, 29, 19, 14, 229376 | the same |
| middle system: levels | (6, 7, 22, 2; 5, 4, 3, 2) (5, 10, 20, 2; 5, 3, 0) | the same | the same |
| outer layout, `k = 1` | 18, 6, 46, 1, 17, 8, 36864 | 18, 5, 94, 1, 17, 9, 32768 | 18, 5, 95, 2, 17, 9, 28672 |
| `k = 2` | 19, 6, 91, 1, 18, 8, 73728 | 19, 5, 185, 1, 18, 9, 65536 | 19, 6, 94, 2, 18, 9, 57344 |
| `k = 4` | 20, 6, 181, 1, 19, 8, 147456 | 20, 6, 185, 1, 19, 9, 131072 | 20, 6, 186, 4, 19, 9, 114688 |
| outer proof: `gm` | 401 | 465 | 465 |

| System bytes, `lc = 8, 10, 14` | Levels of the outer proof | `W` |
|-|-|-|
| 157, 173, 205 | (6, 13, 218, 18), (4, 17, 87, 14) | 6,155; 6,180; 6,198 |
| 159, 175, 207 | (6, 10, 342, 24), (4, 14, 151, 17) | 6,775; 6,805; 6,829 |
| 161, 177 | (6, 12, 215, 20), (5, 17, 151, 14) | 6,932; 6,959 |
| 209 | (6, 13, 346, 18), (5, 17, 151, 14) | 6,778 |
| 163, 179 | (6, 9, 85, 27), (5, 14, 272, 18) | 7,869; 7,903 |
| 211 | (6, 9, 85, 27), (4, 13, 402, 19) | 7,927 |
| 165, 181, 213 | (6, 11, 214, 22), (5, 16, 86, 15) | 7,889; 7,911; 7,933 |
| 167, 183, 215 | (6, 8, 342, 30), (5, 12, 86, 20) | 8,951; 8,981; 9,011 |

Each layout and key is fixed by the public constants. Each line of an outer proof meets $`2^{-142}`$ <sup>[computed](../proofs/aggregate-rounds.md#12-the-other-forms)</sup>.

## 8. Round errors

A middle proof takes no sample of its first commitment, so each round before the opening pays for the whole list at the Johnson radius. At section 7's parameters each line meets $`2^{-218}`$, the least being 218.09 <sup>[computed](../proofs/aggregate-rounds.md#12-the-other-forms)</sup>. The outer proof's rounds are those of two-layer Moraine. The bound over a tree of depth `D` rests on a premise on recursion at each of `D + 1` levels ([the proof](../proofs/aggregate-tree.md); [the note on recursion in the tree](../security/recursion-tree.md)).

## 9. Known answers

- [The pinned values](aggregate-pinned-values.md#3-tree-moraine) give all keys and `vk` in full.
- The three keys of [the variants' answers](two-layer-variants.md#4-known-answers) have an $`\mathsf{id}`$ that begins `4dd1b89118cb641d`.
- For the system byte 173 at `dp = 3`, `words(M')` fill words 232 to 258 of the statement, the middle system's key fills 259 to 265, and word 266 is 70.
