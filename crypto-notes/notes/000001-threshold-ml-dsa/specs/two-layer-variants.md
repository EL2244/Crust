# Two-layer variants: specification

The two forms of [two-layer Moraine](moraine-two-layer.md) specified in this file each alter parts of it. The *ring digest* (section 1) moves the digest from the module to a ring of degree 4,096, and [tree Moraine](../ideas/aggregate/merging.md) uses its inner proofs. The form *near category 3* (section 2) adopts the ring digest, one message and a drawn salt. It puts the digest of one inner proof into its statement, and its outer proof proves this statement at a target of $`2^{-206}`$. Section 3 supplies the inner proofs on one message for this form and for tree Moraine.

Version byte `0x77` marks the ring digest, and `0x6b` marks the form near category 3. In the header, in the head of $`H_{\mathrm{salt}}`$ and in key labels, `0x7d` gives way to a form's version byte. No two forms share calls or keys, `vk` included, and a form's calls refuse a header of another version and a system byte of another form. For as many as 1,024 keys, and under one drawn salt, the forms with the ring digest share key tables and `top`, so the one difference between their headers is that byte. Each section mentions only what differs, and outer tree and round calls are keyed the same way as in two-layer Moraine.

## 1. The ring digest

*Classes.* They are the module form's, with 16 spare slots, and `H = 2^nu - 16` keys per shard in the class of four shards (`nu = 12`): an inner proof holds at most 240, 1,008 or 4,080 signers, and a list at most 16,320 keys. The system bytes are 17, 19 (`nu = 8`, one proof), 21, 23 (four), 113, 115, 117, 119 (`nu = 10`) and 25, 27, 121, 123 (`nu = 12`).

*Registration.* A key's matrix is a *pair* `(a, b)` of ring elements, in the place of $`\mathbf{G}_j`$ and $`\mathbf{G}'_j`$. Cut the first 51,600 bytes of $`H_{\mathrm{mat}}`$'s stream on the address, under the label `aggregate/ring-pair`, into 8,600 integers of 6 bytes, take each modulo $`2^{46}`$, and keep those below $`P`$. The first 4,096 kept are `a`, the next 4,096 are `b`. The pair is short, and Register refuses it, if fewer than 8,192 are kept. An absent key has `a = b = 0`.

*The relation.* Over $`\mathbb{Z}_P[X]/(X^{4096}+1)`$, *part* `t < 16` of `f` is `f_t(Y) = sum_u f[16 u + t] Y^u`. A signature's element `d_j` has its digits `dg_0..dg_10` ([inner proof, section 2](aggregate-inner-proof.md#2-slots)) as parts 0 to 10. The digest $`(\mathsf{D}, \mathsf{D}')`$ rounds `c1 = sum_j a_j d_j` and `c2 = sum_j b_j d_j`, over the signers' slots `16 <= j < s`. Spare slot `k` holds part `k` of `c1` as `lo_0 + 64 Z(1) + RX Z(2)`, and, for `k < 11`, part `k` of `c2` as `hi_0 + 64 Z(3) + RX Z(4)`.

*Digest words.* They are words `112..240` of spare slot `k`'s plane block for `k < 16`, then words `320..400` for `k < 11`: 2,928 words, from blocks 7 to 14 and 20 to 24. They show planes 28 to 59 (bits 8 to 19 of `Z(1)`, and `Z(2)`) and planes 80 to 99 (`Z(4)`).

*Read and Decode*, which only a reduction runs. Read takes the formulas for `c1` and `c2` above with every other plane set to zero and each shown plane at its whole weight. This gives $`\mathsf{D}`$ on all 16 parts and $`\mathsf{D}'`$ on parts 0 to 10. The remainders are `lo_0` plus 64 times bits 0 to 7 of `Z(1)`, at most 17,974, and `hi_0 + 64 Z(3)`, at most 67,084,670. The trapdoor is one element `v` with `b = v a + e` at each address, plus $`\Lambda`$ at the marked one. Decode is [the module form's](extractable-digest.md#5-the-trapdoor) with `v` for $`\mathbf{K}`$, half of the [allowed remainders](extractable-digest.md#7-the-ring-form) (25,590 and 67,084,670) for $`\rho/2`$, and parts 0 to 10 for the entries that hold digits.

*The key table.* A key has 69 rows in each half: rows 0 to 36 as in the module form, `R[37 + t] = a_t` and `R[53 + t] = b_t` modulo `q_hf` for `t < 16`. A half lists `(c, h)` for `c = 37..69` with `h` innermost, then the power columns, then `(c, h)` for `c < 37`. A row holds half 0's `276 + np` values and half 1's first `128 + np`: `202 + np` words. The tree's domains are `0x5800a + 2^8 nu` for rows and one more for nodes.

*The ring check.* Put `o_k = wr^(7 + k)` for `k < 27`. For a slot with key rows `R`, `a<t> = R[37 + t]` for `t >= 0` and `Y R[53 + t]` for `t < 0`, and `b<t> = R[53 + t]` or `Y R[69 + t]`, and

```text
A_i(Y) = sum_(k<16) o_k a<k - i> + sum_(k<11) o_(16+k) b<k - i>
quot = (on sum_(j<s) eq(tf, j) g_j + sum_(j<s) sum_(i<11) A_i dg_(j,i) - sum_(k<16) o_k c1_k - sum_(k<11) o_(16+k) c2_k) / (Y^256 + 1)
```

Check 1 takes `sw1 = sum_(k<16) o_k e[k][0]` and `sw2 = sum_(k<11) o_(16+k) e[k][0]`. Checks 2 to 4 sum `y_q` over the 276 columns, with `wc[37 + t] = sum_(i<11) phi_i oa(t + i)` and `wc[53 + t] = sum_(i<11) phi_i ob(t + i)`. Here `oa(k) = o_k` and `ob(k) = o_(16+k)` (zero from `k = 11` to 15) for `k < 16`, and `oa(k) = r o_(k-16)`, `ob(k) = r o_k` for `k >= 16`. The segments of the link are the module form's.

*Other steps.* `s` is 16 plus the bitmap's weight, the start's length word counts 2,928 digest words, and `O2` sums over 69 rows. `CB` is blocks 7 to 14 and 20 to 24 for all 16 spare slots, so blocks 20 to 24 of slots 11 to 15 are zero. The nonce before `wr` has 17 bits. R7 starts at `p_0 = chi^16` and sums `cR` over `16 <= x < s`. Link 1's slot point has 4 coordinates, and its value and weight read the 2,928 digest words. The message table has rows 0 to 15 for the first message, and row `15 + a` for message `a`.

*Lengths and parameters.* An inner proof has 76,270, 91,431 or 113,797 proof words, and 634,521, 756,801 or 936,225 bytes in all. These are [the module form's counts](../code/calc/aggregate/spec-numbers.py) less `16 t` proof words, since each of the `t` openings of the key table has a row of `202 + np` words in place of `218 + np`, and less 7,344 of its 10,272 digest words. Each system has the levels of its place in [the module form's table](aggregate-proof-system.md#10-parameters), and these layouts.

| Bytes | `MU, MR` | `mu, nb, na, m, sl, cut` | `gm` | Most words, with accumulator |
|-|-|-|-|-|
| 17, 19 | 20, 18 | 20, 128, 1, 18, 8, 393216 | 401 | 7,505; 8,439 |
| 113, 115 | 20, 19 | 20, 149, 1, 19, 8, 294912 | 401 | 7,635; 8,623 |
| 25, 27 | 21, 19 | 20, 179, 1, 19, 9, 131072 | 465 | 7,907; 8,495 |
| 21, 23 | 22, 21 | 22, 510, 2, 21, 9, 1572864 | 465 | 9,206; 9,940 |
| 117, 119 | 22, 21 | 22, 593, 2, 21, 9, 1179648 | 465 | 9,488; 10,264 |
| 121, 123 | 22, 21 | 22, 713, 2, 21, 10, 589824 | 18 | 9,594; 10,430 |

The round of `wr` errs with `max(33 e_0, 27 e_1)` before its nonce, and all rounds meet their targets <sup>[computed](../proofs/aggregate-rounds.md#12-the-other-forms)</sup>. The longest aggregate has 79,525, 82,117 or 83,445 plus `4 bw` bytes, which is five bytes and eight for each word of the class's largest count in the table ([test](../code/aggregate/verify/tests/classes.rs)).

## 2. The form near category 3

*Classes.* $`N \le 1{,}024`$, `nu = 8` or 10, one inner proof of the ring digest on one message (section 3), and at most 240 or 1,008 signers. The system bytes are 61, 63 (`nu = 8`) and 93, 95 (`nu = 10`). Register takes a drawn salt alone, and refuses the kind "hashed" (SaltKind) after Empty and before TooMany. Rebuild also refuses (OtherHeader) a header whose salt equals the hashed salt of the list in its order on the bits that the inner hash reads, that is with the low five bits of word 5 cleared in both, under any version byte. This check guards against slips only. It refuses the hashed salt under any version byte and whatever its five unused bits, but a salt that differs from the hashed salt in any one of the bits that the inner hash reads gets past it, and so does the hashed salt with its first bit changed, under another label or made constant <sup>[measured](../code/experiments/attacks-moraine/tests/callers_lists.rs)</sup> ([output](../code/experiments/attacks-moraine/variants/callers-lists.out)). The verifier's [unit test](../code/aggregate/verify/src/key_list/tests.rs) pins the bytes of the refused salt and checks the five unused bits of word 5. The drawn salt remains trusted. A caller may hedge it as in [section 11, item 2](moraine-two-layer.md#11-what-the-caller-must-ensure) of the scheme, with this form's version byte in the head. Under a bad source this leaves the level of hashed salts, which this form does not claim.

*What is shown.* Of the inner proof's 2,928 digest words, the aggregate shows the 2,064 in blocks 9 to 14 and 22 to 24. Shown word `96 k + r` is digest word `128 k + 32 + r` (`k < 16, r < 96`), and shown word `1,536 + 48 k + r` is digest word `2,080 + 80 k + r` (`k < 11, r < 48`). They are read as `c1` and `c2` with all other planes set to zero, each shown plane at its whole weight. The remainders are then `lo_0` plus 64 times bits 0 to 15 of `Z(1)`, in `[0, 4,195,894]`, and `hi_0 + 64 Z(3)` plus `RX` times bits 0 to 7 of `Z(4)`, in `[0, 17,173,431,230]`. A reduction that holds the trapdoor decodes this value as in section 1, with half of these two bounds for $`\rho/2`$.

*The statement* has words 0 to 31 as in two-layer Moraine, the accumulator with its fixed coordinates, and then the bitmap (`2^nu / 64` words), `words(M')` and the 2,064 shown words. The circuit states that word 1 is 65535, that the descriptor of `com` is `top`, that the inner verifier accepts on `com`, the statement's bitmap and `words(M')`, that each shown word is the digest word that this verifier absorbed, and that the accumulator is the fold of its claims. *Bytes:* the system byte, the bitmap (`ceil(N/8)` bytes), the shown words, the accumulator's 172 free words and the proof. The fold takes five claims. It absorbs `J`, the system's key and the claims as in two-layer Moraine, but no `md`. Verify refuses in this order: Unsupported; Length (no byte, no bitmap and whole words, or more than the longest); Bitmap (a bit from $`N`$ on, or no bit; the circuit's test `s <= S` refuses too many); BelowNeed; Proof (the system byte, fewer than `2,064 + 172` words, the proof, or a test of `Tab`).

*The outer proof* follows [that of two-layer Moraine](aggregate-proof-system.md), to which the section numbers below refer. It has the stack `(20, 18, 4)` or `(20, 19, 4)` and these steps. It has no block of nonces. `ReadE` and `ChalE` take four words of the outer transcript, lists are limb-major, and roots are absorbed. `T_st` and the statement's weight are those of [the inner format](moraine-tree.md#2-the-inner-format), steps 4 and 5.

```text
 1  require stmt[0] = 1 and |stmt| <= 2^sl; compute st; absorb id, a zero word, stmt[1..], one proof word; root = 6 words (read)
 2  z_s = ChalE; v_s = ReadE                                   # a sample that fixes one codeword of level 0's list
 3  Keccak over E' = K[Z]/(Z^3 + Z + 1): as 7.1 of the outer proof, with ReadE', ChalE' (three words each), a ReadList of
    three limbs, the top point drawn coordinate by coordinate, and Grind(ceil(log2 deg) + 14) for each Pow(deg)
 4  delta = 8 ChalE; T_bits = sum_(i<64, l<3) eq(delta, i + 64 l) limb_l(sum_z X^z frob^i(s_z))
 5  rows as in the inner format (tree Moraine, section 2, step 3)
 6  ts = (t', t'^2, t'^4, ...), sl - 1 coordinates, t' = ChalE; m1, m2, m3 = 3 ChalE
    claim = T_bits + m1 T_rows + m2 T_st + m3 v_s
 7  Open (below); at the final point vM = ReadE, and
    w0(p) = sum_(i<64, l<3) eq(delta, i + 64 l) coef_l(prod_b (1 + p_b + frob^i(rp_b)(Z)))
            + m1 vM + m2 (the statement's weight) + m3 prod_b (1 + z_s^(2^b) + p_b)
    where frob^i(rp_b)(Z) has its three limbs as coefficients of 1, Z, Z^2, and products are taken modulo Z^3 + Z + 1
 8  require that no word is left, Tab(P) = vM at the fresh point P (table 0), and Tab at the accumulator's point = its value
```

*Grind* reads one proof word as the nonce and tests the next drawn word as a nonce of [section 3 of the outer proof](aggregate-proof-system.md#3-the-outer-hash) does. *The opening* is the inner format's (tree Moraine, section 2) with these changes: each level's tree climbs to its root, hashed as in the outer proof, but to 6 words (so a node's head counts 12), with the tree numbers and heights of the outer proof; query `q` takes `x_q = (iw_(q mod wq) >> 32 floor(q / wq)) mod 2^depth` from `wq = ceil(t / 2)` words; the rows of a level are opened together as in [section 7.3 of the outer proof](aggregate-proof-system.md#73-the-opening); and the last level is *direct*: it draws no `gamma` and adds no term, and each row comes without its first element, set so that the row folds to `Enc(G)(x)`. The verifier refuses there if some `cf_b` is 1.

| System bytes | Levels `(k, rate, grind, t)` | `W` at `nu = 8; 10` |
|-|-|-|
| 61, 93 | (6, 12, 406, 31), (5, 15, 404, 25) | 17,357; 17,551 |
| 63, 95 | (6, 10, 86, 37), (5, 14, 281, 26) | 17,919; 18,149 |

The layouts `(mu, nb, na, m, sl, cut)` are (20, 128, 1, 18, 12, 393216) and (20, 149, 1, 19, 12, 294912). A key's prefix has one word 3 for `5, gm`. The rounds before the opening meet $`2^{-206}`$ after their nonces, and so do the opening's lines at these parameters <sup>[computed](../proofs/aggregate-rounds.md#12-the-other-forms)</sup>. The longest aggregate has `1 + ceil(N/8) + 8 W` bytes, with the class's larger `W`, which counts the shown words and the accumulator.

## 3. Inner proofs on one message

Tree Moraine and the form near category 3 take one message $`M'`$ for all signers. Their inner proofs have no message digest and no claim on a message table. The start absorbs `vk`, `words(M')`, the length word `|st| + pad + 2,928`, `st` without `md`, `pad = (16 - (35 + |st|) mod 16) mod 16` zeros and the digest words. Each slot below `s` takes `words(M')`, so `Mv = sel MM`, with `MM` the value of one row of the table. The verifier computes this value, in a circuit as well, from the bits of the statement's 27 words, so it is not a hint here, and five claims leave.

## 4. Known answers

A value after "begins" is bytes, byte 0 first. Take the three keys from seeds of 32 bytes equal to 0, 1 and 2, at weight 1, under the salt of bytes 0 to 55. The first key's stream begins `1e79962df5e82c4a`, 8,439 draws are kept, the first is 45,033,496,934,686 and draw 8,191 is 63,716,363,293,281. `top` begins `dc69468ba86bf442`, and $`\mathsf{id}`$ begins `717c4b410e61cb3e` under `0x77` and `81abc47bdf2bc8b6` under `0x6b`.

[The pinned values](aggregate-pinned-values.md) give all keys and `vk` in full.
