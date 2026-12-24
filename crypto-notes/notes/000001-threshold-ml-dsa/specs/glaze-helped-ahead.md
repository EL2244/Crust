# Pingo with helpers ahead: specification

This file lays down the precise steps of Pingo with helpers ahead, for the crate in [code/glaze/helped/src/ahead](../code/glaze/helped/src/ahead/README.md) and for any implementation that interoperates with it. A named set of $`f + 1`$ key holders signs with no other holder taking part, drawing on a pool that $`2f + 1`$ holders prepared before the message. Any such set qualifies on a ramp. On a triangle it must be a set that can be active. Of all $`N`$ holders, at most $`f`$ are corrupt, and the signature passes an unmodified ML-DSA-65 verifier.

Both a plain form and a form with a secret coin are specified. The file is built on two other specifications, and anything it adopts from them intact is cited by section:

- the plain form of [Pingo's specification](pingo.md), referred to as *the base*;
- the keys of [Pingo with helpers](glaze-helped.md), referred to as *the online file*.

A description of the construction is in [its page](../ideas/test-hidden/pingo-helpers-ahead.md). [One proof](../proofs/pingo-helpers-ahead.md) lays out the steps, and [a second](../proofs/glaze-helpers-whole.md) supplies the keys, the rows and the theorem. [A third](../proofs/pingo-helpers-ahead-as-specified.md) takes the step to the form specified here. The code lives in [code/glaze/helped](../code/glaze/helped/src/ahead/README.md).

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Overview

The pool is prepared by a set $`S`$ of $`T = 2f + 1`$ *holders*, for a set $`A \subset S`$ of $`f + 1`$ *signers*. The $`f`$ holders in $`S`$ but not in $`A`$ are *helpers*. All signers approve the message, draw nonces and lock their responses.

In the last round of the base, every holder sends its part of a check. Since that part is linear in values fixed before the message, a helper sends its products with all of these values in advance, under pads held by the signers. These products are the helper's *deposits*, and the coordinator keeps their sums.

Blocks are grouped into *series*. The blocks of one series share a set of masks, and each series is for one proof. In the form with the *secret coin*, the holders make a coin in shares, and the first level of the folding reads it. That brings the deposits for a series down from 345 to 98 values per signer.

| Phase | Rounds | Who replies | What happens |
|-|-|-|-|
| Name | 1 | holders | the request names $`A`$, the form and the series |
| Engines | as in the base, and 32 or more with the secret coin | holders | the coins, and with the secret coin its powers |
| Roots | 1 | signers | masked $`\kappa`$, and one root for each series |
| Toss, Echo | 2, then a delivery | holders | the toss; tags on its result; the helpers deposit and leave |
| Commit, for each block | 1 | signers | as in the base |
| Reveal, Score | 1 each | signers | as in the base, with no gates |
| Prove | 1, or 3 with the secret coin | signers | the series is taken; the proof, in one part or in two around the coin |
| Open | 1 | signers | the check value, under a blind and a screen |
| Answer | 1 | signers | parts of the keys, and the locked responses |

A signing block lasts five rounds after the message (seven with the secret coin), and a block in which no attempt passes lasts two.

## 2. Conventions and parameters

[Section 2 of the base](pingo.md#2-conventions) holds.

The places list the members of $`A`$ first and then the helpers, each part in rising order. So the signers have the places 0 to $`f`$, and the slot of a signer is its place. Groups, shares, rests, tags, hand pads and locks name parties, never places.

A pool has one turn, number 0, with $`A`$ as its active set. A pool has $`n`$ series of $`m`$ blocks of $`K`$ attempts. Block $`b`$ lies in series $`b \mathbin{//} m`$, and a series takes 2 bytes.

$`L_j`$ is the weight of place $`j`$ among all $`T`$ points, and $`L'_i`$ is the weight of place $`i`$ among the first $`f + 1`$. Both are given by the formula of [section 5 of the base](pingo.md#5-values-from-seeds).

All labels that begin with helped are new. Tests keep their names from the base and the online file, and the new tests are (D1) to (D12).

**The second field** $`\mathbb{L}`$ is the field $`\mathbb{F}`$ of [section 6 of the base](pingo.md#6-the-coins). An element takes 32 bytes, and every string of 32 bytes is an element.

- There $`\phi_U(j)`$, $`L_j`$ and $`L'_i`$ are read over its subfield $`\mathbb{K} = \mathrm{GF}(2^8)`$ of that section, and all signs are plus.
- A prime marks the twin in $`\mathbb{L}`$ of a value modulo $`P`$. It has this meaning in $`\lambda'`$, $`a'`$, $`\nu'_i`$, $`\xi'_i`$, $`e'`$, $`\Delta'`$ and the $`y'`$ of section 7, and in no other name.
- For $`f + 1`$ words of 13 bits, bits($`x_0, \dots, x_f`$) is the element whose bit $`13p + l`$ is bit $`l`$ of $`x_p`$, and whose other bits are zero. Bits are counted through the element's 32 bytes, from the low bit of the first byte.

**Rows.** A row has $`T' = f + 1`$ and cells of 10 bits. The rows are:

- the rows of [Table 1 of the online file](glaze-helped.md#3-parameters) on a triangle;
- that table's three rows on a ramp with $`T' = f + 1`$;
- the five rows of Table 1 here.

Derived numbers, shells and entries are [the base's](pingo.md#3-parameters).

**Table 1.** Rows that serve this file only, from [Table 3 of the proof](../proofs/glaze-helpers-whole.md#3-the-rows).

| Key | $`N`$ | $`f`$ | dev1 | dev2 | $`B`$ | $`\Lambda`$ | $`n_E`$ | Bt | $`v_0`$ | $`v_1`$ | far | extra |
|-|-|-|-|-|-|-|-|-|-|-|-|-|
| ramp | 11 | 5 | 122,500 | 21,750 | 0.1024 | 2.38 | 16 | 619,632 | 880 | 3,095 | 5,888 | 53 |
| ramp | 13 | 4 | 120,000 | 21,500 | 0.0966 | 2.05 | 15 | 584,536 | 758 | 2,974 | 5,888 | 52 |
| ramp | 13 | 6 | 123,500 | 22,350 | 0.1120 | 2.81 | 17 | 677,723 | 1,038 | 3,254 | 6,144 | 54 |
| triangle | 17 | 8 | 122,500 | 22,250 | 0.0973 | 2.78 | 17 | 588,772 | 1,027 | 3,243 | 6,144 | 56 |
| stock triangle | 17 | 8 | 115,000 | 24,250 | 0.1294 | 3.68 | 19 | 783,012 | 1,360 | 3,576 | 6,400 | 56 |

**Table 2.** The keys of its ramps, in the units of Table 2 of the online file, which has the keys of all other rows.<sup>[computed](../code/calc/variants/helped_keys_rows.py)</sup>

| $`N`$; $`T'`$ | $`g'`$ | $`L`$ | piece | size $`s`$: noise; weights |
|-|-|-|-|-|
| 11; 6 | 6 | 60 | 324,735,767; 13,628,535 | 2: 1,739,461,755; 73,001,862; weights 75,852; 25,292. 4: 2,242,274,919; 94,103,962; weights 42,491; 3,363; 3,084; 3,735 |
| 13; 5 | 9 | 60 | 608,811,615; 25,550,652 | 3: 7,892,807,713; 331,245,945; weights 17,257; 4,530; 3,713. 7: 5,897,862,513; 247,521,936; weights 15,443; 970; 337; 254; 802; 0; 0 |
| 13; 7 | 7 | 420 | 385,290,779; 16,169,913 | 2: 3,418,042,349; 143,448,658; weights 42,580; 14,738. 3: 8,023,267,345; 336,721,085; weights 14,774; 2,805; 2,913. 5: 3,967,059,965; 166,489,870; weights 24,121; 1,038; 644; 757; 1,256 |

## 3. The key

[Section 4 of the online file](glaze-helped.md#4-the-key) holds, with three changes to the description:

1. The version is 5.
2. The form is 1 for the plain form, 2 for the secret coin, or 3 for both, and takes no other value.
3. $`T_0 = 0`$.

So (G0) (a) reads these values and the rows of section 2, and (G0) (b) tests $`T_0 = 0`$. The level is $`g = N - f`$ on all rows. No step of the online file or of the base runs on such a key, and no step of this file runs on theirs.

For $`S`$ and $`A`$, a holder derives set seeds, pair keys and its own seed as in [section 5 of the online file](glaze-helped.md#5-a-signer-set), on the places of section 2. A signer also keeps the first part of its share in $`A`$ modulo $`q`$, its scaled rest and the Shape of this rest.

A holder refuses unless $`S`$ lists $`T`$ parties below $`N`$ in rising order, $`S`$ includes the holder itself, and:

```text
(D1) A lists f + 1 members of S in rising order, and A can be active
```

## 4. Shared values, places and deposits

[Section 5 of the base](pingo.md#5-values-from-seeds) holds for values modulo $`P`$. All new values modulo $`P`$ have field pieces, except the sums $`s^\circ_{p,l}`$, whose pieces are bits. A value in $`\mathbb{L}`$ is a sum of pieces of 32 bytes, and its point is the sum of $`\phi_U(j)x_U`$ in $`\mathbb{L}`$. The streams gate, key, blind and pad of the base are not read.

**Table 3.** Streams. Here $`s`$ is a series, $`i`$, $`j`$ and $`l`$ are parties, and lists follow slots. A stream under a pair key is Stream(label; $`k_{jl}`$, $`\lbrace j, l\rbrace`$, input), and it gives values modulo $`P`$ by fe and values in $`\mathbb{L}`$ by 32 bytes.

| Label | Seeds | Input | Content |
|-|-|-|-|
| bit, kappa, toss | as in the base | as in the base, with turn 0 | as in the base |
| early | sets without $`i`$ | pid ‖ $`s`$ ‖ $`i`$ | the 258 integer masks of all leaves of the series |
| late | sets without $`i`$ | pid ‖ $`s`$ ‖ $`i`$ | the 53 integer masks of the later entries, then 19 field masks, or 41 with the secret coin |
| helped-series | all sets | pid ‖ $`s`$ | 2 bytes for each slot $`p`$. Bit $`l \lt 13`$ is the piece $`b^\circ_U`$ of $`s^\circ_{p,l}`$, and is not read if $`U`$ holds $`p`$ |
| helped-blind-p, helped-blind-l | all sets | pid | one piece, of the blind $`\lambda`$ or $`\lambda'`$ |
| helped-screen-p, helped-screen-l | all sets | pid ‖ $`s`$ | one piece, of the screen $`a`$ or $`a'`$ |
| helped-factor-p, helped-factor-l | all sets | pid ‖ $`s`$ | one piece for each signer $`i`$, of the factor $`\nu_i`$ or $`\nu'_i`$ |
| helped-first-coin | all sets | pid ‖ $`s`$ | one piece, of the folding coin $`z`$ |
| helped-hand-p, helped-hand-l | $`k_{jl}`$ | pid ‖ $`j`$ ‖ $`l`$ ‖ kind ‖ number | the hand pads from the helper $`j`$ to the signer $`l`$, one for each place of this kind, number and field in Table 4 |
| helped-echo | $`k_{jl}`$ | pid ‖ $`j`$ ‖ $`l`$ ‖ tr | 32 bytes, the tag of the holder $`j`$ for the signer $`l`$ |
| helped-pad-p, helped-pad-l | $`k_{il}`$, in $`A`$ | a digest ‖ a byte | vw ‖ 0: one value, for Open. vw′ ‖ 1: one value for each signer, for Answer. $`\mathsf{vw}_1`$ ‖ 2: one value modulo $`P`$, for Coin |
| mask | $`k_{il}`$, in $`A`$ | vw′ | Vec |
| helped-key-p, helped-key-l | own seed of $`l`$, with the group $`\lbrace l\rbrace`$ | vw′ | one value, the key $`\xi_l`$ or $`\xi'_l`$ |

**Series bits and sums.** The sum $`s^\circ_{p,l}`$ counts the bits $`b^\circ_U`$ over the sets without $`p`$. Its parity is the *series bit* $`\beta^\circ_{p,l}`$.

**The values $`Y^\circ`$ and $`Y_k`$.** The value $`Y^\circ`$ in $`\mathbb{L}`$ has the piece bits($`x_0, \dots, x_f`$). Here $`x_p`$ is the word of the stream helped-series for slot $`p`$, or zero for each slot that $`U`$ holds. The value $`Y_k`$ of the attempt $`(b, k)`$ is formed in the same way from the words of this attempt in the stream bit.

**Pads.** *Pads over* a list of places add the stream with each higher place of the list and subtract the stream with each lower one.

**Places of deposits.** Besides the place of a holder, a place of Table 4 names a product of two shared values.

- The *term* of holder $`j`$ at a place is $`L_j`$ times the product of its two points.
- The *deposit* of a helper is its term plus its hand pads for all signers.
- The *value* of a signer is its term less the hand pads from all helpers.
- The value of the coordinator is the sum of the deposits.

These $`f + 2`$ values sum to the product.

**Table 4.** The places, in their order. The kind takes one byte and the number two.

| Kind; number | Modulo $`P`$ | In $`\mathbb{L}`$ |
|-|-|-|
| 0; 0, once for a pool | $`\lambda \cdot 1`$, then $`\lambda`$ times each of the 128 masks of $`\kappa`$, signer by signer | $`\lambda' \cdot 1`$ |
| 1; the series | the 343 or 96 *places of a prover* below, signer by signer, then $`\nu_ia`$ for each signer | $`\lambda'Y^\circ`$, then $`\nu'_ia'`$ for each signer |
| 2; the block | none | $`\lambda'Y_k`$ for each attempt |

**Places of a prover.** In the plain form, the places of a prover $`p`$ are $`\lambda`$ times each of its 311 masks of entries, its 19 field masks and its 13 sums $`s^\circ_{p,l}`$. With the secret coin they are, in order:

1. the 17 sums for rows of section 6;
2. $`\lambda`$ times the masks of the entries 257 to 310;
3. the sum for $`G`$ of section 6;
4. $`\lambda`$ times the field masks 30 to 40;
5. $`\lambda`$ times the 13 sums.

## 5. The engine for the powers

With the secret coin, each holder gets its points $`\mu_u`$ of $`\lambda z^u`$ for each series and each $`0 \le u \le 30`$. It gets them from [the engine of the proof](../proofs/pingo-helpers-ahead.md#5-a-secret-first-coin). All values lie modulo $`P`$.

Put $`g_0 = \mathsf{pid}`$, and let $`\mu_0`$ be the point of $`\lambda`$. A round has a list of forms.

- St(helped-power-mask; pid ‖ $`r`$) holds one field piece for each form of round $`r`$.
- St(helped-power-blind; $`g_{31}`$) holds one field piece for each place $`v`$, a piece of the blind $`\mathsf{b}_v`$.
- All these values are common.
- A stream of pads gives its pads by fe, one for each form of its round and one at Verdict.

```text
Send(r, forms):   L_j (form - mask) for each form, plus pads over S from Stream(helped-power-pad; k_jl, {j, l}, r || g_(r-1))
Reply e_r:        the sums of the T messages.   (D2) it has one value below P for each form, and no other byte
                  g_r = the first 64 bytes of H(helped-power-chain; r, g_(r-1), e_r);   the wire of a form is e + mask
Rounds u = 1 .. 30:   one form for each series, mu_(u-1) z, with the wire mu_u
Round 31:         the call of round 30 gives, after g_30, a weight w by fe for each series and, within it, each u = 2 .. 30;
                  one form, the sum of w (mu_1 mu_(u-1) - mu_0 mu_u), with the wire D
Verdict, round 32:    y_v = L_j b_v D plus pads over S from Stream(helped-power-verdict; k_jl, {j, l}, g_31 || v),  for each place v
                  send y_v for each v but the own place, in order;   the reply to v is the sum of all messages toward it
                  (D2) the reply is one value below P;   (D3) it and the own y_v sum to zero.   The holder passes with its points mu_u.
```

**Joint rounds.** This engine runs beside [the engine for the coins](pingo.md#6-the-coins). Both start from the act that forms pid.

In round $`r`$, a message and its reply hold two parts, in this order:

1. the part for the coins, if the engine for the coins has a round $`r`$;
2. the part for the powers, if $`r \le 32`$.

The base's Verdict is round 27 + lv, the last round of the engine for the coins. Each chain hashes the part of its own engine.

A holder forms the round and both lengths from its state. An engine that has passed keeps its result until the other has passed. A refusal in either engine ends the pool. In the plain form only the engine for the coins runs.

## 6. The relation and its folding

[Section 7 of the base](pingo.md#7-an-attempt-at-one-signer) holds as printed. [Section 8](pingo.md#8-the-relation-and-its-folding) holds with the changes below, for a proof by $`i`$ on the attempt $`(b, k)`$ in the series $`s`$.

- The prover shows the word $`\chi`$ of 13 bits, the exclusive or of the mask $`\rho_i`$ of its score and its 13 series bits. It travels in 2 bytes, and a value of $`2^{13}`$ or more is malformed.
- The sums $`s^\circ_{i,l}`$ take the place of the $`s_{i,l}`$ in the halves $`t_l`$, in $`\beta_l`$, in (R10) and in Table 8 of the base. The score reads each bit plus $`\chi`$ modulo 2: $`n = o + \sum_l 2^l(\beta_l + \chi_l - 2\chi_l\beta_l) - 2^{13}w'`$. The carry $`w'`$ in Entries reads $`\rho_i`$, as before.
- The name of the proof is the base's, followed by $`s`$ and $`\chi`$.

**The check as a linear form.** A point of the check value is affine in the points of the masks. So a signer and the coordinator apply it to their *values* (section 4) in place of points.

- $`u`$ lists the values at the places of the prover.
- $`u^\kappa`$ lists the values for the masks of its $`\kappa`$.
- *one* is the value for $`\lambda \cdot 1`$.

Claim($`x`$, $`\kappa`$, sums, $`x_\ast`$) gives $`X`$, $`Y`$ and $`Z`$ of the base, with the changes above. It also takes $`x_\ast`$ in place of the base's $`\mu_{18}`$, which is the field mask 18 and not a point of section 5.

```text
Scaled(x, sums, x*) = Claim(x, kappa, sums, x*) + (one - 1) Claim(0, 0, 0, 0),   for kappa_t = one (masked kappa_t) - u^kappa_t
Check(X, Y, Z, h_0, F, masks):   Point of the base on as many levels as F has pairs, from the digest h_0, with these lines changed:
 1  G0 = one F_2l + masks_2l;   G2 = one F_(2l+1) + masks_(2l+1);   Z as in line 1 of Point
 3  for the last value x of F:   gamma = fe of H(fold; the byte 10, the last h, x);   return gamma (X - one x) + x Y - Z

Apply, in the plain form:
 1  x_e = one (masked entry e + its centre) - u_e,   for e = 0 .. 310
 2  return Check(Scaled(x, u_330 .. u_342, u_329), h_0, F_0 .. F_18, u_311 .. u_328)
```

**The first level under the secret coin.** Lay the first 436 positions of $`X`$ and $`Y`$ out in 29 rows of 16 columns:

- position $`p \lt 257`$ goes to cell $`p`$;
- position $`p \ge 257`$ goes to cell $`p + 15`$;
- cell $`c`$ lies in row $`c \mathbin{//} 16`$ and column $`c \bmod 16`$.

The 28 free cells hold the constant 0, with no mask and no sent value.

The following are defined on this layout:

- $`\ell_\iota`$ is the polynomial of degree 15 with the value 1 at $`\iota`$ and 0 at the other points from 0 to 15.
- $`\ell^G_\iota`$ is the polynomial of degree 30 defined in the same way on the points 0 to 30.
- Rows($`V`$, $`\zeta`$) lists $`\sum_\iota \ell_\iota(\zeta)V_{r,\iota}`$ for the 29 rows $`r`$.
- $`G(\zeta)`$ is the inner product of Rows($`X`$, $`\zeta`$) and Rows($`Y`$, $`\zeta`$).
- The 30 *sent points* are 0 to 14 and then 16 to 30, in that order.
- The weight $`w_j`$ of the sent point $`\iota`$ with index $`j`$ is $`\ell^G_\iota - \ell^G_{15}`$ for $`\iota \lt 15`$, and $`\ell^G_\iota`$ otherwise.

For a polynomial $`\ell = \sum_u \ell_u\zeta^u`$, a holder reads its point of $`\lambda\ell(z)`$ as $`\sum_u \ell_u\mu_u`$. Two kinds of sum occupy places of a prover:

- The *sum for row* $`r \lt 17`$ is the sum over $`\iota`$ of $`\lambda\ell_\iota(z)`$ times the mask of the entry $`16r + \iota`$, over the entries below 257.
- The *sum for* $`G`$ is the sum over $`j`$ of $`\lambda w_j(z)`$ times the field mask $`j`$.

A term at such a place is $`L_j`$ times the sum of the products of points.

```text
First part (the prover):    E_j = G(sent point j) - field mask j,   for j = 0 .. 29, with field mask 40 as x*
Second part, at a coin z':  X' = Rows(X, z'), then x*, 0, 0;   Y' = Rows(Y, z'), then 0, 0, 0
                            h_0' = H(fold; the byte 11, vw_1, z', the party i);   Fold of the base on X', Y' from h_0', for l = 0 .. 4,
                            with the field masks 30 to 39, gives F_0 .. F_9, and F_10 is the last X
Apply, with the secret coin:
 1  x_e = one (masked entry e + its centre) for e < 257, and this less u_(e - 240) for e = 257 .. 310
 2  X, Y, Z = Scaled(x, u_83 .. u_95, u_82);   form X', Y' as above
 3  for r = 0 .. 16:   X'_r = X'_r - u_r;   Y'_r = Y'_r - 4 gamma_1 u_r
 4  Z' = one (the sum of w_j(z') E_j) + u_71 + l^G_15(z') Z
 5  return Check(X', Y', Z', h_0', F_0 .. F_10, u_72 .. u_81)
```

## 7. The session

A pool passes through its steps once and in order. A step of the pool that fails, or that comes out of turn, ends the pool. At a helper the pool ends with Echo.

At a signer a block passes through these states in order:

1. Rooted, Committed, Bound, Scored, Proved;
2. with the secret coin, Coined and Folded;
3. Opened.

A step of a block reads $`b`$. It refuses this number, with no change of state, unless the pool is ready and has this block, and then takes the block's state, as in [section 9 of the base](pingo.md#9-the-session). A step that fails sends nothing, and each length is exact.

**Table 5.** Messages, with lengths in bytes. $`\kappa`$ takes $`16(14 + \text{extra})`$. A proof is salt, path, masked entries, $`\chi`$ and $`v`$ field values, in $`\pi = 32 + 64\lceil\log_2(mK)\rceil + \lceil(2{,}843 + 311\,\text{extra})/8\rceil + 2 + 32v`$ bytes, with $`v = 19`$, or $`v = 30`$ for a first part. Lists follow places, but the request of Name lists $`S`$ in rising order.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Name | $`S`$, $`A`$, form (1 or 2), $`n`$, $`m`$, $`K`$ ($`2T + 2(f + 1) + 7`$) | a hash of fresh bytes (32) |
| Engines | the list ($`32T`$), then the joint replies | the joint messages |
| Roots | the last joint reply | a signer: masked $`\kappa`$, then a root for each series (64 each); a helper: nothing |
| Toss | to a signer the messages of Roots of the other signers; to a helper their digest (64) | point of $`\tau`$ (32) |
| Echo | $`f + 1`$ coefficients, lowest first (32 each) | a tag for each signer but itself (32 each), and from a helper its deposits |
| Ready, to a signer | the tags of the $`2f`$ other holders (32 each) | none |
| Commit; Score | as in the base | as in the base |
| Reveal | $`b`$, all cm, the padded sum ($`2 + 64(f + 1) + 1{,}920K`$) | sd (48) |
| Prove | $`b`$, $`k`$, the scores of $`k`$ ($`4 + 2(f + 1)`$) | a proof or a first part ($`\pi`$) |
| Coin, with the secret coin | $`b`$, $`k`$, $`\tilde{c}`$, the scores ($`52 + 2(f + 1)`$), the first parts of the other signers ($`f\pi`$) | a part of $`z`$ (32) |
| Second, with the secret coin | $`b`$, $`z'`$ (34) | a second part (352) |
| Open | plain: as for Coin, with proofs; secret coin: $`b`$, the second parts of the other signers ($`2 + 352f`$) | one value in each field (64) |
| Answer | $`b`$, $`e`$, $`e'`$ (66) | a part for each signer modulo $`P`$, then in $`\mathbb{L}`$ ($`64(f + 1)`$), and a response (3,680) |

Deposits list those of the pool, then those of each series, then those of each block, each time with the values modulo $`P`$ first. Their lengths are:

- $`32(128(f + 1) + 2)`$ bytes for the pool;
- $`32(345(f + 1) + 1)`$ or $`32(98(f + 1) + 1)`$ bytes for a series;
- 32 bytes for an attempt.

The names pid, tr, leaf, cm, pad, sum and ct are the base's, and a call is $`k`$ ‖ $`\tilde{c}`$ ‖ scores.

```text
dg   = H(list; pid, the message of Roots of place 0, ..., of place f)         lst = H(helped-list; pid, dg)
node = as in the base, with the name pid || s || i;   leaf (b, k) has the number (b mod m) K + k among the m K leaves of its series
vw, then one weight for each signer by fe, from H(view; ct, call, the proof of place 0, ..., of place f)          plain form
vw_1 = H(helped-first; ct, call, the first part of place 0, ..., of place f)
vw, then one weight for each signer and gamma_0 by fe, from H(helped-second; vw_1, z', the second part of place 0, ..., of place f)
vw'  = H(helped-sums; vw, e, e')                     lock = Vec(H(helped-lock; vw', i, xi_i, xi'_i))
```

```text
Name      (D4) S and A are those for which the holder has loaded its key, and the description names the form
          (D5) n, m and K are 1 or more, n m and K lie below 2^16, n m K <= 2^16, and n, m and K lie within the caller's three bounds
 1  send the first 32 bytes of H(fresh; 64 fresh bytes)
Engines   (C2);   form pid;   run the engines in joint rounds until the last message is sent
Roots     the holder passes each engine of the form.   A helper sends nothing and waits for Toss.
 2  mask kappa;   (C3) it fits
 3  for each block, line 4 of the base, with the masks of its series;   build one tree for each series
Toss      signer: (C4);   put the own message at its place, and form dg.   Helper: dg is the request
 4  form lst;   send the point of tau
Echo      (C5);   form tr
 5  send the tag for each signer but itself.   Helper: send all deposits, and erase the pool
Ready     (D6) each tag is the tag of its sender for this signer, on the own pid and tr.   The pool is ready
Commit    lines 7 and 8 of the base
Reveal, on an approval: did, kid, S, A, party, context string and message
          (D7) the approval names the did at the head of the key's record, the kid, S, A and the party of this pool.  A failure here changes nothing.   (C6)
 6  line 9 of the base;   send sd
Score     (C7);   lines 11 and 12 of the base
Prove     (D8) on a block that is Scored, take the series: use up all its other blocks, whatever follows.   Then (C8)
 7  line 13 of the base with (C9) and (C10), under the masks of the series;   form chi
 8  send the salt, the path, the masked entries, chi, and Fold or the first part
Coin, or Open in the plain form:   put the own proof or first part at its place
          (C11), so the listed scores pass the window again, with chi below 2^13;   (C12);   (D9) for each signer the leaf on b and k and its path give, at the number of
          this leaf, the root of the series from Toss, and the rotation of Twist is not void
Coin
 9  form vw_1;   send L'_i z(i) plus pads over A
Second    (D10) z' lies below P
10  send the second part at z';   keep z'
Open      secret coin: put the own second part at its place;   (D11) each part has 11 values below P
11  form vw and the weights;   y = the sum over the signers p of weight_p Apply(p) on the own values, less L'_i a(i);
    secret coin: add gamma_0 L'_i (mu_1(i) - z' mu_0(i))
12  y' = the own values for lambda' Y_k and lambda' Y-circle, plus bits(all chi) times the own value for lambda' 1, plus L'_i a'(i)
13  send y and y', each plus pads over A
Answer    (D12) e lies below P;   form vw';   signer l reads xi_l and xi'_l
14  for each signer i:   part = e L'_l nu_i(l) + the own value for nu_i a + (xi_l if i = l) + pads over A;   the twin alike, on e'
15  z = y_1 + c share + Vec of the mask with each signer at a higher place - those at a lower place + lock;
    send the parts, their twins, then pack(23) of z mod q.   The block is used up.
```

A series is *spent* once one of its blocks has taken it. By (D8), no other block of a spent series has a state that a step takes. So within a series a signer proves, shows its part of the coin, opens and answers at most once. A signer may form its values for a series before the message, and this changes no byte.

**The coordinator** relays as Table 5 says. It adds the messages of each engine, takes the coefficients from the points of the first $`f + 1`$ places, and keeps the sum of the deposits at each place. It calls an attempt as in the base, and returns the sum of the parts of $`z`$ as $`z'`$.

After a call, the coordinator takes its next block from another series. This rule serves progress only. The crate's coordinator keeps no mark for a series and leaves the rule to its caller. Blocks that wait committed lie in series other than that of any block in use, so that a call drops no commitment.

```text
Sums:      e = the sum of the messages y + the sum over p of weight_p Apply(p) on its own values
           e' = the sum of the messages y' + its values for lambda' Y_k and lambda' Y-circle + bits(all chi) times its value for lambda' 1
Combine:   xi_i = the sum of the parts for i + its value for nu_i a, and xi'_i alike;   then Combine of the base, with these locks
```

On true messages, $`e = \lambda\Delta - a`$ and $`e' = \lambda'\Delta' + a'`$. Here $`\Delta`$ is the check value and $`\Delta' = Y_k + Y^\circ + \text{bits}(\chi)`$. The sums toward $`i`$ are then $`\xi_i + \nu_i\lambda\Delta`$ and $`\xi'_i + \nu'_i\lambda'\Delta'`$.

The sums toward $`i`$ are not the keys after any one of the following:

- a false score or a false $`\chi`$;
- a false $`z'`$, $`e`$ or $`e'`$;
- a false deposit at a place that $`e`$, $`e'`$ or these sums read.

In each case the lock of $`i`$ stays on and Combine gives nothing. A signature needs the approval of all honest signers of one pool, of whom there is at least one.<sup>[proof](../proofs/glaze-helpers-whole.md#4-the-theorems)</sup>

## 8. Tables of inputs

A party reads each input by [the rule on tables of inputs](definitions.md#descriptions-inputs-and-parameter-sets). For the description, key generation and the store, [Table 4 of the online file](glaze-helped.md#7-tables-of-inputs) holds, with (G0) as in section 3 and (D1) in place of (A1). Tables 6 and 7 follow [Tables B and C of the proof](../proofs/pingo-helpers-ahead.md#2-the-protocol). A refusal ends the pool or uses the block up, apart from (D7), a request of Name, a request for no block of a ready pool and a call for values ahead.

**Table 6.** The pool.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step | fresh bytes | trusted | the caller; 64 at Name, and at a signer 32 at Roots, Commit and Score |
| | the pool that a message is for | picked | one in memory; each Name starts a new one |
| Name | key, bounds on $`n`$, $`m`$ and $`K`$ | trusted | the caller; a store under version 5 that Load passed |
| | $`S`$, $`A`$ | formed | (D4): equal to those of the loaded key, which passed (D1) |
| | form | picked | (D4) |
| | $`n`$, $`m`$, $`K`$ | tested | (D5) |
| | places, role, lengths | formed | row, $`S`$, $`A`$, form and counts |
| Engines | list of $`T`$ strings | tested; free | (C2) at the own place; pid is formed |
| | round, and the part of each engine | formed | its own state; a joint reply has exactly both lengths |
| | replies for the coins | as the base | (N1) to (N3), with $`A`$ active in all blocks |
| | replies for the powers, rounds 1 to 31 | free | (D2); one reply for each round, in order |
| | digests, weights, masks, blinds, pads | formed | pid, the chain and section 5; the weights after the reply of round 30 |
| | reply to Verdict | tested | (D2), (D3); one reply only |
| Roots | the last joint reply | as the base; tested | it answers each Verdict of the last round, under (N1) and (N3) for the coins and (D2) and (D3) for the powers; the message is formed after a pass of each engine; (C3) at a signer |
| Toss, at a signer | masked $`\kappa`$, roots | as the base | (C4): one $`\kappa`$ and $`n`$ roots from each other signer, its own copy at its place; dg is formed |
| Toss, at a helper | dg | free | 64 bytes |
| Echo | coefficients | as the base | (C5) |
| | tags, deposits | formed | pid, tr and places; a helper then holds no pool |
| Ready | tags | tested | (D6): one from each of the $`2f`$ other holders |
| the coordinator | messages, deposits | free | it holds no secret, and keeps sums |

**Table 7.** Blocks, at a signer.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| Commit to Answer | $`b`$ | picked | a block of the ready pool, in the state that the step needs; so up to Prove its series is not spent; the series is formed |
| Reveal | approval, context, message | trusted; tested | its host; (D7), (C6); $`\mu`$ is formed |
| | all cm; padded sum | as the base; free | the own cm by (C6); the others are free |
| Score | all sd | as the base | (C7), with its own sd from the request |
| Prove | $`k`$, scores | as the base | (C8) to (C10), after (D8) |
| Coin, or Open in the plain form | $`k`$, $`\tilde{c}`$, own score | formed | (C12): those of its proof |
| | other scores | as the base | (C11): each below $`2^{13}`$, and the sum of all listed scores, its own among them, within the window on its own $`d`$ of the attempt $`(b, k)`$, which no other party tests on this list |
| | proofs or first parts | as the base | (C11): one for each other signer, at the length of the form, and its own copy with its own $`\chi`$ |
| | paths | tested | (D9); tree and number are formed from $`b`$ and $`k`$ |
| | $`\chi`$ | tested | below $`2^{13}`$; $`\Delta'`$ tests its value |
| Second | $`z'`$ | free | (D10) |
| Open, with the secret coin | second parts | free | (D11): one for each other signer, and its own copy; $`\mathsf{vw}_1`$, $`z'`$ and the first parts from its memory |
| Open | weights, values, pads | formed | the view, pid, the series and the helpers $`S \setminus A`$ |
| Answer | $`e`$, $`e'`$ | free | (D12), and 32 bytes; after its own Open, on its own vw |
| values ahead | $`s`$ | trusted | the caller; a series of the ready pool that is not spent and has no values yet; nothing is sent, and a refusal changes nothing |
| close | a pool or block | trusted | the caller, on public values; what closes is wiped |
| the coordinator | record, replies | free | it holds no secret; for progress it takes $`S`$, $`A`$, form, sizes, context and message from its caller and the record as Table 4 of the online file says; a false value ends a block, series or pool and identifies nobody |

## 9. What opens, and what the caller must ensure

[Section 10 of the base](pingo.md#10-what-opens-and-what-the-caller-must-ensure) holds for its plain form, and so do the sentence on stock pieces and the duties 1, 2, 8 and 9 of [section 8 of the online file](glaze-helped.md#8-what-opens-and-what-the-caller-must-ensure). Two more verdicts open, (D3) and (D6), and both compare with no early exit. In a joint round the part of one engine may show even if the other then refuses. The theorem holds with [all these values in view](../proofs/pingo-helpers-ahead-as-specified.md#1-the-specified-form).<sup>proof</sup> Blinds, screens, factors, series bits and their sums, $`z`$ before Coin, the powers, terms, values, hand pads and keys stay secret at each holder, though on a true run the sums of Open show the screens and those of Answer the keys, and all products in $`\mathbb{L}`$ and modulo $`P`$ take fixed steps. The weights of a view, $`\chi`$ and $`z'`$ are public. The following duties are new or read differently.

1. *Sets and forms.* The caller picks $`S`$ and $`A`$ and loads the key for them. The bound $`f`$ counts all $`N`$ holders in all roles, and a host that runs $`k`$ parties counts $`k`$ times. A description that names both forms lets the coordinator pick one for each pool.
2. *Approvals* come from the application, with did (that of the description for whose parties it approves), kid, $`S`$, $`A`$ and party from its own record, never from the pool, the store, the link or a request. The application never reads did from the record of kid. With such a did (D7) compares nothing. If the caller also takes kid from a group alone, the group of another description can name this kid, and one approval for that group signs under this key beside $`f`$ corrupt signers.<sup>[proof](../proofs/pingo-helpers-ahead-as-specified.md#2-other-descriptions-and-adaptive-corruption)</sup> The host enters a description for one group only, for life, as in duty 5 of the online file. One approval serves any number of blocks for its $`S`$ and $`A`$, and the coordinator picks among their signatures, so the bytes of a signature serve as no seed and no identifier. A host keeps none over a restart.
3. *One process for a pool.* All steps on a pool take turns in one process, so that (D8) is one act. Two calls that race give two proofs and two Opens under one screen, and so the blind.
4. *No copy, at any time.* The masks of a series do not read the message, so a copy of a signer's pool does harm from Name on, and no co-signer stops it. A pool is never stored, copied or resumed, and a restart drops it.
5. *Helping needs no approval,* and a helper learns nothing of the message. It bounds the pools that it serves, since a pool costs it megabytes, and it erases the pool in the act that sends its deposits. A host that sends them again repeats the bytes that it sent, and keeps them no longer than the transport needs.
6. *Closing.* The caller closes each block that does not reach the end of Answer, which wipes its secrets, and with the last block of a series those of the series, but for its points of the powers, which go with the pool. To close a block that has taken its series does not free the series.
7. *Memory.* From Roots on a signer keeps $`4{,}096(f + 1)`$ bytes for the pool, 65 for each set seed and 40 kB more with the secret coin, and for each series about 13 kB, 1 kB more with the secret coin, 128 bytes for each leaf of its tree, rounded up to a power of two, 56 bytes for each block, 2 for each attempt, and a root of each signer. It adds for a series whose values it forms ahead as many bytes as a helper deposits for it.<sup>computed from [the source](../code/glaze/helped/src/ahead/pool.rs)</sup> From Prove to Open a block keeps what it keeps in the base, and with the secret coin about 35 kB and 7 kB for each signer more.<sup>computed from [the source](../code/glaze/helped/src/ahead/blocks.rs)</sup> While it runs, a call of Open also holds the matrix of each signer's twist, $`257^2`$ entries of 4 bytes (0.26 MB), beside the work space that forms one. A helper keeps at most what a signer keeps for the pool and for the powers, with the 2 bytes for each attempt, from Roots to Echo, and its call of Echo holds all its deposits at once, which can pass the peak of the engines in a pool of small series. The coordinator keeps as many bytes as one helper deposits, with the roots and 40 kB more under the secret coin, and a pool is lost with them.

**Limits.** These add to the limits of [the proof of the steps](../proofs/pingo-helpers-ahead.md#7-rules-and-attacks), to those of [the proof on keys](../proofs/glaze-helpers-whole.md#6-what-dropped-rules-give-away-and-limits) and to limits 2 to 4 of the base, and are listed with the most severe first.

1. *Any $`f + 1`$ stores give the key,* whenever they leak, also on a triangle for sets that cannot sign. One honest approval signs. Nothing repairs or moves a store, so at $`N = T`$ one lost store ends all new pools.
2. *Copies and repeated bytes* lie outside the model. Two responses on one nonce reveal a share, two proofs in one series reveal differences of entries, two Opens or Answers reveal the blind or the screen, and two runs of Coin reveal $`z`$ ahead of a first part, after which a false score passes. No gate stands in this form, so the base's figure of $`2^{28}`$ signatures for a repeat at Name does not apply. If the bytes of Name and of Roots repeat at any signer, recorded replies and tags make it ready again with no other holder alive, so it is a copy, and if it is the one honest signer and those of Commit repeat too, two signatures give the sum of the shares. On fresh bytes at Roots the echo stops this replay.<sup>[measured](../code/experiments/attacks-pingo/tests/helped_ahead.rs)</sup> The number in the bytes of Name (duty 8 of the online file) stops both cases. A repeat or a copy at one helper gives points of the toss on many digests of one pid. All honest holders still test one true toss, so it gains a choice among tosses, as dropped pools do,<sup>sketch</sup> and the number stops the repeat. If the bytes of Name repeat at all honest holders, which this number also stops, the pool is a copy in both forms, also on fresh bytes at Roots, and two runs of the engine for the powers reveal $`\lambda`$ and each $`z`$ with no message, as they do in 2 of 2 [runs on a small case with six powers](../code/calc/variants/ahead_powers_toy.py).
3. *A false deposit* spoils its series or the pool, looks like any other failure and identifies nobody.
4. *A pool serves one set of signers,* needs $`2f + 1`$ holders for 37 or 38 rounds at 1,000 attempts, and is lost with any signer or the coordinator. On a triangle only $`3 \cdot 2^{f-1}`$ sets can sign.
5. *Masked sums are not tested,* so one corrupt holder can spoil a key at its birth, or keep a veto that test signatures do not show.
6. *Adaptive corruption* costs a guess of the corrupt set: 3.3 to 14.6 bits against a signature with too few approvals (4.0 to 16.0 for the win on contents). For forgery several descriptions may share a long-term seed, under the rules in duty 2 of the online file and at the counts in its limit 6.<sup>[proof](../proofs/pingo-helpers-ahead-as-specified.md#2-other-descriptions-and-adaptive-corruption), for classical queries</sup> *Not covered:* quantum queries and strong unforgeability. Lean covers [a refinement proof](../lean/ties/Refine/PingoHelped/Ahead.lean "Refine.PingoHelped.Ahead.session") from the code to a model of sections 4 to 7, on the twelve rows that also serve helpers online, under premises that it does not prove and with no game. One of these premises is that each queue of the rounding ends within $`2^{56}`$ turns, on all seeds and centres ([bound](../lean/BOUNDS.md#s38)). Model and code both draw a challenge from [256 bytes](../lean/BOUNDS.md#s3) of its stream. Under the same premises, over each sequence of calls on one pool, the code replies at most once to each step of a block and to Prove in a series, and from Score on only after Reveal has replied on the block.<sup>[Lean](../lean/ties/Refine/PingoHelped/AheadTraces.lean "Refine.PingoHelped.Ahead.traces")</sup>

## 10. Where this form departs from the proof

[Table 10 of the base](pingo.md#11-where-this-form-departs-from-the-proof) holds, but for its rows on the kinds of key and on the bound form. For its row on the did, [a theorem for this form](../proofs/pingo-helpers-ahead-as-specified.md#2-other-descriptions-and-adaptive-corruption) bounds forgery beside several descriptions. On the rows of section 2, [section 3 of the proof](../proofs/glaze-helpers-whole.md#3-the-rows) stands for the paragraph on narrower words. Theorem 3 of that proof is for the printed programs and an adversary that sees replies only. [Theorem 1 for the specified form](../proofs/pingo-helpers-ahead-as-specified.md#1-the-specified-form) gives its bound for the steps of this file, with the values that section 9 opens in view and fixed time as a premise for all else.<sup>proof</sup> Its corollary carries the bound to the code under named premises, on the twelve rows that also serve helpers online, and rests on [Theorem 5](../proofs/pingo-code-forms.md#5-twist-and-matrix-in-doubles) for the doubles and on a refinement proof ([Streams](../lean/ties/Refine/Pingo/Statement/Seeds.lean)) for the second Keccak.

**Table 8.** Further departures, and what covers each.

| In the proof | Here | What covers it |
|-|-|-|
| all rows with the form a | no ramp for 9 of 17, so no key has a centre | fewer rows |
| a party forms no root for a set above the level | one test, at the start of a run and at Load, as in [Table 6 of the online file](glaze-helped.md#9-where-this-form-departs-from-the-proof) | each set that a step names has 1 to $`g`$ members, by the row; with no test, a level that is formed too low makes the key public on a ramp, and on a triangle the set seeds, so the coins, masks and blinds of all pools, while honest runs still sign ([played](../code/experiments/attacks-pingo/tests/helped_level.rs) among five holders) |
| the version fixes the places | $`A`$ comes first | [section 4](../proofs/glaze-helpers-whole.md#4-the-theorems) allows it |
| the request picks kid, $`S`$ and $`A`$ | the caller loads a key for them, and (D4) compares | a narrower choice |
| blocks of any sizes | one size $`K`$ | fewer layouts |
| a label names the owner of a series bit or a factor, the place of a hand pad, the target $`v`$ of a blind in Verdict or the target $`i`$ of a pad in Answer | one stream for a series, a block, a pool, $`g_{31}`$ or vw′, with a fixed position for each | all values of a stream have one group, so (P3) of [the base](../proofs/pingo.md#5-lemmas) makes them independent; for the blinds also the sentence under Table 1 of [the engine's file](../proofs/pingo-coin.md#2-bits-on-points) |
| a message names its engine | both parts travel in one message, at lengths that the state fixes | round and engine are formed, and no copy of them travels |
| a MAC names its stage | the label helped-echo serves this stage only | one label for each use |
| a mark for each series, beside the drop of its other blocks | the text needs no mark (the code keeps one) | no state is left that a step takes |
| the view fixes weights $`\mathbf{w}`$ | Apply evaluates the form and lists no weights | the same function |
| only deposits, Coin and Open read $`\lambda`$, $`z`$ or the powers | a holder takes its points of $`\lambda`$ and $`\lambda'`$ at Roots, a signer its values for 1 and each $`\kappa`$ at Echo and those of a series ahead | functions of values that it holds, formed after both passes, with no message |
| 64 uniform bytes at Name | the host writes a known number over 16 of them (duty 8 of the online file) | a call under fresh then tests one run of each store, which adds $`NQ_h2^{-384}`$ to $`\varepsilon_{\rm run}`$, inside its $`Q_h2^{-254.9}`$ |

## 11. Test vectors

[ahead.txt](../code/glaze/helped/vectors/ahead.txt) pins four whole runs, both forms on a ramp among five holders and on a stock triangle among seven, which [tests/forms/ahead_vectors.rs](../code/glaze/helped/tests/forms/ahead_vectors.rs) replays. Each has a generated key, a pool on the engines and a signature, with kid, pid, lst, tr and digests of all messages. These runs also fix the order in which the code reads its private draws.

[ahead-steps.txt](../code/glaze/helped/vectors/ahead-steps.txt) lists single messages of both forms on given seeds. [A program](reference/glaze_helped_ahead.py) forms them again from this text: pid, lst, the views, tags, the engine for the powers, deposits, Coin, Open and the parts of Answer. Its inputs are kid, the list of Engines, the messages of Roots, tr, ct, the call and the proofs or their two parts.

[far.txt](../code/glaze/helped/vectors/far.txt) pins whole runs of both forms on the ramp among five holders, on a key from a dealer, that sign on blocks and series past 255 and call an attempt past 255. No run on a triangle does. No attempt in these runs has a void rotation. In far.txt a series of these forms has one block, but for one run of the plain form on a series of 270 blocks.

[A further program](../code/glaze/helped/reference), written from the three files on helpers and those on which they build, replays ahead.txt, ahead-steps.txt and far.txt whole from the seeds of the tests, with the code's order of private draws.
