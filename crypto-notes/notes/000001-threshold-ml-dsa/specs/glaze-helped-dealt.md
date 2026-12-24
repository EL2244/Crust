# Dealt Pingo: specification

This file is the specification of the dealt form of Pingo, meant for helpers and larger groups. A key has 25 holders, all of whom take part. Any $`T_0 \ge 13`$ of them approve, at most twelve are corrupt, and the signature passes an unmodified ML-DSA-65 verifier. The masks of each prover are dealt by that prover, on keys belonging to small groups. Random sums let the prover show that its values are short, and twin bits bind the coins to the proofs. [The page](../ideas/test-hidden/pingo-wider-check.md#dealt-masks) explains the idea. The steps and lemmas are in [one proof](../proofs/pingo-wider-check.md#3-the-dealt-check); [a second](../proofs/glaze-helpers-whole.md#4-the-theorems) has the key, the parameter sets and the theorem, and [a third](../proofs/pingo-dealt-as-specified.md) has the step to this form. The module dealt of [code/glaze/helped](../code/glaze/helped/src/dealt/README.md) implements this form. The key and the roles build on [the form on seeds](glaze-helped.md) of the same design, and an attempt builds on the plain form of [Pingo](pingo.md) (hereafter the base). Anything taken over unchanged from them is named by section.

By the *host* of a party, this file means the machine or program, with its store and all processes on that store, that runs it.

## 1. Overview

The $`T = N = 2f + 1`$ holders all sign, each holding one piece of the key, and they are all active in each block. The name *keepers* goes to the first $`f + 1`$ holders. All $`T`$ holders build a *pool* of blocks of $`K`$ attempts before any message arrives. The message arrives in a request, which names a set $`V`$ of $`T_0`$ *approvers*; the remaining holders are *helpers*. All requests and replies are unsigned and pass through an untrusted coordinator.

| Phase | Rounds | What happens |
|-|-|-|
| Name | 1 | a hash of fresh bytes, and the list of these hashes names the pool |
| Coins | 28 and one for each level of the check: 35 at 1,000 attempts | the engine deals bits and makes one masked coin for each attempt |
| Roots, Toss | 2 | roots of blocks, masked $`\kappa`$ and twins; opened bytes fix rotations, shifts and parities |
| Link | 1, then a delivery | each signer proves its twins and the length of $`\kappa`$; no check value is opened |
| Commit, for each block | 1 | padded cells of the images of the nonces |
| Reveal, Score | 1 each | the block is bound to message and approvers; masked scores |
| Prove | 1 | the leaf opens, with the listing of the masks, the later entries, the sums and the folding |
| Answer | 1 | parts of two keys for each keeper, and the masked responses |

A block in which no attempt passes ends after Score. The request of Roots is the last reply of the engine.

## 2. Conventions

[Section 2 of the base](pingo.md#2-conventions) holds for integers, numbers, H, Stream, pack and Draw. SampleInBall reads at most 256 bytes. If they run out, $`c`$ has fewer than 49 terms, Steer does not count them, and the steps go on with no abort. Going on is safe, since each $`\tilde{c}`$ that anyone tries reaches this cut with chance under $`2^{-425}`$.<sup>[computed](../code/calc/all-live/constants.py)</sup> A party's *place* is its number $`j`$, counted from 0, and its point is $`j + 1`$ in both fields below. Labels that begin with dealt are new. Tests keep the names they have in the base and in the form on seeds; the new tests are (T1), (M1) to (M9) and (D1) to (D8). The file on helpers ahead gives these last names to other tests, and the form bytes 1 and 2 to other forms, under its own version.

**Fields.** $`p = 2^{80} - 93`$ and $`\mathbb{K} = \mathbb{F}_p[X]/(X^3 - 3)`$. A residue travels as 10 bytes, and a value of $`p`$ or more is malformed. An element of $`\mathbb{K}`$ is three residues, lowest first. $`\mathbb{B} = \mathrm{GF}(2)[y]/(y^5 + y^2 + 1)`$, where a number below 32 is the element with its bits, and $`\mathbb{L} = \mathbb{B}[Z]/(Z^{51} + Z^6 + Z^3 + Z + 1)`$. An element of $`\mathbb{L}`$ travels as 32 bytes: bit $`51c + z`$ is the coefficient of $`y^cZ^z`$, and the last bit is zero; a value whose last bit is set is malformed. A stream gives a residue as its next 10-byte word that lies below $`p`$, an element of $`\mathbb{K}`$ as three such residues, and an element of $`\mathbb{L}`$ as 32 bytes with the last bit cleared. $`L_j`$ is the weight of the point $`j + 1`$ of place $`j`$ among all $`T`$ points in interpolation at 0, in the field of the value. Tr is the trace from $`\mathbb{B}`$ to $`\mathrm{GF}(2)`$, and $`\theta_0, \dots, \theta_4`$ = 23, 25, 9, 22, 11 is the dual basis, so that $`\mathrm{Tr}(\theta_cx)`$ is bit $`c`$ of $`x`$.

## 3. Parameters

**Table 1.** The rows, from [Table 3 of the proof](../proofs/glaze-helpers-whole.md#3-the-rows), with $`T = N = T' = 25`$, $`f = 12`$ and $`n_E = 15`$, and numbers derived from them. A piece has the variances 4,181,399 and 175,486 in squared steps of $`2^{-10}`$.

| Bits $`\mathsf{c}`$ of a cell | dev1 | dev2 | $`B`$ | $`\Lambda`$ | Bt | $`v_0`$ | $`v_1`$ | far | half | $`\Theta`$ | $`V_2`$ |
|-|-|-|-|-|-|-|-|-|-|-|-|
| 10 | 115,000 | 22,250 | 0.0463 | 2.22 | 280,166 | 820 | 3,036 | 5,888 | 13,283,006 | 47,014,839 | 14,210,094 |
| 11 | 120,000 | 21,250 | 0.0430 | 2.06 | 260,197 | 761 | 2,977 | 5,888 | 11,456,978 | 46,066,040 | 16,664,398 |

Bt, $`v_0`$, $`v_1`$, far, $`V_1`$, the window and the ends $`H_l`$ of the shells are those of [section 3 of the base](pingo.md#3-parameters). Further:

```text
half = round(Bt^2 delta / 16)        Theta = floor(2^25 (1 + 0.0232 Bt / 2^14 + 1.2 10^-5 / delta))
V2   = dev2^2 // T' - ceil(4^(23 - c) / 12)        width of a cell = (q - 1) / 2^c
```

Beside its row of Table 1, a key fixes $`T_0`$, with $`13 \le T_0 \le 25`$, and the number $`a`$ of receivers on a key, with $`1 \le a \le 6`$. A pool has 1 to $`2^{16}`$ attempts, in $`n_b`$ blocks of $`K`$, with $`n_b`$ and $`K`$ each below $`2^{16}`$. Attempt $`k`$ of block $`b`$ has the *number* $`k' = bK + k`$, and $`m = 13n_b`$ counts the twins of blocks.

## 4. The key

The key and its generation are those of [section 4 of the form on seeds](glaze-helped.md#4-the-key), on a ramp with $`T' = N`$: each party holds and carries one Gaussian piece, which is both its share and its rest, with $`L = 1`$ and $`D = 2^{10}`$. Four things change.
- In the description the form is 2, the two fields after $`T_0`$ hold $`a`$ and $`\mathsf{c}`$, kind and pieces are 0, and there are no estimates and no lists. Before the level is formed, (G0) (a) asks for one row of Table 1 and for $`1 \le a \le 6`$.
- The level is $`g = a + 1`$. A party keeps $`\binom{24}{a}`$ seeds, which is 10,626 at $`a = 4`$.
- Shape, its key check and the sampler of nonces read $`V_2`$ of Table 1.
- From its store a party derives $`\sigma_G`$ for each group $`G`$ of 1 to $`a + 1`$ parties to which it belongs; the first part of its piece modulo $`q`$, with $`D^{-1}`$ read modulo $`q`$; its scaled rest; and the Shape of this rest. It refuses if the draw or the key check fails. The pair key $`k_{ij}`$ is the seed of $`\lbrace i, j\rbrace`$, and the own seed is that of $`\lbrace i\rbrace`$.

No step of the form on seeds runs on such a key, and no step of this file runs on another key. Approve from outside is refused, since $`N = T`$.

## 5. Deals

**A run** is [the wedge dealing](../proofs/wedge-dealing.md#1-the-dealing) of a dealer to the $`T - 1`$ other places, at degree $`f`$. Put $`s = T - f - 2`$. A list $`U`$ holds $`s`$ receivers, and its member number $`i`$, counted from 0, has the column $`\mathbf{e}_i`$. Each other receiver $`r`$ has the column $`\mathbf{h}_r`$ with the entries $`-\ell_r(u_i)`$, for the Lagrange weights $`\ell_r`$ over these $`f + 1`$ receivers. A run has a size $`a' \le a`$, and one value $`w_B`$ for each set $`B`$ of $`a'`$ receivers. $`\mathbf{h}_B`$ is the wedge of the columns of $`B`$, taken by rising places. Coordinates are sets $`J`$ of indices below $`s`$, ordered as the numbers that have the bits of $`J`$. Those of size $`a' - 1`$ number the sharings, and those of size $`a'`$ the listed values. pos(r, B) counts the members of B that are smaller than r.

```text
listed  D   = the sum over all B of w_B h_B
draft of r  = the sum over the B that hold r of (-1)^pos(r, B) w_B h_(B without r)
point r(j)  = the draft of j, and for member number i of U at each J without i less (-1)^pos(i, J with i) D_(J with i)
the dealer takes r(0) and its own point from the polynomial through the points of the receivers outside U
```

**A deal** has a dealer, a count of sharings in $`\mathbb{F}_p`$, a count in $`\mathbb{B}`$, and the *label* pid ‖ dealer ‖ a byte for the use ‖ block (2 bytes, zero for the uses 0 and 1). In both fields $`U`$ lists the $`s`$ places that follow the dealer in cyclic order. Runs(count, $`a`$) gives the runs of a field. At $`a = 1`$ it has one run for each sharing. Otherwise it has $`n`$ runs of size $`a`$, then Runs of the rest at $`a - 1`$, where $`n`$ is the count divided by $`\binom{s}{a-1}`$, rounded down or up, whichever lists fewer values in all, and up at a tie. Sharings are numbered run by run and then by coordinate, and those numbered from the count on serve nothing.

| Use | Deal | Sharings in $`\mathbb{F}_p`$; in $`\mathbb{B}`$ | What they mask |
|-|-|-|-|
| 0 | pool | $`128 + m + 160`$; none | $`\kappa`$, the twins $`b`$ by block, the twins $`\nu`$ |
| 1 | link | $`160n_h + 96 + 3(2n_{\rm L} + 1)`$; none | bits $`h`$, row masks and folding of section 8 |
| 2 | block | 462, and 3 more at a keeper; 51 at a keeper | 405 entries and 19 values of the folding; the blind $`\lambda_i`$ in $`\mathbb{K}`$; the blind $`\lambda'_i`$ in $`\mathbb{L}`$, by its coefficients of $`Z^0, \dots, Z^{50}`$ |

For each field, the group $`G`$ of the dealer and a set $`B`$ has one stream, Stream(dealt-mask; $`\sigma_G`$, $`G`$, label ‖ a byte for the field ‖ $`f`$ in one byte), with the byte 0 for $`\mathbb{F}_p`$ and 1 for $`\mathbb{B}`$. In $`\mathbb{F}_p`$ its $`n`$-th residue is $`w_B`$ for the $`n`$-th run of this size. In $`\mathbb{B}`$, for $`c \lt 5`$, bit $`n`$ of its $`c`$-th word of 8 bytes is bit $`c`$ of $`w_B`$ for the $`n`$-th run of this size.

The *listing* holds the listed values of all runs in order, those in $`\mathbb{F}_p`$ first, then those in $`\mathbb{B}`$ by pack(5). The *part* of a member of $`U`$ holds, in the same encoding, the listed values that its points read, for the sharings below the count. It travels with its path of $`\lceil\log_2 s\rceil`$ digests, and the other places get nothing.

```text
leaf of member i = H(dealt-part; label, its place, its part)      node = H(dealt-node; label, its position in 4 bytes, left, right)
root of the deal = H(dealt-root; label, the node at position 1), for a tree of the base's shape, with leaf i at position 2^depth + i
(T1)  a part comes exactly for the members of U, has its length and encoding, and with its path gives the root
```

The owner of a value $`x`$ with the mask $`r`$ sends $`v = x - r(0)`$ modulo $`p`$, and signer $`j`$ takes $`x(j) = v + r(j)`$. At $`a`$ = 1, 2, 4 and 6 a block's deal lists 5,082, 2,310, 990 and 462 residues; at a keeper it lists 5,115, 2,343, 990 and 495 residues, with 561, 275, 165 and 165 elements of $`\mathbb{B}`$.<sup>[computed](../code/calc/variants/dealt_as_specified.py)</sup> These are deals of the proof, and its Lemma W3 holds for them.<sup>[proof](../proofs/pingo-dealt-as-specified.md#2-deals)</sup>

## 6. The coins

The engine is that of [section 3.2 of the proof](../proofs/pingo-wider-check.md#32-the-coin-on-dealt-bits), and its theorem holds for the form below.<sup>[proof](../proofs/pingo-dealt-as-specified.md#3-the-engine)</sup> For each of the $`n`$ attempts it gives $`d = (E + \sum_i\rho_i) \bmod 2^{13}`$, for the coin $`E`$ of [section 6 of the base](pingo.md#6-the-coins), and it gives each signer its own bits and its points in $`\mathbb{B}`$ of the bits of all owners. It reads the keys of pairs and of groups of $`a + 1`$ only, and the bytes behind its note are a draw on the own seed. Its state lives in memory, each step uses it up, and a failed test ends the pool. Strings of bits are packed low bit first, *plane* $`c`$ of a list in $`\mathbb{B}`$ holds bit $`c`$ of each element, and unused bits are zero. Within a stream, a dealing, a slice or a list of terms, planes and calls follow each other with no gap, and zeros fill the last byte only.

**Values.** Each signer *owns* $`13n + m + 160`$ bits: $`\beta'_{k',l}`$ at $`13k' + l`$, then the twins $`b'`$ by block, then the twins $`\nu'`$. There are $`P = 511n`$ *drawn* bits: 109 wires of fair bits, in the order of the base's stream coin-draw, and then one mask of $`n`$ bits for each of the 402 kept outputs, in the order of sending. The $`E'`$ drawn elements of $`\mathbb{L}`$ are the masks of the levels in order, five for $`x_0`$, five for $`y_0`$ and a blind. Each takes 51 *whole* values in $`\mathbb{B}`$, its coefficients of $`Z^0, \dots, Z^{50}`$.

**Dealing.** All runs are those of section 5 over $`\mathbb{B}`$, of size $`a`$, with $`w = \binom{s}{a-1}`$ sharings. A dealer deals three parts: its owned bits, $`n_G = \lceil P/(5(T - f))\rceil`$ groups of five plain sharings, and $`W = \lceil 51E'/(T - f)\rceil`$ whole sharings. A *unit* is one run, or five runs in the plain part, and a part has as many units as its count divided by $`w`$, rounded up. Units go to *calls*, and the units of a call share $`U`$.
- Owned units fill calls of up to 64, and $`U`$ lists the $`s`$ places after the dealer in cyclic order.
- A drawn part with $`Q`$ units has $`T`$ turns. Turn $`r`$ takes $`\lfloor Q/T\rfloor`$ units, and one more if $`r \lt Q \bmod T`$, in calls of 12 plain or 64 whole units, of which only the last may hold fewer. Its $`U`$ lists $`s`$ places in cyclic order from the place $`r`$, or, in the whole part, from $`r + (Q \bmod T)`$, for the $`Q`$ of the plain part. The *next* place, which follows these $`s`$, takes the index of a dealer that stands among them.
- Calls follow parts, then turns. In a call of $`n'`$ units after $`n''`$ units of its part, coordinate number $`J`$ of unit $`l`$ has the number $`n''w + Jn' + l`$, and numbers from the count on serve nothing. Run $`e`$ of unit $`l`$ lies in lane $`en' + l`$.

For the group $`G`$ of the dealer and a set $`B`$, Stream(dealt-deal; $`\sigma_G`$, $`G`$, pid ‖ dealer) holds the values $`w_B`$, call by call, as five planes of one bit for each lane. The *dealing* that a signer sends holds, call by call and listed value by listed value, five planes of one bit for each lane. Then follow planes 1 to 4 of the values at 0, for the owned bits and then for each member $`e`$ of the groups, each plane as long as the count of its part. All signers take these four planes off their points, so that an honest value is plane 0, a bit. Take $`o \lt T - f`$ and the dealers at their points $`x`$. Whole value $`oW + z`$ is the sum of $`x^o`$ times sharing $`z`$. Drawn bit $`(5o + c)n_G + z`$ is the sum of member $`e`$ of group $`z`$ over the dealers and the $`e`$ for which $`x^oy^e`$ has bit $`c`$. Drawn bits from $`P`$ on and whole values from $`51E'`$ on serve nothing.

What $`j`$ reads of a dealer is its part of the listed values, plus the four planes. A number is *open* to $`j`$ if $`j`$ stands in the $`U`$ of its call at an index outside its coordinate. In a drawn call, $`U`$ here means the $`s`$ places of the turn; all numbers are open to the next place if $`a \le s`$; and a drawn value is open if its $`z`$ is. The *slices* for $`j`$ follow the other owners by place, then the drawn bits, then the whole values, and each slice fills whole bytes. For drawn values the coordinator forms the sums above on what $`j`$ reads of all other dealers. A slice of owned or drawn bits holds plane 0 at its open numbers, rising, and then each of planes 1 to 4 at all numbers below the count. The slice of whole values holds planes 0 to 4 in turn, each at its open numbers, rising. A point is the same sum on drafts and own points, plus the slice.

**Chain, MACs and pads.** $`g_0`$ = pid, and H(dealt-chain; $`r`$, $`g_{r-1}`$, the sums of round $`r`$, the list of round $`r`$) gives $`g_r`$ in 64 bytes and then the coins of round $`r`$. A list holds the entries of all places and is empty outside rounds 2 and 4, and the sums are empty in round 1. Empty words, sums and lists still count as parts. The MAC from $`j`$ for $`v`$ is 32 bytes of H(label; $`k_{jv}`$, a byte, a name, $`j`$, $`v`$, words). A signer sends one for each other place, in order, and the reply to $`v`$ ends in their exclusive or. Terms are taken in exclusive or with the first bytes of Stream(dealt-pad; $`k_{jl}`$, $`\lbrace j, l\rbrace`$, $`r`$ ‖ $`g_{r-1}`$) for each other $`l`$, and bits that hold no value are cleared. A reply lists the entries of the other places, and the signer puts its own in.

**Table 2.** The rounds. The circuit is that of the base's Table 7 and the paragraph under it, with factors in the order written, on points in $`\mathbb{B}`$, with the owned bits as masks of scores and round $`r`$ of the circuit in round $`r + 1`$. The term of an output and attempt is bit 0 of $`L_j(\text{form} + \text{mask})`$, with the mask 0 at an open output. Terms follow output by output and then attempt by attempt, and a kept output takes the reply plus the mask as its wire.

| Round | Message | Reply | Test |
|-|-|-|-|
| 1 | dealing; MACs (dealt-join, 0, pid, no words) | slices; MAC | (M1) the MAC |
| 2 | terms; note, 32 bytes of H(dealt-note; the first 32 bytes of Draw′(11, 32 fresh bytes) of section 9) | sums; notes | |
| 3 | terms; MACs (dealt-echo, 1, $`g_2`$, the slice of the sender's bits for the receiver) | sums; MAC | (M2) the MAC, on the slices as taken |
| 4 | terms; point of form (32); MACs (dealt-list, 1, $`g_3`$, this point) | sums; points; MAC | (M3) the MAC, on the points shown; (M4) they fit degree $`f`$ |
| 5 to 26 | terms | sums | |
| $`26 + i`$, for level $`i`$ | $`2\mathsf{b}_i - 2`$ elements of $`\mathbb{L}`$, under pads | sums | (M5) the coin is none of 0 to 14 |
| next | MACs (dealt-echo, 2, dig, no words) | MAC | (M6) the MAC |
| last | eleven elements of $`\mathbb{L}`$; MACs (dealt-list, 2, dig, these) | lists; MAC | (M7) the MAC; (M8) degree $`f`$; (M9) the trace |

Each message and reply has its length and encoding, and a signer sends a round only after the tests on the reply before it have passed.

**Weights.** A stream of coins gives 1,024 elements $`\alpha'_b`$ of $`\mathbb{L}`$, and then elements $`\alpha_a`$ in turn. A list of values is cut into chunks of 1,024; each chunk takes the next $`\alpha_a`$, and its value number $`b`$ has the weight $`\alpha_a\alpha'_b`$. The coins of round 2 weigh the bits of each owner, the drawn bits and all whole values but the last 51, as lists in this order, and the point of form is this sum plus the blind.

**The check.** An element of $`\mathbb{L} \otimes \mathbb{B}`$ is five elements $`u_t`$ of $`\mathbb{L}`$, for $`\sum_tu_t \otimes y^t`$, and T takes the trace on $`\mathbb{B}`$. Flip swaps word $`c`$ of $`u_t`$ with word $`t`$ of $`u_c`$, where word $`c`$ holds the coefficients of $`y^c`$. Points act on the right factor, and nodes and coins on the left. The node $`m`$ is the element $`m`$ of $`\mathbb{B}`$ inside $`\mathbb{L}`$, and on an element of $`\mathbb{L}`$ a weight $`L_j`$ acts as such an element too. Inside T it acts on the right factor.

```text
Batch, on the coins of round 26:  a weight w for each output in the order of sending, as a list over the attempts;  then for the bits of
   each owner and for the drawn bits, where each chunk takes four alpha_a, for the rows Tr(theta_c x) = 0 with c = 1 .. 4
   X lists w (x) theta_0 x and Y lists 1 (x) y, output by output, product by product and attempt by attempt (498 products an attempt);
   then (the sum of w (x) theta_0 (linear part + mask) and of w (x) theta_c x, 1), (x_0, 0), (0, y_0)
   x_0 and y_0 are Flip of their five drawn elements;   Z = the sum of w e over the replies e
Levels, for n' = 498 n + 3:  the least count n_C with 8^(n_C) >= n';  b_1 = ceil(n' / 8^(n_C - 1)), and the other b_i are 8;
   zeros fill up to b_1 8^(n_C - 1) positions, and at level i a block has 8^(n_C - i) positions in a row
   X and Y split into b blocks, at the nodes 0 .. b - 1;   for m = 1 .. 2b - 2 send T(L_j <X(m), Y(m)>) + L_j mu_m
   keep G(m) = reply + mu_m, and G(0) = Z + G(1) + ... + G(b - 1);   the coin s is the first element of the round's coins
   X = X(s);   Y = Y(s);   Z = G(s), on the nodes 0 .. 2b - 2
Last list:  Flip(X), Flip(Y), Z;   dig = the digest of the last level
   (M9) for the values v_0 .. v_10 of the lists at 0,  T(Flip(v_0 .. v_4) Flip(v_5 .. v_9)) = v_10
```

A signer that passes keeps each $`d`$, whose bit $`l`$ is the open output of round $`14 + l`$, with dig, its bits and its points of all owned bits, and drops the rest.

## 7. An attempt, its relation and its folding

Fix, Twist, Matrix, Latent, Nonce, Score and Steer are those of [section 7 of the base](pingo.md#7-an-attempt-at-one-signer), with the cells of the row: line 5 of Nonce divides by the width of a cell, and Steer starts from this width times the opened sum, plus $`T`$ half widths. Here Steer may take or refuse a challenge that SampleInBall leaves short, which [the term for bounded samplers](../proofs/pingo-code-forms.md#1-layouts) covers. The base's rules for other programs hold, and they allow no other program for Rows, where each turn of the outer loop draws all 96 row masks anew. Shell $`l`$ has the limits $`(M_{1,l}, M_{2,l}) = (2^{17}p_l, 2^{17})`$ for $`l \le 12`$, then $`(2, 2^{16})`$, $`(2, 2^{10})`$ and $`(2, 2)`$. These lines change.

```text
Fix, line 4:      a_t and u as in the base, where u serves nothing;   then u_1 = bits(17);   u_2 = bits(17)
Twist, line 2:    sigma_1, sigma_2 = the low 17 bits of the first word and of the second
Matrix:           Ot[i][j] = (col_j[i] + 2^17) >> 18
Latent, line 1:   r_t = (u_t + sigma_t) mod 2^17;   l = the count of l' in 1 .. 15 with r_1 < M_(1,l') and r_2 < M_(2,l')
```

**Table 3.** The 405 entries of a proof in their order. The first 259 lie in the *leaf*. The rows read the first 291, each less its centre.

| Index | Entry | Centre |
|-|-|-|
| 0 to 256; 257, 258 | direction $`\mathbf{a}`$; limbs $`u_1, u_2`$ | 0; $`2^{16}`$ |
| 259; 260 | radius $`\tilde\varrho`$; pad $`\tilde\varsigma`$ | $`2^{16}`$; 0 |
| 261; 262; 263 | parts $`\psi`$; $`\psi_1`$; $`\psi_2`$ of the product | 0; $`2^{16}`$; $`2^{18}`$ |
| 264 to 290 | three roots for each of (R1), (R3) at $`t = 1`$ and 2, (R4), (R5), (R6), the range in (R7), (R8), (R9) | 0 |
| 291, 292; 293 to 307; 308 | wraps $`w_1, w_2`$; shell bits $`e_1, \dots, e_{15}`$; carry $`w'`$ | |
| 309 to 404 | row masks $`y_0, \dots, y_{95}`$ | |

A proof by $`i`$ on the attempt $`(b, k)`$ reads $`\kappa`$ and the twins $`b_0, \dots, b_{12}`$ of block $`b`$ from the pool's deal, the challenge $`c`$, the shifts and matrix of Twist, the sent score $`o`$ and the public bits $`\chi_l`$. Put $`e_0 = 1 - \sum_{l \ge 1}e_l`$, $`r_t = u_t + \sigma_t - 2^{17}w_t`$, $`\mathbf{k} = (\kappa c, \tilde\varsigma)`$, $`\beta_l = b_l + \chi_l - 2\chi_lb_l`$, $`n = o + \sum_l2^l\beta_l - 2^{13}w' - 2^{12}`$, $`\eta_0 = 2^{25}n + \mathrm{half}`$, $`\eta = \eta_0 + \tilde\varrho\psi`$ and $`\mathbf{f} = c^\ast c\kappa`$. Read "<i>x</i> ≥ 0" as: $`4x + 1`$ is the sum of the squares of its three roots. All equations are modulo $`p`$.

- (R1) $`8200^2 - \lVert\mathbf{a}\rVert^2 \ge 0`$. (R2) $`e_0, \dots, e_{15}, w_1, w_2, w'`$ are bits. (R3) $`r_t(\sum_le_l(M_{t,l} - 1) - r_t) \ge 0`$. (R4) $`\tilde\varrho(\sum_le_lH_l - \tilde\varrho) \ge 0`$.
- (R5) $`\tilde{B}^2 - \lVert\mathbf{k}\rVert^2 \ge 0`$. (R6) $`2\tilde\varsigma - \tilde{B}^2 + \lVert\mathbf{k}\rVert^2 \ge 0`$. (R7) $`\langle\mathbf{k}, \tilde{\mathbf{O}}\mathbf{a}\rangle + 2^{35} = 2^{36}\psi + 2^{19}\psi_1 + \psi_2`$ and $`\psi_1(2^{17} - 1 - \psi_1) \ge 0`$.
- (R8) $`\Theta - \eta \ge 0`$. (R9) $`\Theta + \eta \ge 0`$. (R11) $`z_t = y_t + \langle\mathbf{R}_t, \mathbf{x}\rangle`$ for $`t \lt 96`$, where $`\mathbf{x}`$ lists the first 291 entries less their centres.

```text
Entries, for the score n and its mask rho:
 1  w_t = (u_t + sigma_t) >> 17;   e_l' = 1 at l' = l, else 0;   radius = (rad + 2^99) >> 100;   room = Bt^2 - |kc|^2;   pad = isqrt(room)
 2  y = <(kc, pad), Ot a> + 2^35;   psi = y >> 36;   psi_1 = (y >> 19) mod 2^17;   psi_2 = y mod 2^19;   w' = (o + rho - n - 2^12) >> 13
 3  (E) 0 <= 8200^2 - |a|^2 < 2^18, |eta| <= Theta, chi = rho xor the twins, and each other equation but (R11) holds
 4  roots by the base's Scan(4 x + 1, bits, tries):   (R1) 20, 32;   (R3) and (R7) 34, 51;   (R4) 34, 34;   (R5) and (R6) 24, 43;
    (R8) and (R9) 30, 71

Rows(label, parts, x, b0, e), for the masks s_t of the row masks:
 1  up to 2^13 times:   for each t < 96:  repeat y = bits(e) until y <= 48 b0;   y_t = y - 24 b0
 2      H(label; parts, the 96 residues y_t - s_t(0) as one part) gives h_0 in 64 bytes and then R, row by row:
        an entry is the residue modulo 5, less 2, of the next byte below 255
 3      z = y + R x over the integers;   stop if each |z_t| <= 23 b0;   a sum travels as z_t + 23 b0, by pack(e)
 4  fail
```

**The claim.** Let name = pid ‖ $`b`$ ‖ $`i`$ ‖ ct ‖ $`k`$ ‖ $`\tilde{c}`$. Rows runs under dealt-rows on the parts name, $`o`$, $`\chi`$ (2 bytes each) and the first 309 masked entries, with $`b_0 = 2^{24}`$ and $`e = 30`$. Then H(dealt-sums; $`h_0`$, the packed sums) gives a digest $`h'_0`$ and 125 weights in $`\mathbb{K}`$. In order they are $`\gamma_1, \gamma_{3,1}, \gamma_{3,2}, \gamma_4, \gamma_5, \gamma_6, \gamma_7, \gamma'_7, \gamma_8, \gamma_9`$, where $`\gamma'_7`$ serves the range in (R7), then one $`\gamma_e`$ for each bit $`e`$ in the order of (R2), and one $`\gamma''_t`$ for each row. $`X`$ and $`Y`$ have the 437 positions of Table 4 and zeros up to 512, and

```math
\begin{aligned}
Z = {} & \gamma_1(4 \cdot 8200^2 + 1) - \gamma_{3,1} - \gamma_{3,2} - \gamma_4 - \gamma'_7 + \gamma_5(4\tilde{B}^2 + 1) + \gamma_6(4\tilde{B}^2 - 8\tilde\varsigma - 1) \\
& + \gamma_7(2^{36}\psi + 2^{19}\psi_1 + \psi_2 - 2^{35}) + \gamma_8(4\eta_0 - 4\Theta - 1) - \gamma_9(4\eta_0 + 4\Theta + 1) \\
& + \textstyle\sum_e\gamma_ee - \sum_t\gamma''_t(y_t + \langle\mathbf{R}_t, \mathbf{x}\rangle - z_t) .
\end{aligned}
```

**Table 4.** The positions of $`X`$ and $`Y`$. $`x_\ast`$ is the last element of $`\mathbb{K}`$ among the masks of the proof, for which no value is sent.

| Positions | $`X`$ | $`Y`$ |
|-|-|-|
| 257 | $`\mathbf{a}`$ | $`4\gamma_1\mathbf{a} + \gamma_7\tilde{\mathbf{O}}^\top\mathbf{k}`$ |
| 128; 1 | $`\kappa_0, \dots, \kappa_{127}`$; $`\tilde\varsigma`$ | $`4(\gamma_5 + \gamma_6)`$ times each of $`f_0, 2f_1, \dots, 2f_{127}, \tilde\varsigma`$ |
| 27 | the roots | the same, times the weight of their range, with a minus sign but for (R1) and (R5) |
| 19 | the bits $`e`$ | $`\gamma_ee`$ |
| 1; 1 | $`r_1`$; $`r_2`$ | $`4\gamma_{3,t}(\sum_le_l(M_{t,l} - 1) - r_t)`$ |
| 1; 1; 1 | $`\tilde\varrho`$; $`\psi_1`$; $`x_\ast`$ | $`4\gamma_4(\sum_le_lH_l - \tilde\varrho) + 4(\gamma_9 - \gamma_8)\psi`$; $`4\gamma'_7(2^{17} - 1 - \psi_1)`$; 0 |

The difference $`\langle X, Y\rangle - Z`$ is the sum of the errors of the 125 equations, each times its weight up to sign, and in section 8 it is this sum for the equations of the link.<sup>[proof](../proofs/pingo-dealt-as-specified.md#4-claims-and-programs)</sup> Fold and Point are those of [section 8 of the base](pingo.md#8-the-relation-and-its-folding), over $`\mathbb{K}`$, on nine levels under the label dealt-fold. The chain starts from $`h'_0`$, each coin is an element of $`\mathbb{K}`$, and the last call has the byte one above the count of levels. The masks $`\mu_0, \dots, \mu_{17}`$ and $`x_\ast`$ are the sharings 405 to 461, three for each: the prover reads $`r(0)`$ and a checker $`r(j)`$. The *body* of a proof holds the 405 masked entries, the 96 sums and the 19 values of Fold, in 4,980 bytes.

## 8. The link

Signer $`i`$ has $`m`$ twins $`b_s`$ and 160 twins $`\nu_t`$, which it owns as bits in the engine and deals again in the pool's deal. Put $`n_h = \lceil\log_2(m + 2)\rceil - 1`$, $`n' = m + 160 + 160n_h`$ and $`n_{\rm L} = \lceil\log_2(n' + 1)\rceil`$. H(dealt-tests; tr, $`i`$) gives the matrix $`\mathbf{R}^{\rm L}`$, row by row in $`\lceil m/8\rceil`$ bytes, low bit first, of which $`m`$ bits serve.

```text
Prove:   S_t = nu_t + the sum over s of R^L_(t,s) b_s;   pi_t = S_t mod 2;   h_(t,u) = bit u + 1 of S_t, for t < 160 and u < n_h
         Rows under dealt-link-rows, on x = kappa_0 .. kappa_127 with b0 = 1,100,000 and e = 26, on the parts tr, i, the root of the
         link's deal, the masked kappa and twins as sent in Roots (one part), the parities, and the masked h
         H(dealt-link-sums; h_0, the packed sums) gives h'_0, then a weight in K for each bit (b, nu, h), each parity and each row
Claim:   X lists the n' bits and x_*;   Y each bit times its weight, and 0;   zeros up to 2^(n_L)
         Z = the sum of Y, less the weighted nu_t + <R^L_t, b> - pi_t - 2 sum_u 2^u h_(t,u), less the weighted y_t + <R_t, kappa> - z_t
         Fold and Point on n_L levels under dealt-link-fold
Body:    parities (20 bytes, low bit first) || masked h, test by test || masked row masks || sums (312 bytes) || 2 n_L + 1 values of Fold
```

The masks of the link's deal stand in the order of the body, with three for each element of $`\mathbb{K}`$ and $`x_\ast`$ last. No check value of a link is opened. Each signer keeps its points of two *pool values*, which join the check of each later block.

## 9. The session

A pool passes through its steps once and in order, and a block through Rooted, Committed, Bound, Scored and Proved. The rules on states, refusals and lengths are those of [section 9 of the base](pingo.md#9-the-session). A message of Roots, Link or Prove has a *common* part, which all read, and then a listing, from which the coordinator cuts the parts. A signer never gets its own common part back, and puts its own copy at its place. This is rule (T2) of the proof.

**Table 5.** Messages, with lengths in bytes. Lists follow places.

| Step | Coordinator to signer | Signer to coordinator |
|-|-|-|
| Name | all holders, $`n_b`$, $`K`$ ($`2T + 4`$) | a hash of fresh bytes (32) |
| Coins | the list ($`32T`$), then the engine's replies | the engine's messages |
| Roots | the reply to the last lists | common: a root for each block (64 each), the root of the pool's deal (64), masked $`\kappa`$, $`b`$ and $`\nu`$ ($`10(288 + m)`$), a digest dg (64); listing |
| Toss | for each other signer, its common part, and part and path | the opening $`s_i`$ (32) |
| Link | all openings ($`32T`$) | common: the root of the link's deal (64), body; listing |
| Ready | for each other signer, its common part, and part and path | none |
| Commit | $`b`$ (2) | cm, padded cells ($`64 + 192\mathsf{c}K`$) |
| Reveal | $`b`$, $`V`$ as a set of bits, all cm, the padded sum ($`10 + 64T + 192\mathsf{c}K`$), then $`\mu`$ (64) to a helper | sd (48) |
| Score | $`b`$, all sd ($`2 + 48T`$) | scores ($`2K`$) |
| Prove | $`b`$, $`k`$, the scores of $`k`$ ($`4 + 2T`$) | common: salt (32), path ($`64\lceil\log_2K\rceil`$), the root of the block's deal (64), $`\chi`$ (2), body (4,980); listing |
| Answer | $`b`$, $`k`$, $`\tilde{c}`$, the scores ($`52 + 2T`$), then for each other signer its common part, and part and path | for each keeper an element of $`\mathbb{K}`$ and one of $`\mathbb{L}`$ (62), then a response (3,680) |

```text
pid, lst, sum, node, Vec as in the base, where lst lists the common parts of Roots;   ct as in the form on seeds, on tr' in place of tr
leaf = H(dealt-leaf; pid || b || i, k, salt, the 259 masked entries)      root of a block = H(dealt-block; pid || b || i, root of its leaves, root of its deal)
dg_i = H(dealt-toss; pid, i, s_i)                                         tr  = H(dealt-turn; lst, digest of the engine, all d in 2 bytes each, all s)
tr', then weights, from H(dealt-linked; tr, the common part of Link of place 0, ..., of place T - 1):
          one in K for each place, then 160 in L for each place
cm, pad = the first 64 bytes of H(commit; pid || b || i, sd), then 1,536 K values of c bits, read as pack writes them
vw, then weights, from H(dealt-view; ct, k || ctilde || scores, the common part of Prove of place 0, ..., of place T - 1):
          g_0 in K, g'_0 in L, then for each place g_p in K and g'_(p,0) .. g'_(p,12) in L
xi_ij, xi'_ij = the first value of Stream(dealt-key-prime; k_ij, {i, j}, vw || i || j) in K, and of dealt-key-binary in L, for keeper i
pads: Stream(dealt-pad-prime; k_jl, {j, l}, vw) and Stream(dealt-pad-binary; ...) give one value for each keeper, in order
lock = Vec(H(dealt-lock; vw, i, xi_i || xi'_i));   window: (d + the sum of the scores - 2^12 T) mod 2^13 lies in [v0, v1)
```

The owned bits of a signer give the mask $`\rho_i = \sum_l2^l\beta'_{k',l}`$ of each attempt, the twins $`b'`$ of each block and the twins $`\nu'`$. Draw takes the byte 8 for Prove, and Draw′($`e`$, $`x`$) is H(draw; own seed, pid, $`i`$, the byte $`e`$, $`x`$), in five parts with no block. It takes 9 for Link, 10 for $`s_i`$ and 11 for the note. In lines 8 and 11 of the base and in the coordinator's sum, read $`2^{\mathsf{c}}`$ for 1,024 and pack($`\mathsf{c}`$) for pack(10).

```text
Name      (C1) the request lists all holders, and the sizes lie within section 3 and the caller's two bounds;   line 1 of the base
Coins     (C2);   form pid;   run the engine until the last lists are sent
Roots     (M7) to (M9) hold for the reply
 3  for each block: make its deal, take its seed from Draw(3, x), for one string x of 32 fresh bytes, run Fix
    and take a salt for each attempt on Draw(4, seed), hash the leaves, build the tree and form the root of the block
 4  make the pool's deal, and mask kappa and the own bits b' and nu';   s_i = the first 32 bytes of Draw'(10, 32 more fresh bytes)
Toss      (D1) each common part has its length and residues below p;   (T1) under the root of each pool's deal
 5  form lst;   take the points of each kappa, b and nu;   send s_i
Link      (D2) each opening of the request, the own one too, gives the dg at its place
 6  form tr;   make the link's deal;   prove on Draw'(9);   (D3) Rows ends with sums
Ready     (D4) each body has its length, residues below p and sums z_t of at most 23 b0;   (T1) under the root of each link
 7  form tr' and the weights;   Delta_0 = the weighted Points of all links;
    Delta'_0 = the weighted nu'_t + <R^L_t, b'> + pi_t over all places and tests, on points in B;   the pool is ready
Commit    lines 7 and 8 of the base, on tr, modulo 2^c
Reveal    (A2);   at an approver (C14) first, then (A3) and (C6);   at a helper (A4);   in both roles the own cm stands
          at the own place;   form mu or read it, hash the padded sum, form ct, send sd
Score     (C7);   line 11 of the base;   send o = (Score(c) + 2^12 - rho_i) mod 2^13 for each attempt, and 0 for a void one
Prove     (C8), with the window above
13  chi = rho_i xor the twins b' of the block;   Twist, Matrix and Entries;   (C9) test (E) holds;   Rows on Draw(8);   (D3)
14  send the common part and the listing
Answer    on a block that is Proved;   (C12);   (D5) the sum lies in the window
          (D6) each chi lies below 2^13, and each body passes the tests of (D4)
          (D7) for each place, leaf and path with the root of the deal give the root of the block in lst
          (D8) for each other place the rotation is not void, and (T1) holds under this root
15  Delta  = g_0 Delta_0 + the sum over p of g_p Point_p;   Delta' = g'_0 Delta'_0 + the sum of g'_(p,l) (beta'_(p,k',l) + b'_(p,l) + chi_(p,l))
16  toward keeper i, signer j sends xi_ij + L_j lambda_i(j) Delta + the pads of higher places - those of lower places, in K,
    and xi'_ij + L_j lambda'_i(j) Delta' + all pads, in L;   xi_ii and xi'_ii are 0
17  z = y_1 + c share + the masks of line 18 of the base (+ lock at a keeper, for xi_i and xi'_i the sums of xi_ij and xi'_ij over j);
    send pack(23) of z mod q.   The block is used up.
```

No approver is idle or outside, so there are no gates and no covers. A signer may form its drafts in the deals of a block before the message, and this changes no byte.

**The coordinator** relays as Table 5 says, adds the padded cells, picks $`V`$, forms $`\mu`$, steers, and calls an attempt whose sum lies in the window and that has a pick, by any rule. It sums the values toward each keeper in both fields, takes the locks off, and goes on as in the base's Combine. After a false score, a long entry or an unequal twin the sums toward an honest keeper are not its keys, so the lock stays on.

A signature needs $`T_0 - 12`$ honest approvals of its context and message under this kid, and a key has [level 2](definitions.md#forgery) for the threshold $`T_0`$, read at approval, and level 4 at $`T_0 = 25`$.<sup>[proof](../proofs/pingo-helpers-notions.md#4-levels)</sup>

## 10. Tables of inputs

A party reads each input by [the rule on tables of inputs](definitions.md#descriptions-inputs-and-parameter-sets). For the description, key generation, the store and verifiers, [Table 4 of the form on seeds](glaze-helped.md#7-tables-of-inputs) holds with the first lines of Table 6 in place of its lines on numbers and on what is derived. The other lines follow Table B of [the proof](../proofs/pingo-wider-check.md#1-setting-and-set-up) and [its Tables C and D](../proofs/pingo-wider-check.md#34-the-relation-the-rows-and-the-folding). A refusal ends the pool or uses the block up, apart from (C14), a request of Name, a request for no block of a ready pool and the work ahead.

**Table 6.** The key, the pool and its blocks.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description | version, form, numbers, $`a`$, bits of a cell, keys | tested | (G0) (a) as in section 4; $`T_0`$ by (G0) (b); the keys by (G0) (e) of the form on seeds, which refuses a blank encapsulation key |
| | level, listed groups, dealers, pieces, lengths | formed | the row and $`a`$; a run and a Load test the level (Table 7) |
| derive | none | formed | a store that Load passed, of this form; seeds of groups of 1 to $`a + 1`$ parties that hold the party; piece, Shape |
| each step | fresh bytes | trusted | the caller; section 11 |
| | the pool that a message is for | picked | one in memory, whose next step this is; each Name starts a new one |
| Name | key, bounds on $`n_b`$ and $`K`$ | trusted | the caller |
| | the signers | formed | (C1): all holders, in order |
| | $`n_b`$, $`K`$ | tested | (C1) |
| Coins | list of $`T`$ strings | tested; free | (C2) at the own place; pid is formed |
| | program, counts, calls, sets $`U`$, sums over dealers, levels | formed | row, $`a`$ and sizes |
| round 1 | MAC | tested | (M1), before a point serves and before it sends more |
| | slices of owned bits | tested | here and once; lengths; (M2), and for an owner that lies (M4) and the four rows for each bit |
| | slices of drawn values | free | here and once; lengths |
| rounds 2 to 26, levels | sums | free | one reply for each round; one bit for each output and attempt, or one element for each node but 0 |
| round 2 | notes | free | one for each other place; its own is put in |
| rounds 3, 4 | MACs, points | tested | (M2); (M3), (M4) |
| batch, levels | weights, coins | formed | the chain; (M5) |
| second echo | MAC | tested | (M6) |
| Roots | the reply to the last lists (lists, MAC) | tested | (M7) to (M9); after its pass it forms its message, with the labels, runs, sets $`U`$ and counts of its deals |
| Toss | roots, masked values, digests of the others | free | (D1); its own are put in; lst is formed |
| | parts, paths | tested | (T1), at its own number in $`U`$ |
| Link | openings | tested | (D2), on lst; tr and $`\mathbf{R}^{\rm L}`$ are formed |
| Ready | roots, parities, masked values, values of Fold | free | one link for each other place; counts from $`n_b`$; a parity is one bit; its own is put in |
| | sums; parts, paths | tested | (D4); (T1); tr′, weights and both pool values are formed |
| Commit to Answer | $`b`$ | picked | a block of the ready pool, in the state that the step needs |
| Reveal | $`V`$ | picked | (A2); the role is formed, by (A3) and (A4); ct hashes $`V`$ |
| | all cm; padded sum | tested; free | the own cm at the own place; the others are free |
| at an approver | approval, context, message | trusted; tested | its host; (C14), (C6); $`\mu`$ is formed |
| at a helper | $`\mu`$ | free | 64 bytes |
| Score | all sd | as the base | (C7), with its own from the request |
| Prove | $`k`$; scores | picked; tested | (C8) |
| Answer | $`k`$, $`\tilde{c}`$, the own score | formed | (C12): those of its Prove |
| | scores | tested | below $`2^{13}`$; (D5) |
| | salt, path, masked leaf, root of the deal | tested | (D7), on the root of the block in lst |
| | parts, paths | tested | (D8) |
| | $`\chi`$; sums | tested | (D6) |
| | later masked entries, values of Fold | free | counts from section 7; one proof for each other place; its own is put in |
| | rotations, view, weights, keys, pads, points of blinds | formed | tr, ct, its keys of groups and the parts; (D8) |
| any time | a timeout | trusted | the host's clock; it ends the pool, which is wiped |
| ahead | $`b`$ | picked | the caller; a block of the ready pool that is not used up, once; drafts are formed, nothing is sent, and a refusal changes nothing |
| close | a pool or block | trusted | the caller, on public values; what closes is wiped |
| the coordinator | record, all replies | free | it holds no secret; for progress it takes sizes, context and message from its caller and the record as Table 4 of the form on seeds says; a false value ends a block or pool and identifies nobody |

## 11. What opens, and what the caller must ensure

**Values that open** are those of [section 10 of the base](pingo.md#10-what-opens-and-what-the-caller-must-ensure), and four more kinds. These are $`\chi`$ once (C8) has passed, also if Prove then fails, the places of words at or above $`p`$ in a stream, the verdicts of (M1) to (M9), and in Rows the counts of both loops, with the places of refused bytes and of the first row that fails in each dropped draw. The masks, sums and matrix of a dropped draw, and the side on which a row fails, must not show. The root of a block's deal shows in Roots only through the root of the block, and its listing only in Prove, but a listing is uniform and may show from the time it is formed. The theorem holds with [the values that open](../proofs/pingo-dealt-as-specified.md#1-the-theorem) and the listings in view, where its term for ML-DSA-87 is that of a signer that shows its rejected tries.<sup>proof</sup> Products in both fields run with no branch and no address that reads a secret, and are taken to need one time for all values.

**Duties.** Those of the base for its plain form hold, and so do duties 1 to 3, 5 and 7 to 9 of [the form on seeds](glaze-helped.md#8-what-opens-and-what-the-caller-must-ensure). Among them: the code's feature for other crates leaves one protocol for a key to the caller, steps on secrets run at a helper with no approval, an approval names the did of the description for whose parties it was given, from the application's record, a host enters a description for one group only, and each host writes a number into the bytes of Name and restores no process from a snapshot. Further:
1. *Fresh bytes.* The caller gives 64 at Name, 32 for the note, twice 32 at Roots, and 32 at each Link, Commit, Score and Prove. All are uniform but for the number in the bytes of Name, secret, drawn for this call and never repeated. None is sent as it comes. For static corruption, classical queries and one description the theorem needs less. The bytes of all steps but Name enter draws only, beside the own seed, so they may be known, chosen or repeated, and the 48 bytes of Name may come again under a number that no other call on stores of this source took, if they were uniform when first drawn and stay unseen.<sup>[proof](../proofs/pingo-dealt-as-specified.md#1-the-theorem)</sup> Whoever knows the $`s_i`$ of all honest signers ahead knows the toss, and false scores pass. The own seed hides these values.
2. *One proof for a block, one link for a pool.* A pool is never copied, written to disk or resumed, and a lost reply is sent again byte for byte or not at all.
3. *Sizes.* The caller bounds $`n_b`$ and $`K`$. The work and memory of the engine grow with their product, and those of Roots with it and with $`n_b`$: a ready pool of 100 blocks keeps about 43 kB for a block of ten attempts at $`a = 4`$,<sup>[measured](../code/glaze/helped/benches/dealt.rs)</sup> and [41 kB more](../benchmarks/designs/glaze-dealt-check.md) at $`a = 1`$. A committed block holds 16 kB more for each attempt, and drafts that are formed ahead add 0.18 MB to their block.<sup>[measured](../benchmarks/designs/glaze-dealt-check.md)</sup> A block grows again at Score and at Prove, which a helper reaches with no approval. In a pool the code refuses a shortfall of memory only for the long vectors of the check. Any other shortfall there, also in that step, ends the process with nothing wiped.
4. *Closing.* The caller closes each block that does not reach the end of Answer, which also wipes its drafts, masks and twins.
5. *Builds.* All builds form rotations, matrices, tables and weights bit for bit alike, and each is tested on the vectors. Most of those of section 13 pin small parameter sets or keys from a dealer, which only a build with the code's feature for tests replays. A build without that feature replays, by [a test in a crate of its own](../code/experiments/helped-without-dealer/tests/dealt.rs), the two runs among 25 on generated keys, those of [dealt-generated.txt](../code/glaze/helped/vectors/dealt-generated.txt). Equal rotations rest on plain IEEE doubles, by [Theorem 5 (a)](../proofs/pingo-code-forms.md#5-twist-and-matrix-in-doubles).<sup>proof</sup> On a random oracle the two programs for Matrix differ at some name with chance under $`2^{-1112}`$ ([Lemma 5](../proofs/pingo-dealt-as-specified.md#4-claims-and-programs)). Here this guards a secret: one false entry of a matrix at an honest checker shows a coefficient of an honest $`\kappa c`$ to a corrupt keeper with eleven more cheaters.<sup>[measured](../code/experiments/attacks-pingo/variants/helped-dealt-false-entry.out) among 25, with cheaters that know the place of the fault</sup>

**Limits.** They are listed with the most serious first. Limits 1 and 2 of [the base](pingo.md#10-what-opens-and-what-the-caller-must-ensure) hold, as does its tag on kept values in limit 4, with the seeds $`\sigma_G`$ among these values. So do the limits of [both](../proofs/pingo-wider-check.md#6-rules-attacks-and-limits) [proofs](../proofs/glaze-helpers-whole.md#6-what-dropped-rules-give-away-and-limits).

1. Any $`25 - a`$ stores together hold all seeds, whenever they leak, and each store holds its piece, so every store beyond twelve exposes one of the 13 hidden pieces. Thirteen stores, read at any later time together with a recording of the messages, open the masks, coins and entries of all earlier pools.<sup>[measured](../code/experiments/attacks-pingo/tests/helped_dealt.rs)</sup> The key then shows after about $`10^4`$ recorded releases,<sup>[scaled](../code/experiments/attacks-pingo/tests/helped_dealt.rs) from 94 releases, and played to a forgery among five holders</sup> so against theft of stores the threshold is 13. Losing one store ends the key.
2. Cloned or reset pools and runs of key generation, bytes of Name that are known or repeat whole, and repeated bytes in a long-term seed or a run of key generation lie outside the model, and since no signer is idle, no gate of an idle signer slows them. A restored ready pool serves all its blocks again, without approval if $`T_0 \lt 25`$, because a helper accepts any $`\mu`$. Two proofs from one block reveal the differences of their entries exactly, and two answers on one nonce reveal a piece. Repeated bytes at Name repeat all deals of a pool and the pads of round 2, so that a changed slice appears without a pad.<sup>[measured](../code/glaze/helped/tests/dealt_values.rs) among five holders</sup> Such slices can reveal points of the fair bits of the earlier pool.<sup>sketch</sup> If the bytes behind the note also repeat, the coordinator alone can replay the recorded engine, and one more link under the same masks yields the party's $`\kappa`$ by a small lattice reduction.<sup>[measured](../code/experiments/attacks-pingo/tests/helped_dealt.rs)</sup> The bound form of the base is not carried over.
3. All 25 holders must answer in every pool and in every block that signs. One absent or lying party stops all signing and key generation, and no one is identified.
4. At $`T_0 = 13`$ one honest approval suffices to sign, and helpers learn $`\mu`$.
5. Masked sums are not tested, so one corrupt holder can spoil a key during its generation.
6. Downloads dominate the traffic. On pools of 1,000 attempts a signer receives two to five times what it sends for a signature at five rounds, depending on $`a`$, and two to nine times for the pool.<sup>[computed](../code/calc/variants/helped_dealt_costs.py)</sup>
7. Adaptive corruption costs a guess of the corrupt set: 22.3 bits on all terms against a signature with too few approvals (24 for the win on contents), while the strong form costs what it costs in the base ([proof](../proofs/pingo-helpers-notions.md)). Quantum queries, at up to $`2^{104}`$ classical and honest calls, cost a quantum database in the solvers or a factor of 3 bits. In the query terms alone the 96 rows give the leading term, 2.4 bits above a search among challenges at equal numbers of calls ([proof](../proofs/pingo-dealt-quantum.md#1-the-theorem)). Several descriptions are not covered in the strong form. For forgery they may share a long-term seed, under the rules in duty 2 of the form on seeds ([proof](../proofs/pingo-helpers-committees.md#6-numbers)). The terms for one key then grow by a bit for each doubling of the caps on runs of key generation on protected descriptions, which add up over parameter sets and levels. ML-DSA-87 counts for each seed that may serve these, and ML-KEM up to 24 times for each such seed and run. Descriptions of the adversary add calls, signatures and decapsulations, and no factor. Two programs check the constants of section 7, [one](../code/calc/variants/dealt_programs_bounds.py) for the shells, tries and rows and [one](../code/calc/variants/dealt_as_specified.py) for the limits and claims as printed here. A refinement proof in Lean [ties the code to a model](../lean/ties/Refine/PingoHelped/Dealt.lean "Refine.PingoHelped.Dealt.session") of sections 2, 5 (the public side), 7, 8 and 9, except the engine, the secret side of deals and Matrix, under premises that it does not prove and with no game or bound. Under these premises the code replies at most once to each step of a block, over each sequence of calls on one pool.<sup>[Lean](../lean/ties/Refine/PingoHelped/DealtTraces.lean "Refine.PingoHelped.Dealt.traces")</sup> One premise is that each queue of the rounding in a nonce ends within $`2^{56}`$ turns, on all seeds and centres ([rounding](../lean/BOUNDS.md#s38), [nonces](../lean/BOUNDS.md#s40)). Model and code both draw a challenge from [256 bytes](../lean/BOUNDS.md#s3) of its stream, and the clause that Verify accepts a combined signature takes a challenge of full weight. [A corollary on the code](../proofs/pingo-dealt-as-specified.md#6-the-code) bounds forgery for this text, read with random oracles in place of the hashes, and shows that a build gives its replies under named premises. One is that these three parts and rounds 2 to 5 of key generation compute the values of this file. It rests on reading and on [a second program](../code/glaze/helped/reference), which replays honest runs and meets these rounds on the small parameter sets only.

## 12. Where this form departs from the proof

[Table 10 of the base](pingo.md#11-where-this-form-departs-from-the-proof) holds for the steps that this file takes from it, and so do the lines of [Table 6 of the form on seeds](glaze-helped.md#9-where-this-form-departs-from-the-proof) on sets of bits, on approval from outside, and on context and message. For the row of Table 10 on the did, [a proof of its own](../proofs/pingo-helpers-committees.md) bounds forgery beside several descriptions for the keys of this file. For the parameter sets of Table 1, [section 3 of the second proof](../proofs/glaze-helpers-whole.md#3-the-rows) stands for the paragraph on narrower words. [The third proof](../proofs/pingo-dealt-as-specified.md#5-proof-of-theorem-1) says what covers each row of Table 7 and each line taken from the other two tables, but for keys and coins from the dealer of the tests, which lie outside. Its Theorem 1 gives the bound for this form.<sup>proof</sup>

**Table 7.** Further departures, and what covers each.

| In the proof | Here | What covers it |
|-|-|-|
| any $`a`$ from 1 to 12 | $`a`$ from 1 to 6 | fewer rows |
| a party forms no root for a set above the level | one test, at the start of a run and at Load, which refuse if a listed group that the party holds has fewer than $`a + 1`$ or more than $`N - f`$ members | it forms roots only for groups of 1 to $`g = a + 1`$ parties, so the test passes ([Lemma 2 (b)](../proofs/pingo-helpers-as-specified.md#3-keys)); with no test, a level that is formed too low makes the seeds of all larger groups public (at $`a = 1`$ the pair keys), so that the coordinator alone [reads κ](../proofs/glaze-helpers-whole.md#6-what-dropped-rules-give-away-and-limits), and coins and entries as thirteen stores do in [limit 1](#11-what-opens-and-what-the-caller-must-ensure), and with the pair keys it signs at once with no approval if $`T_0 \lt N`$,<sup>[measured](../code/experiments/attacks-pingo/variants/helped-dealt-low-level.out) among five and seven holders</sup> while honest runs still sign |
| a set-up makes and compares the keys of groups, and pid hashes its run | none runs, and each key is $`\sigma_G`$ from the store | [section 4 of the second proof](../proofs/glaze-helpers-whole.md#4-the-theorems) |
| the request picks kid and $`S`$, with sizes $`K_b`$ | the caller loads a key, all holders sign, and blocks have one size | a narrower choice |
| a signer tests that its roots, values, notes and points stand in each list | they are not sent back, and it puts its own copies in | the same inputs to each hash as after a passed test ([change 2](../proofs/pingo-dealt-as-specified.md#5-proof-of-theorem-1)) |
| $`s_i`$ is fresh bytes | a draw on them, the own seed and pid | [section 3.3](../proofs/pingo-wider-check.md#33-the-steps-that-change) allows it, so the number in the bytes of Name mends a source that repeats here too |
| a note of the engine is fresh bytes | a hash of such a draw | [the paragraph on hashed notes](../proofs/pingo-wider-check.md#32-the-coin-on-dealt-bits) |
| the MAC of Join is tested before a point is read | the drafts are formed in round 1, and the slices are decoded and added first | nothing is sent or shown between the two but the verdict on their form ([Lemma 3](../proofs/pingo-dealt-as-specified.md#3-the-engine)) |
| one stream of the engine for each group, with positions by dealer | one for each group and dealer | each names pid and the dealer, and each value has a fixed position ([Lemma 2](../proofs/pingo-dealt-as-specified.md#3-the-engine)) |
| rows are numbered by distinct pairs of coins | chunks of 1,024 values, each with a first coin of its own | the pairs are distinct ([Lemma 3](../proofs/pingo-dealt-as-specified.md#3-the-engine)) |
| one label for each use of a stream, with field and keeper | one label for each field; the pads toward all keepers are the values of one stream, in order | values of one stream are independent ([Lemma 4](../proofs/pingo-dealt-as-specified.md#4-claims-and-programs)) |
| Fix draws two limbs in place of $`u`$ | the code also draws the base's $`u`$, and overwrites it | a private draw that nothing reads ([Lemma 6](../proofs/pingo-dealt-as-specified.md#4-claims-and-programs)) |
| no rotation is void, at each place | (D8) tests the other places | (C8) refused a void $`k`$, and (C12) fixes $`k`$ ([change 2](../proofs/pingo-dealt-as-specified.md#5-proof-of-theorem-1)) |
| test (E) names two bounds | it tests each equation, and that $`\chi`$ is the mask xor the twins | these hold for all coins once both bounds hold ([Lemma 6 (c)](../proofs/pingo-dealt-as-specified.md#4-claims-and-programs)) |
| the 64 bytes of Name are uniform | the host writes a number over 16 of them | Game 1 pays $`Q_nQ_h2^{-384} \le Q_h2^{-320}`$ in place of $`Q_h2^{-448}`$, inside [the room](../proofs/pingo-dealt-as-specified.md#5-proof-of-theorem-1) of over $`Q_h2^{-227}`$ under the term $`Q_h2^{-222.8}`$, which also holds $`Q_h2^{-424}`$ for the bounds on SampleInBall and ExpandA |
| one integer program for Matrix | two, by the target of the build, with no doubles; Twist proposes by doubles as in the base | they agree while the first entry of each $`w_t`$ lies below $`2^{31}`$ in size, which fails with chance under $`2^{-1672}`$ for a name and $`2^{-1112}`$ for some name ([Lemma 5](../proofs/pingo-dealt-as-specified.md#4-claims-and-programs)); tests of equal bits |
| a part is all of $`\iota_u\mathbf{D}`$ | it holds the listed values that sharings below the count read | Lemma W3 (a) reads a part through its points only ([Lemma 1 (b)](../proofs/pingo-dealt-as-specified.md#2-deals)) |

The code also holds two small parameter rows for its tests, behind a feature. No proof lists them.

## 13. Test vectors

[dealt.txt](../code/glaze/helped/vectors/dealt.txt) pins five whole runs, at $`(N, \mathsf{c}, a)`$ = (5, 11, 1), (7, 10, 2), (25, 11, 4), (5, 11, 2) and (25, 11, 2); those among 25 holders run on keys from a dealer. The deals of the fourth list nothing, and the last meets a tie in Runs and runs of two sizes in one field. Each has a pool on the engine and a signature, with kid, pid, lst, tr, tr′ and digests of all messages. These runs also fix the order in which the code reads its private draws, which this file leaves free as long as each try and each value, salts, sd, seeds, $`s_i`$ and the bytes behind a note among them, reads bytes that no other reads, at a place that follows only from the inputs of its step and from its earlier reads, never from the bytes of such a string or of one for Sample or the rounding, and in the streams of Roots from no input ([rule (F2)](../proofs/pingo-dealt-as-specified.md#1-the-theorem), which the code keeps). A draw of Sample counts as one value, and a second read of Draw(4) gives the same values again. [tests/forms/dealt_vectors.rs](../code/glaze/helped/tests/forms/dealt_vectors.rs) replays them. [far.txt](../code/glaze/helped/vectors/far.txt) pins whole runs among seven holders, on a key from a dealer, that sign on blocks past 255 and call an attempt past 255. [dealt-generated.txt](../code/glaze/helped/vectors/dealt-generated.txt) pins whole runs at (25, 11, 4) and (25, 10, 6) on generated keys, so a build for real keys meets a vector. No attempt in these runs has a void rotation. [A second program](../code/glaze/helped/reference), written from the three files on helpers and those on which they build, replays dealt.txt and far.txt whole, with the code's order of private draws. The small rows have cells of 11 bits at 5 holders and of 10 bits at 7, and a build that holds them takes them in (G0), with $`f + 1 \le T_0 \le N`$. Both small rows have $`T = N = T'`$, dev1 = 115,000, dev2 = 20,250 and $`n_E = 12`$. At 5 holders $`B`$ = 0.0410, $`\Lambda`$ = 0.87 and a piece has the variances 18,119,394 and 760,437, and at 7 these are 0.0420, 1.05, 13,589,545 and 570,328 ([rows.rs](../code/glaze/helped/src/rows.rs)). The variances are $`7.2^2 \cdot 2^{20}`$ and $`1.475^2 \cdot 2^{20}`$ over $`f + 1`$, rounded up. On these rows $`a \le f`$, and an attempt has $`94 + n_E`$ fair bits, $`121 + n_E + o`$ kept outputs and $`217 + n_E + o`$ products, for the $`o`$ carries of the base's circuit, which are 266 at $`T = 25`$.
