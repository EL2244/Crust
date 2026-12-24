# Signs on lines: a nonce for Moulin in blocks

This file specifies a nonce for Moulin whose secret signs are shared along the lines of a finite grid, with the nonces for an entire block of attempts drawn together. The design is explained in [the idea page](../ideas/test-hidden/signs-on-lines.md). [Moulin in blocks](moulin-block.md) takes the profile of 18 directions on the unaided engine, and section 8 gives the batch on [majority Moulin](moulin-majority.md). Defined here are the grid and its lines, the public signs and the coin that produces them, the nonce itself, the conditions Moulin's rejection theorem places on it, the signing constants of its two profiles, the batch of majority Moulin that makes a block, and a packed batch that makes one block in each slot. These definitions are used in [proofs/block-sessions.md](../proofs/block-sessions.md), [proofs/signs-on-lines.md](../proofs/signs-on-lines.md), [specs/group-key.md](group-key.md) and [specs/moulin-block.md](moulin-block.md). Anything this file leaves unspecified follows [the shared signing step](moulin-signing.md) and [majority Moulin](moulin-majority.md).

## 1. Overview

For each of the 2,816 coordinates of an attempt, Moulin's nonce uses 22 secret signs and bits, each of which requires one opened square. In this design the secret signs are common to all attempts of a *block* and are laid out on a three-dimensional grid. Every grid point gets a single sign, while every *line* of the grid gets two further signs beyond those belonging to its points. The signs at a line's points are each multiplied by a *public sign*. The line's *entry* is the product of two weighted sums of these signs. The entries of all lines go through a Paley matrix, the *mixer*, after which each mixed value is multiplied by one last secret sign to give the coordinates of the block.

The public signs come from a coin, which is opened only once every secret sign has been fixed. The nonce is not Gaussian. For its rejection theorem, the honest parties' dithers must contain Gaussian noise of variance $`\sigma_x^2/G`$, called their *normal part*, besides the noise that smooths the lattice. Section 6 lists the theorem's other requirements.

## 2. Profiles

This specification gives two profiles, each named after the number of directions of its lines. In Table 1, $`\mathsf{prime}`$ is the size of the field of the grid; $`\mathsf{levels}`$ is the number of points on a line; $`\mathsf{lines}`$ is the number of lines in use and also the order of the mixer; and $`K_B`$ is the number of attempts for which a block is used. Lean states [the same profiles](../lean/MoulinTracked/Statement/Lines.lean).

**Table 1. The profiles** <sup>squared weights, counts of signs, variance and bound [computed](../code/calc/moulin/lines_profiles.py)</sup>

| | 18 directions | 35 directions |
|-|-|-|
| $`\mathsf{prime}`$; $`\mathsf{levels}`$ | 193; 97 | 139; 93 |
| $`\mathsf{lines}`$ ($`\mathsf{lines} - 1`$ is prime and $`3 \bmod 4`$) | 670,400 | 675,840 |
| $`K_B`$; coordinates per block, $`2816 K_B`$ | 238; 670,208 | 240; 675,840 |
| places left out of the list: from place, count | 446,906; 82 | 424,667; 395 |
| lines of class 0, 1, 2 (by number) | below 422,512; below 445,897; the rest | below 407,345; none; the rest |
| weights $`\mathsf{wt}(m)`$, $`m = 4, 5, \dots, \mathsf{levels} - 1`$, as weight × repeats | class 0: 8×80, 12×2, 11×8, 12×1, 7×2; class 1: 8×11, 6×5, 4×4, 0×1, 9×70, 0×2; class 2: 8×60, 7×2, 4×3, 10×26, 4×2 | class 0: 7×6, 8×68, 9×12, 11×3; class 2: 11×1, 10×8, 8×76, 7×4 |
| sum of the squared weights, in each class | 6,618 | 5,981 |
| weights $`e_1`$, $`e_2`$ of the two signs assigned to a line | 40, 22 | 40, 21 |
| secret signs per block: points, lines, coordinates | 3,613,153; 1,340,800; 670,208 | 1,796,853; 1,351,680; 675,840 |
| secret signs per attempt | 23,631 | 15,935 |
| variance $`\sigma_x^2`$ of a coordinate | 477,308,375,200 | 435,109,509,120 |
| bound on $`\lvert x \rvert`$ | 5,886,040,578 | 5,560,811,520 |
| noise ratio $`G`$: the normal part of the dithers must have variance $`\sigma_x^2/G`$ | 165 | 24 |

## 3. The grid and its lines

- A *point* is $`(m, i, j)`$ with $`m \lt \mathsf{levels}`$ and $`i, j`$ in the field of $`\mathsf{prime}`$ elements. Its number is $`(\mathsf{prime}\cdot m + i)\,\mathsf{prime} + j`$.
- The *list* of all lines contains, for each $`a`$ less than the number of directions, the line with direction $`a`$ and offsets $`(i_0, j_0)`$ at place $`\mathsf{prime}^2 a + \mathsf{prime}\cdot i_0 + j_0`$. The point of this line on *level* $`m`$ is $`(m, i_0 + am, j_0 + a^2 m)`$, with coordinates reduced mod $`\mathsf{prime}`$. Two lines share at most one point.
- The *lines in use* are numbered in list order, skipping the places of Table 1. Line number $`\ell`$ is at place $`\ell`$ if $`\ell`$ is less than the first skipped place, and otherwise at place $`\ell`$ plus the count.
- The *class* of a line is determined by its number as in Table 1, and the line's weights $`\mathsf{wt}(m)`$ are the weights of its class.

## 4. The public signs

The *coin* of a block consists of one 64-byte *piece* from each dealer. A piece is 64 bytes of cSHAKE256 with the customization string moulin-lines/piece, applied to two parts: $`\mathsf{rid}`$, and the dealer's dither seeds concatenated in the order of the rounding pairs. Here and below, each part is encoded with encode_string. The piece remains hidden as long as any one of its seeds remains hidden. A batch is a single block: $`K = K_B`$ attempts under one task. Every dealer is a rounding party, and the audit opens the seeds of only $`K_a = \lfloor K/4 \rfloor`$ of the dealer's $`K + K_a`$ rounding pairs. The piece of every honest dealer therefore depends on seeds that remain hidden, unless the dealer discloses them on $`\mathsf{End}`$, and then no honest party passes the commit point (rule R of [majority Moulin](moulin-majority.md#5-the-commit-point)). In round 2 each dealer lists the binding hash of its piece. This hash is 192 bytes of cSHAKE256 with the customization string moulin-lines/bind, applied to three parts: $`\mathsf{rid}`$, the dealer's number in the run as two little-endian bytes, and the piece. The list is in the common part, so the echo *dealt* of round 3 covers it. But for such a disclosure, a dealer sends its piece only after that echo has passed. In round 4 each dealer lists its piece, again in the common part, so the pieces enter the transcript hash and the later echoes show that all honest parties read one coin. The coin is made of bound pieces and not of dealt values, since shares are untested in round 4 and a value dealt off degree defines another coin for each set of $`f + 1`$ parties. Before computing its message of round 5, every party checks each listed piece against its hash and drops the batch if any piece fails. The coordinator performs the same check in addition to the audit, and a dealer whose piece fails it is a cheater. When the sealed layer of section 15 of [majority Moulin](moulin-majority.md) is in use, the seeds, and therefore the piece, are derived from two inputs: the party's secret $`\mathsf{sv}`$ of that layer, and the transcript hash after the reply to round 1. In that case the binding hash is sent unencrypted, and the piece is sent encrypted. For each direction $`a`$, let $`\mathsf{bytes}_a`$ be the first $`\mathsf{levels}\cdot\mathsf{prime}\cdot\lceil \mathsf{prime}/8 \rceil`$ bytes of cSHAKE256 with the customization string moulin-lines/signs, applied to three parts: $`\mathsf{rid}`$, the pieces of all dealers concatenated (not added) in the order of their indices, and $`a`$ as two little-endian bytes. As a result, a dealer that copies another dealer's hash gains no advantage. The public sign of the line with direction $`a`$ and offsets $`(i_0, j_0)`$ on level $`m`$ is

```math
\mathsf{pub}(a, m, i_0, j_0) = -1 \text{ if bit } j_0 \bmod 8 \text{ of byte } \lceil \mathsf{prime}/8 \rceil (\mathsf{prime}\cdot m + i_0) + \lfloor j_0/8 \rfloor \text{ of } \mathsf{bytes}_a \text{ is set, and } 1 \text{ if not.}
```

Bits are numbered from the least significant end. The coin must not be opened before all secret signs of the block are fixed. The public signs of a block are used for that block alone.

## 5. The nonce

**Nonce**(secret signs $`\mathsf{pt}`$ on points, $`\mathsf{ln}_1`$ and $`\mathsf{ln}_2`$ on lines, $`\mathsf{out}`$ on coordinates; public signs $`\mathsf{pub}`$)

1. For each line $`\ell`$ in use, with direction $`a`$, offsets $`(i_0, j_0)`$ and points $`p_0, \dots, p_{\mathsf{levels}-1}`$, put

```math
\mathsf{short}_\ell = \tfrac14\Bigl(e_1\,\mathsf{ln}_{1,\ell} + \sum_{m \lt 4} \mathsf{pub}(a, m, i_0, j_0)\,\mathsf{pt}_{p_m}\Bigr), \qquad \mathsf{long}_\ell = e_2\,\mathsf{ln}_{2,\ell} + \sum_{m \ge 4} \mathsf{wt}(m)\,\mathsf{pub}(a, m, i_0, j_0)\,\mathsf{pt}_{p_m}, \qquad \mathsf{en}_\ell = \mathsf{short}_\ell\,\mathsf{long}_\ell .
```

Both sums are even, so $`\mathsf{en}_\ell`$ is an integer. In the batch, $`\mathsf{short}_\ell`$ is reduced mod $`P`$, where $`\tfrac14`$ denotes the inverse of 4, and it enters the product as the first operand.

2. Put $`\mathsf{mix} = \mathbf{U}\,\mathsf{en}`$, where $`\mathbf{U}`$ is Paley's matrix of order $`\mathsf{lines}`$: $`U_{rs} = 1`$ if $`r = s`$ or $`r = 0`$, $`U_{rs} = -1`$ if $`s = 0 \lt r`$, and otherwise $`U_{rs} = \chi(s - r)`$ for the quadratic character $`\chi`$ mod $`\mathsf{lines} - 1`$.
3. Return $`x_v = \mathsf{out}_v\,\mathsf{mix}_v`$ for $`v \lt 2816K_B`$. Attempt $`k`$ takes $`x_{2816k}, \dots, x_{2816k + 2815}`$ as its nonce, the first 1,280 facing $`\mathbf{s}_1`$.

Because two lines share at most one point, the entries are uncorrelated. Each entry has variance $`(e_1^2 + 4)(e_2^2 + \sum \mathsf{wt}^2)/16`$ in every class. Since $`\mathbf{U}\mathbf{U}^\top = \mathsf{lines}\cdot\mathbf{I}`$, each coordinate has variance $`\sigma_x^2`$ <sup>[computed](../code/calc/moulin/lines_profiles.py)</sup>. Step 2 is linear: each party applies it to its own shares. Except in the first row and column, it is a cyclic correlation of length $`\mathsf{lines} - 1`$. We compute it mod $`P`$ in 21 pieces of $`2^{15}`$, by transforms of length $`2^{16}`$: one transform over everything would need length $`2^{21}`$, but the largest power of two dividing $`P - 1`$ is $`2^{17}`$.

## 6. What the rejection theorem asks

We use the game of Moulin's rejection theorem, with the profile's variance $`\sigma_x^2`$ and noise $`\sigma_x^2/G`$. In each block the public signs are uniform and fresh, and the environment sees them at the start. In other words, the expansion of section 4 is modelled as a random oracle on a public coin. Tests must be [fair](../proofs/moulin-rejection.md#23-the-tests) at a bound $`B \le B_0`$, and every coordinate of a shift must be at most 7,841 (a coordinate of $`2g c\mathbf{s}`$ is at most $`2 \cdot 20 \cdot \tau\eta = 7{,}840`$). The blocks that count are those in which an honest party opened its piece of the coin, used or unused <sup>[sketch](../proofs/signs-on-lines.md#2-the-signing-layer)</sup>, but [the Lean theorem on sessions of one block](../lean/Block/Many/Main.lean#L12 "Block.Many.Main.secure_many"), at 18 directions, counts every block whose coin is drawn, across all keys at once. With this way of counting, $`2^{60}`$ attempts, at 238 or 240 to a batch, allow $`2^{52}`$ batches in total ($`2^{56}`$ at $`2^{64}`$); the steps do not test this cap. The host of each party (the machine or program that runs it) counts every block that the party starts, used or not, and the counts of all parties together bound the total. A copy or a restored store loses its count of blocks, so under copies the cap is a premise on run identifiers. Time alone keeps $`2^{52}`$ blocks with an opened piece out of reach, but not $`2^{52}`$ starts of a batch, since a start is cheap and needs no approval. Each host should therefore limit the rate of starts, for each coordinator and committee apart, and take starts only from coordinators that it admits, over authenticated channels. An honest coordinator must know this limit and stay below it, also after failed sets ([the crate's README](../code/moulin/lines/README.md#limitations)). Under these conditions, an event whose chance is $`\varepsilon`$ in the simulation has real chance at most the entry of Table 2 <sup>[Lean](../lean/MoulinTracked/Statement/Rejection.lean)</sup>.

**Table 2. The rejection theorem's bound**

| | $`B_0`$ | blocks of $`2^{60}`$ attempts in all | $`2^{64}`$ attempts |
|-|-|-|-|
| 18 directions | 0.0546 | $`1.040\,\varepsilon^{1679/1680} + 2^{-130}`$ | $`1.216\,\varepsilon^{671/672} + 2^{-131}`$ |
| 35 directions | 0.0573 | $`1.037\,\varepsilon^{463/464} + 2^{-128}`$ | $`1.355\,\varepsilon^{255/256} + 2^{-128}`$ |

Two conditions of the signing layer change accordingly. Condition 2 becomes $`B \le B_0`$ and the cap on coordinates, plus the window of section 7. In condition 5, the split of the dither is now $`\sigma_e^2 = \sigma_r^2 + \vartheta^2\sigma_x^2/(4Gg^2)`$ on each part.

## 7. Signing constants

The common constants in Table 1 of [moulin-signing.md](moulin-signing.md) ($`P`$, $`J`$, $`\Omega`$, cells, caps, challenge filter, offsets, quotient mask and $`\sigma_W`$), and the scales and lifts of the small set in Table 2 of the same file (up to 40 signers), apply unchanged. On majority Moulin they serve every size. In Moulin in blocks, where each party draws the whole dither, they serve up to 40 signers, and [its specification](moulin-block.md#1-the-task-and-its-parameters) gives a second set for up to 128. The remaining constants are replaced by those of Table 3. $`B`$ is the smallest multiple of $`10^{-6}`$ for which the caps bound the shift at the nonce's variance. With $`W_{\mathrm{lo}} = \lceil 54B\sigma_x^2 \rceil + 4J`$ and $`W_{\mathrm{hi}} = \Omega - \lceil 100.8B\sigma_x^2 \rceil`$, the window covers $`-16.8B \le \theta \le 9B`$.

**Table 3. Signing constants** <sup>[computed](../code/moulin/lines/src/suite/tests.rs)</sup>

| | 18 directions | 35 directions |
|-|-|-|
| $`\sigma_x^2`$ | 477,308,375,200 | 435,109,509,120 |
| bound $`B`$ on $`\lVert\pmb{\nu}\rVert/\sigma_x`$ | 0.051993 | 0.054455 |
| window $`W_{\mathrm{lo}}`$; $`W_{\mathrm{hi}}`$ | 1,348,691,429,588; 10,692,616,742,653 | 1,288,059,903,825; 10,805,795,590,743 |
| thresholds $`\mathsf{th}_0, \dots, \mathsf{th}_{12}`$ of the noise $`E`$ | 35171180431874, 35157988778625, 35131605498088, 35078839144703, 34973308099424, 34762259299995, 34340268004762, 33497135030854, 31817640115096, 28512002006738, 22302893581649, 14593915081228, 2585452528077 | 35169901046125, 35155430008313, 35126487966962, 35068604158426, 34952838734651, 34721325432219, 34258439147933, 33333787853718, 31493414357675, 27882808206866, 21184173587000, 12685793914977, 1985080093353 |
| whole dither, first and second part | $`\mathsf{Chain}(20; 715 \cdot 2^{44})`$, $`\mathsf{Chain}(19; 925 \cdot 2^{41})`$ | $`\mathsf{Chain}(20; 506 \cdot 2^{45})`$, $`\mathsf{Chain}(19; 505 \cdot 2^{43})`$ |
| normal part $`\vartheta\sigma_x/(2g\sqrt{G})`$, first; second | 5,378.5; 1,344.6 | 13,464.6; 3,366.2 |
| the rest $`\sigma_r`$, against its smoothing width, first; second | 10,087.9 against 9,182; 1,211.6 against 1,193 | 7,161.1 against 7,127; 1,397.7 against 1,391 |

The thresholds are computed as in [section 5.1 of moulin-signing.md](moulin-signing.md#51-exponential-noise), evaluated at $`6\sigma_x^2`$. A *smoothing width* is a width of the rest that smooths the lattice of $`\bar{\mathbf{A}}`$, as condition 5 of the signing layer requires. [Lean](../lean/Common/Smoothing/Main.lean#L19 "Common.Smoothing.used") proves this for all matrices except a fraction $`2^{-200}`$ of them, and the sum in the proof of [Lemma 2 of the signing layer](../proofs/moulin-signing.md#3-tools) yields the $`2^{-202}`$ of the condition <sup>[computed](../code/calc/variants/block_signing_bound.py)</sup>. Widths are over $`P`$ and in units of $`\mathbf{y}`$. Each of the $`2f + 1`$ rounding parties samples its share of the whole dither in the same way as in majority Moulin, so any $`f + 1`$ of them reach it. For 18 directions, the whole dither is the same as Moulin's.

## 8. The batch

The task is that of a [plain batch](moulin-majority-bytes.md#2-parties-committee-task-and-share) of majority Moulin with $`K = K_B`$, the string `moulin-m-lines-1` as its first part, and an eighth part of one byte that names the profile (18 or 35). The profile fixes the window, the thresholds and the dither of Table 3, so $`\mathsf{rid}`$ binds all of them, and the online phase reads the window of the batch's profile. A party refuses the task unless it has accepted the profile and a set of this size, $`K`$ is the profile's $`K_B`$, and the stored sharing is one of majority Moulin, which holds a FIPS 204 key with $`\Gamma`$ at the scales $`(5, 20)`$. Options and online variants of majority Moulin are left out: a party refuses a task whose first part is this string with any ending added. All parties of a committee and its coordinator accept the same profile and the same largest set, and no step tests this. A party with another profile or a smaller largest set refuses blocks that the others take, and counts as late. Parties that differ can also let the coordinator run packed batches on majority Moulin's own nonce beside blocks, or both profiles under one key. A key can meet both profiles one after the other too, through a new setting or a move to another committee, where [the theorem on the signing layer](../proofs/signs-on-lines.md#2-the-signing-layer) takes one profile for a key. The sealed layer wraps the batch as it wraps the plain batch, and a ninth part names it. Without the layer, one repeated seed or copied process at one honest party can give the whole key to the coordinator and $`f`$ corrupt parties <sup>[measured](../code/moulin/lines/tests/repeat.rs) on a small block</sup>. A party therefore serves a block, and the batch of four attempts below, only under the layer and refuses every task without it, since a party that takes batches both with and without the layer lets the coordinator choose the weaker.

The sources are dealt in this order: points, $`\mathsf{ln}_1`$ of all lines, $`\mathsf{ln}_2`$ of all lines, coordinates, and then 764 bits an attempt for the noise $`E`$ and the two mask candidates. A sign is its source divided by the root below $`P/2`$ of its opened square, so $`\mathsf{short}_\ell`$ and $`\mathsf{long}_\ell`$ are linear in dealt values once the public signs are known. The audit opens $`K_a = \lfloor K/4 \rfloor`$ rounding pairs, and each read of a strike in its draw takes two bytes, least first, since a block has more than 255 pairs. Cheaters who spoil $`n_{\rm sp}`$ pairs by large errors pass it with chance at most $`(K/(K + K_a))^{n_{\rm sp}} + 2^{-40}`$.<sup>[proof](../proofs/moulin-forms-steps.md#2-the-audit-and-the-centre)</sup>

**Table 4. The rounds that differ from the plain batch**

| Round | Reveal (dealers), beside the products for $`E`$ and the mask candidates | Added beside it |
|-|-|-|
| 2 | | the binding hashes of the pieces |
| 3 | the squares of all sources of the block | |
| 4 | | the pieces |
| 5 | $`\mathsf{en}_\ell`$ less a working mask, for each line, with operands $`\mathsf{short}_\ell`$ then $`\mathsf{long}_\ell`$ | the test of the pieces; the dealers expand the public signs |
| 6 | $`x_v - \hat{x}_v`$ for each coordinate, with operands $`\mathsf{out}_v`$ then $`\mathsf{mix}_v`$, where $`\hat{\mathbf{x}}`$ is the vector mod $`P`$ of the attempt's rounding pair | step 7 of Algorithm 5 of majority Moulin, one round later |
| 7 | $`u'`$ as 256 inner products an attempt, under output masks | |

The products for $`E`$ and the mask candidates (1,165 an attempt, in rounds 4 to 9), round 1, rounds 10 to 19 and the online phase are those of majority Moulin.

**Table 5. The sizes of a block,** beside the values of the check

| | 18 directions | 35 directions |
|-|-|-|
| sources | 5,805,993 | 4,007,733 |
| working masks, $`\mathsf{lines} + 1165K`$ | 947,670 | 955,440 |
| output values mod $`P`$, $`2816(K + K_a + 1) + 498K`$ | 957,692 | 967,136 |
| output values mod $`q`$, $`2816(K + K_a)`$ | 836,352 | 844,800 |
| products $`M`$ of the check, $`\text{sources} + \mathsf{lines} + 6797K`$ | 8,094,079 | 6,314,853 |

After a failed set, or where Choose gives a set above the size that the parties accept, the coordinator does not cut the set and opens a batch of four attempts on majority Moulin's own nonce, which it does not pack. Blocks resume once a set has signed and Choose gives a set within this size. Cheaters can force sets above this size with nobody identified, through the flag $`\mathsf{wide}`$ ([section 10 of majority Moulin](moulin-majority.md#10-choosing-the-next-set)), which stays set until $`f/2`$ parties are identified, the key moves or the coordinator restarts. A party that serves blocks admits this batch only unpacked, with four attempts, with no option or online variant and under the sealed layer, counts it as one block toward the cap of section 6, and starts no other batch of majority Moulin on the key. The code tests the form at a party, and leaves the count and the coordinator's choice to its callers. Admit spends no approval on a batch and counts no live batches, so the host caps its live blocks for each committee. Without this cap a corrupt coordinator can open blocks until the host runs out of memory, which silences a party that serves a second committee. At one rate of signing a block lives about 7.5 to 60 times as long as a batch of 32 to 4 attempts. Clones of parties made within the lifetime that the host sets for a batch add up on it in [the layer's bound](moulin-majority.md#15-the-sealed-layer), and a shorter lifetime retires most of a block.

[The proof file](../proofs/signs-on-lines.md) covers the nonce, and the signing layer where one honest party draws the whole dither, under the first form of Open, and a key serves blocks of one profile. It gives sketches for the signer of this batch, with a shared dither and the second form of Open, and for a key that also serves the batch of four, which pays the losses of both nonces. It does not cover this batch, whose sizes also lie above those for which majority Moulin bounds the error of its check. [The proof of the sealed layer](../proofs/resets-moulin-majority.md) does not treat the coin. Within the layer's bound all dealers can be corrupt or hit by a repeat or a clone, at even $`T`$ or on a larger set, and the reason of section 4 for a hidden coin, an honest dealer, then does not apply.

## 9. Check and replay

The check of majority Moulin covers every relation: each square, each entry, each coordinate, each inner product and each product for $`E`$ and the mask candidates. Before the commit point a failed batch discloses its early secrets and the coordinator replays it, as in majority Moulin. A piece follows from its dealer's dither seeds, and the public signs from $`\mathsf{rid}`$ and the pieces, so a replay forms both again. The pieces of round 4 join the audited seeds as the values from early secrets that a batch sends before the commit point (duty 3 in [section 9 of majority Moulin](moulin-majority.md#9-identification)).

## 10. Packed batches

A batch can hold one block in each slot of [packed Moulin](moulin-packed.md). This section gives it as changes to that batch, in its notation. Each block needs public signs of its own, so the weights of a line's sums differ from slot to slot. Let $`\mathcal{L}_h`$ be the public polynomial of degree $`\kappa - 1`$ that is 1 at slot $`h`$ and 0 at the other slots. A party applies the map of slot $`h`$ to its shares, which gives a packed value $`\langle c_h \rangle`$ that is right in slot $`h`$. Then $`\sum_h \langle c_h \rangle \mathcal{L}_h`$ is right in every slot and has degree $`\bar{f} + \kappa - 1 \le 2\bar{f}`$, so it opens under a mask and returns at degree $`\bar{f}`$, as a product does. All degrees, the bound $`2\bar{f} + 1 \le m`$ and the check stay those of packed Moulin. No theorem covers this batch, but for the bound on its audit. [The code](../code/moulin/lines/src/packed) is tested.

**Task.** The task is that of packed Moulin with the first part `moulin-m-lines-packed-1`, the count $`K_B`$ in the place of $`K`$, and the profile's byte as a ninth part. The sealed layer wraps the batch as it wraps that of packed Moulin, and a tenth part names it. Sections 7 and 8 apply, but for the task, the rounds and the counts. Options and online variants are left out here too, and a party refuses any ending on this first part. A party refuses the task unless it has accepted the profile and a set of this size, the count is the profile's $`K_B`$, and the stored sharing is one of majority Moulin. All parties of a committee and its coordinator take one cap $`\kappa_0 \le 16`$, and beside the tests of packed Moulin a party refuses $`\kappa \gt \kappa_0`$. The largest set that they accept has room for $`\min(N, 2f + 2\kappa_0 - 1)`$ parties, and for $`T`$ at least, since an honest party with lower caps refuses and counts as late. A committee whose parties accept smaller sets takes a smaller $`\kappa_0`$. The coordinator takes $`\kappa = \min(\kappa_{\max}, \kappa_0)`$, and opens a plain block if $`f \lt 3`$ or $`\kappa \lt 2`$. The batch has $`K = \kappa K_B`$ attempts and audits $`K_a = \lfloor K/4 \rfloor`$ rounding pairs. Slot $`h`$ of every packed value serves block $`h`$, and attempt $`g`$ of block $`h`$ has the number $`K_Bh + g`$. The sources stand in the order of the plain batch. There are no mixing masks, since the mixer is the same in all slots. The vector $`\hat{\mathbf{x}}`$ of each rounding pair fills $`\lceil 2816/\mathsf{wd} \rceil`$ whole dealings, so a coordinate is the same output in every pair. The vectors $`\hat{\mathbf{y}}`$ follow one another in the deal modulo $`q`$ with no gaps. The output deal modulo $`P`$ holds the masks of Keep, then the pairs, then $`\hat{\mathbf{s}}`$, the masks of $`u'`$ and the check's own values.

**Table 6. The rounds that differ from the packed batch**

| Round | All of $`S`$ send | Reply | Beside it |
|-|-|-|-|
| 2 | corrections and offsets | sums | binding hashes of the pieces, from $`\mathcal{D}`$ |
| 3 | squares of all sources | a root of each slot, in the common part | echo *dealt*; rounding messages |
| 4 | $`\mathsf{out}_v`$ and each bit of the hidden coins | Return | audit; offsets of the nonces' masks; pieces, from $`\mathcal{D}`$; the image of the rounded nonce, in the common part |
| 5 | $`\mathsf{short}_\ell`$ and $`\mathsf{long}_\ell`$; products of the hidden coins | Return | each party tests the pieces |
| 6 | $`\mathsf{en}_\ell`$; products | Return | |
| 7 | $`x_v`$ under an unpacking mask; products | $`x_v - \hat{x}_v`$ in the common part; Return | |
| 8 | products | Return | $`\mathcal{D}`$ reveals $`u'`$ |

Round 1, rounds 9 to 20, the hashes of run keys and both salts are those of packed Moulin. Parties read $`\mathbf{x} - \hat{\mathbf{x}}`$ and form $`\mathbf{w}^{\rm pub}`$ themselves, as in the plain batch. No echo covers $`\mathbf{w}^{\rm pub}`$, so it joins the public values that all honest parties must compute alike ([section 12 of majority Moulin](moulin-majority.md#12-rules-that-no-test-enforces)). Each value under Return opens less a fresh working mask.

1. **Roots.** The coordinator tests that each opened value is a nonzero square and lists a root of it. Each party refuses a root of 0. The logged relation says that the square of the source equals the public polynomial of degree $`\kappa - 1`$ through the squared roots. A sign is its source over its root, for either root, and no party tests which one is listed.
2. **Single signs.** $`\mathsf{out}_v`$ is the product of its source with the public polynomial through the inverse roots, and a bit is half of such a product plus one half.
3. **Public signs.** Each party of $`\mathcal{D}`$ gives one piece, as in section 4. The stream of slot $`h`$ reads the joined pieces followed by the byte $`h`$, as one part, so no two slots share their signs.
4. **Factors.** For each slot $`h`$ a party multiplies its share of each source by the inverse root of slot $`h`$ and applies step 1 of **Nonce** under the public signs of slot $`h`$. This gives its shares of $`\langle c_{h,j} \rangle`$ for the $`2\,\mathsf{lines}`$ factors $`j`$, and factor $`j`$ is $`\sum_h \langle c_{h,j} \rangle \mathcal{L}_h`$.
5. **Masks of the nonces.** They are dealt in round 4, once the audit is drawn, as a second list on a stream of the run key that no other value of the batch reads (label `deal`, name `kept`, modulo $`P`$), since a restart of the stream of round 2 would show differences of targets. The list has one group of $`\lceil 2816/\mathsf{wd} \rceil`$ dealings for each $`g \lt K_B`$, in the order of $`g`$. In slot $`h`$, dealing $`\iota`$ of group $`g`$ targets dealing $`\iota`$ of the pair that serves attempt $`g`$ of block $`h`$. A dealer keeps the secrets of its polynomials under the pairs until round 4. Audited pairs need no mask. The audit still draws pair by pair, on two bytes for each strike. Its bound grows with $`\sqrt{K_a}`$, so larger rounding errors pass, but the chance of section 8 stands, since $`K_a(2f + 1) \le 960 \cdot 127`$ lies in the range of [Lemma 1 on the audit](../proofs/moulin-forms-steps.md#2-the-audit-and-the-centre).<sup>[computed](../code/calc/terms/short_shares.py)</sup> The code adds the audit's shares in unsigned 64-bit words, since the mean of a sum passes $`2^{63}`$ from 14 slots on. At 16 slots a sum has mean $`2^{63.3}`$ and worst case $`2^{65.3}`$, so the room is statistical.

**Check.** It is the packed check with no mixed products. A square takes one number, and its public side stands in the linear pair. Each single sign and each bit of round 4 is a logged relation with one product, its source times the public polynomial through the inverse roots. Without these relations a coordinator alone could shift a sign or a bit by a false Return, and the nonce would leave the distribution that the rejection theorem takes, so that released responses can show the key. The check refuses a false value of round 4 ([test](../code/moulin/lines/tests/packed.rs)). The relations of the factors bring no product of their own, and their results stand in the linear pair. With $`j`$ from 1, all short factors before the long ones, and $`\iota_0 + 1`$ the number of the first, the first part takes the $`\kappa`$ further pairs $`\bigl(\sum_j \gamma_c^{\iota_0 + j} \langle c_{h,j} \rangle,\ \mathcal{L}_h\bigr)`$ for $`0 \le h \lt \kappa`$. The target on $`W`$ counts each $`[\hat{x}_v] + (x_v - \hat{x}_v)`$ as it counts the results of Keep.

**Online phase.** A phase spends attempts of one block. The request and the phase's first transcript hash read one more part, the string `block` followed by the byte $`h`$. Fresh also requires $`h \lt \kappa`$ and $`g \lt K_B`$ for each number $`g`$ of the request, since a larger $`g`$ would name an attempt of the next block a second time. A packed batch signs no key file, so the file is signed on a plain block or on the batch of four. The coordinator opens the batch of four for it in place of its next packed batch, on the signers that Choose gives, and does not retire a live packed batch for the file. Until the file is signed, older committees keep their shares ([section 11 of majority Moulin](moulin-majority.md#11-resharing)).

**Duties of the caller.** Those of section 8 hold. A party serves this batch only under the sealed layer, whose [good party](moulin-majority.md#15-the-sealed-layer) must be a signer: a helper does not count. At one rate of signing the batch lives $`\kappa`$ times as long as a block, so the host must give it an expiry. Where packed batches are admitted, the caller counts each as 16 blocks toward the cap of section 6, used or not. A failure before the commit point, a failed online test, a restart or a change of set drops all that is left of the $`\kappa`$ blocks.

## 11. Test vectors

[code/moulin/lines/vectors/lines.txt](../code/moulin/lines/vectors/lines.txt) holds, for both profiles and under fixed rules for the signs, lines with their classes and places, entries of $`\mathbf{U}`$, the products $`\mathbf{U}\mathbf{v}`$ and $`\mathbf{U}^\top\mathbf{v}`$, and each line's first sum, that sum over 4 mod $`P`$, and its second sum, as [vectors/make.py](../code/moulin/lines/vectors/make.py) prints them, with digests of whole blocks. In lines.txt a line's "place" is its number and its "kind" its class.

lines.txt also holds a piece, a binding hash and, for each profile, a digest of the public signs from three pieces, as section 4 defines them. Their inputs are those of make.py, and the hash binds 64 fixed bytes under the dealer's number 3, not the printed piece.

[vectors/lean.txt](../code/moulin/lines/vectors/lean.txt) holds values of Lean's definitions of the nonce (points, weights, signs read, entries, the mixer) at both profiles and a small one. [vectors/runs.txt](../code/moulin/lines/vectors/runs.txt) pins the tasks of both profiles and two batches of four attempts, without and with the sealed layer, on a small test profile. [vectors/packed.txt](../code/moulin/lines/vectors/packed.txt) does the same for the packed batch at two slots. No vector pins a batch at either profile, nor the audit's draw on two bytes. The code and these vectors fix the places of the two fields that this page adds to the messages of majority Moulin, the list of bound pieces and the pieces of round 4. The code also fixes the fields of the packed batch and the order of values in them.
