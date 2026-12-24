# Moulin in blocks: specification

This is the specification of Moulin in blocks, a variant of the batch of [unaided Moulin](moulin-unaided.md). In one session a block prepares 238 attempts with the nonce of [signs on lines](signs-on-lines.md), cutting the bytes per signature to about half. The form specified here is the one on the large ring. Of the protocol and [its engine](moulin-unaided-engine.md), only the changes are listed. Everything else is as specified there. [The page](../ideas/test-hidden/block-sessions.md) explains the idea. In [the proof file](../proofs/block-sessions.md) this form is row 0, and that file says what Lean proves of it. The code is the crate [moulin-block](../code/moulin/block).

A *block* is a batch whose 238 nonces share their secret signs along lines. Key generation, resharing, stored shares, loading and the four online rounds are as for unaided Moulin, on a key set reserved for blocks. In the engine, the ring, the primes, the reference string, the rounds and the three tosses are unchanged, and a block takes the 20 rounds of a batch. "Table 1 of lines" and similar references below point to parts of the specification of signs on lines at 18 directions; Table 6 and sections 5.2 and 5.3 are in the engine's specification; any other section or table number given without a source refers to this file.

## 1. The task and its parameters

A committee whose key serves blocks names key set 5, which serves up to 40 signers, or key set 6, which serves up to 128. Key generation and resharing take the parameters of set 0, the standard key, whose test and stored values serve both rows of Table 1. At key set 5 a committee has $`T \le 40`$, and a resharing takes at most 40 old parties. The committee's hash holds the byte of the key set, and **C1** of a resharing, its [check of the task](moulin-unaided.md), compares the bytes of the key sets, so a key keeps its set. **C1** of a batch of any kind other than 5 refuses both sets, so no key serves both blocks and plain batches, and the key file of a block key is signed in a block.

The task of a block has the parts of a batch's task, with kind 5 and $`n_a = 238`$. These bytes enter the nonces of round 0 and $`\mathsf{sid}`$, so the session's name fixes the program, the engine's constants and the parameter set. **C1** admits kind 5 only with $`n_a = 238`$ and a key set, 5 or 6, that serves the number of signers, and it admits this $`n_a`$ for no other kind. All other tests of C1 are those of a batch. A block may take [products by carries](moulin-unaided-engine.md#44-multiply-by-carries-optional) under the first part `moulin-c`. Blocks by carries are an option of this specification and are not built.

The key set fixes the parameters, so a key meets one row of Table 1. Scales, lifts, dithers, the key test and the margin of the pick are those of the standard key's small set at key set 5, and of its large set at key set 6. The window and the thresholds of $`E`$ follow the variance of the nonce, which is $`477{,}308{,}375{,}200`$.<sup>[computed](../code/calc/variants/block_signing_bound.py), with $`B`$ and the window of Table 1</sup>

| Key set; signers | Scales | $`B`$ | $`W_{\mathrm{lo}}`$ | $`W_{\mathrm{hi}}`$ | Thresholds of $`E`$ |
|-|-|-|-|-|-|
| 5; up to 40 | 5, 20 | 0.051993 | 1,348,691,429,588 | 10,692,616,742,653 | Table 3 of lines |
| 6; up to 128 | 6, 24 | 0.062391 | 1,616,696,263,796 | 10,192,341,052,131 | the same |

**Table 1.** Each party draws the whole dither of each part, as in a batch. The second set exceeds two bounds that the specification of lines prints, 0.0546 on $`B`$ and 7,841 on a coordinate of a shift; here a coordinate reaches $`2 \cdot 24 \cdot \tau\eta = 9{,}408`$. The second set rests on the weaker row of [that proof's Table 1](../proofs/signs-on-lines.md), for $`B \le 0.0627`$ and coordinates up to 9,409, where an event of simulated probability $`\varepsilon`$ has real probability at most $`1.071\varepsilon^{1423/1424} + 2^{-128}`$ over $`2^{60}`$ attempts, in place of $`1.040\varepsilon^{1679/1680} + 2^{-130}`$.

## 2. The program

**The coin** is toss 1, whose pieces are committed in round 1 and opened in round 2. After C4 and C5 on the reply to round 2, a party keeps the total. For each direction $`a \lt 18`$ it reads $`\mathsf{bytes}_a`$, the first 468,025 bytes of the stream $`(64 + a, 0)`$ of this toss, and takes the public signs from them as section 4 of lines does. The engine's projections read the first numbers 1 to 3 of this toss. The coordinator needs no public sign. In the crate it makes C5 on this toss too and sends no reply if C5 fails ([test](../code/moulin/block/tests/lies.rs)). Security does not need this test.

**The nonce.** **Block** of the [signing layer](moulin-signing.md#41-a-block-of-four-nonces) is removed, and these steps take its place. A sign is a source over the root of its opened square, as in Sign, a [source](moulin-unaided-engine.md) being a shared random value whose square round 3 opens, and C7 refuses a square that is zero or has no root.

1. Round 3 opens the squares of all sources: 3,613,153 for points, 670,400 each for the first and the second own signs of lines, 670,208 for coordinates, and 764 for each attempt's bits.
2. For each line $`\ell`$ form $`\mathsf{short}_\ell`$ and $`\mathsf{long}_\ell`$ by step 1 of section 5 of lines, modulo $`P`$ and with the factor $`1/4`$ in the first. Round 4 runs Product on them, with the left factor of twin $`\ell`$ as the mask of $`\mathsf{short}_\ell`$ and the right factor as that of $`\mathsf{long}_\ell`$. The results are the entries.
3. Apply the mixer $`\mathbf{U}`$ of section 5 of lines to the entries, and keep the first 670,208 values $`\mathsf{mix}_v`$. Round 5 runs BySign on $`\mathsf{mix}_v`$ with twin $`v`$ of BySign, which is twin $`670{,}400 + v`$ of the layout and whose left factor is the source of $`\mathsf{out}_v`$. The result is $`x_v`$.
4. Attempt $`a`$ takes the values $`x_v`$ with $`2816a \le v \lt 2816(a + 1)`$, in this order, as its nonce $`\mathbf{x}`$.

The noise $`E`$, the two candidates and the cell bits are formed as in a batch, with the thresholds of Table 1. Rounds 6 to 11 are those of a batch. The final check weighs all opened values, so a party passes the weights of each lane back through the mixer and through the sums along lines by their transposes.

**Openings.** Four entries of Table 6 change; all keep their rounds and their order.

| Entry | Round | Value | Mask | Count |
|-|-|-|-|-|
| 1 | 3 | squares of sources | none | 5,805,993 |
| 11 | 4 | entries of $`\mathbf{s}(\mathsf{m})`$, by copy and slot | copies | 135,168 |
| 12 | 4 | $`\mathsf{short}_\ell`$ and $`\mathsf{long}_\ell`$, interleaved, by line | left, right of twin $`\ell`$ | 1,340,800 |
| 18 | 5 | $`\mathsf{mix}_v`$ | right of its twin | 670,208 |

**Table 2.** A copy slot that serves mask $`256b + k`$ of a test row carries entry $`255 - k`$ of $`\mathsf{NTT}_P(s_b(\mathsf{m}))`$, as in section 5.2. A build that lets it carry another entry voids the rejection test, and no check of a run detects this, since signatures still verify; [a test of the crate](../code/moulin/block/src/program/tests.rs) checks the entries of each triple. Rounds 4 to 11 open 4.12 million values.<sup>[computed](../code/calc/moulin/block.py)</sup>

**Layout.** The rule of section 5.3 for a batch holds with $`n_a = 238`$ and three changes.

1. There are 21 full stacks and 6 overflow stacks. Full stack $`s`$, counted from 0, belongs to *triple* $`\lfloor s/6\rfloor`$. Four triples of copies follow the stacks, and copy $`g`$ of triple $`\gamma`$ is the ciphertext number $`3\gamma + g`$ among them. Mask ciphertext $`g`$ of a full stack is paired with copy $`g`$ of its own triple only, and these pairs are listed by stack and then by $`g`$. Slot $`\iota`$ of this copy serves the masks below 2,816 of test rows that lie at slot $`\iota`$ of mask ciphertext $`g`$ in the stacks of its triple, and it is in use if there is such a mask. Steps 4 and 5 see the empty slots of all twelve copies.
2. The twins are 670,400 for lines, which may take spare places, and then 670,208 for BySign.
3. The first run of free slots holds the sources of points, with point $`(m, i, j)`$ at place $`193^2m + 193i + j`$, then those of the first and of the second own signs by line. The runs of the attempts follow.

This gives 652 ciphertexts and 725 pairs. The matrix $`\mathsf{B}`$ has norm below 4.13, and the row sums of $`\mathsf{B}^2`$ stay at 24.<sup>[computed](../code/calc/moulin/block.py)</sup> With one triple the norm is 5.54, and the constants below fail.

## 3. The engine

In a block **L1** reads: at most 656 ciphertexts and 728 pairs, no pair twice, and $`\lVert\mathsf{B}\rVert \le 4.2`$. Six constants change, in blocks only.

| | Other sessions | Block |
|-|-|-|
| $`\mathsf{ym}_1`$ | $`\mathsf{Chain}(21; 4\mathsf{a}_{21})`$ | $`\mathsf{Chain}(22; \lfloor 3\mathsf{a}_{22}/5\rfloor)`$, last weight 187,917,426,909,946,968 |
| $`\mathsf{pb}_1`$ | $`17 \cdot 2^{127}`$ | $`2^{133}`$ |
| bits of $`\mathsf{pr}_1`$ | 67 | 68 |
| $`\mathsf{pm}`$ | $`\mathsf{Chain}(45)`$ | $`\mathsf{Chain}(45; 2\mathsf{a}_{45})`$ |
| $`\mathsf{lg}`$ | $`\mathsf{Chain}(51)`$ | $`\mathsf{Chain}(51; 3\mathsf{a}_{51})`$ |
| $`\mathsf{m}_L`$ | $`15 \cdot 2^{134}`$ | $`9 \cdot 2^{136}`$ |

**Table 3.** Each condition of the engine's proof that reads these constants, the caps or the norm holds in the form that [the proof file](../proofs/block-sessions.md#3-the-engines-lemmas-for-a-block) restates, with $`2^{26}`$ normals in a centre for $`2^{24}`$ and a loss of $`2^{-73.8}`$ a run for $`2^{-75.78}`$.<sup>[computed](../code/calc/moulin/block.py)</sup> Some hold by little: 0.03 bit for the precision on $`\mathsf{ym}_1`$, 0.06 bit for the samplers' losses, 0.11 bit for the lanes and 0.14 bit for $`\mathsf{m}_L`$. A longer layout therefore needs a new fit. [Lean](../lean/Block/Engine/Statement.lean) proves the engine's theorem at these constants, in the model and with the limits that the proof file names; its model has no bits of $`\mathsf{pr}_1`$ and no products by carries. The three projections take 3,616 bytes.

Names and numbers of streams are those of the engine. The reference string runs to $`\mathsf{A}_{651}`$, and its first elements are those of other sessions. Draws are numbered by ciphertext or pair, up to $`4 \cdot 724 + 3`$, and dithers up to $`4 \cdot 475 + 3`$.

Sums in the final check grow with the layout. A lift of a linking claim adds up to $`2^{23.4}`$ products of residues (652 phases of 16,384 coefficients), a lane adds 725 products with digits and, at digit 0, 652 with weights modulo $`P`$, and on a false sum the squared lengths of E2 pass the engine's $`2^{156}`$ and stay below $`2^{158}`$.<sup>[computed](../code/calc/moulin/modules_bytes.py)</sup> An implementation must form them exactly for all ciphertexts that a reply can hold.

## 4. Duties of the caller

Those of unaided Moulin hold, with three changes.

1. Supply 64 fresh bytes for each block. A source that repeats is borne only beside a second honest signer whose source does not, as in unaided Moulin, and only if key sessions never take the constants of a block.<sup>[proof](../proofs/block-sessions-lifts.md#4-copies-restarts-and-repeated-sources)</sup> Keys of another set keep this claim only if sessions of one set and kind never take both lists of constants. So only a block takes the constants of section 3, and our code builds no other session on them.
2. Bound tightly the number of live blocks and the rate at which they start. A block needs no consent, and the coordinator alone can draw the party's second message, of 153 MB, and then drop the block. In the crate, at 2 signers, a block takes a party 1.1 GB of memory between rounds (1,067 MB), 1.5 GB at its peak (1,542 MB) and 52.5 MB once it is ready (52,507,075 bytes), beside 0.4 GB of tables (419 MB, and 4 MB of roots).<sup>measured: [block.rs](../code/experiments/party-heap/examples/block.rs), [block.txt](../code/experiments/party-heap/runs/block.txt), [memory.txt](../code/moulin/block/runs/memory.txt)</sup> It holds one-time secrets until its last attempt is spent.
3. Keep expanded matrices, the layout and the mixer in memory only, and look each up by all that forms it, so that a party's escrow matrix serves its own CRS seed only. Take none from a disk or from a snapshot. Only code on the party's machine may form them or have write access to them, and only if its corruption counts against each party that reads them. A false one can give the key away: a matrix of zeros gave the key, and so did a false layout, in both runs of each.<sup>measured: [block_engine_key.py](../code/calc/variants/block_engine_key.py), [block_rows_inputs.py](../code/calc/variants/block_rows_inputs.py)</sup>

The proof caps at $`2^{52}`$ the blocks of a key that open toss 1, over all signers and committees. Under later corruption or copies a block counts once for each list of commitments on which an honest signer opens. This is a count of the model. No party keeps it, since that many blocks would send $`2^{79}`$ bytes.

## 5. Sizes

| One party, MB | 2 of 3, set 5 | 17 of 25, set 5 | 67 of 100, set 6 |
|-|-|-|-|
| a block, sent | 244.89 | 249.35 | 252.33 |
| a block, received | 226.83 | 213.86 | 218.22 |
| blocks that end on an honest party's own check | 0.08% | 0.69% | 2.7% |
| attempts per signature | 1.723 | 1.762 | 1.982 |
| later signature, sent | 1.79 | 1.88 | 2.18 |

**Table 4.** MB is $`10^6`$ bytes, with one attempt per request. Only the last row counts blocks made again.<sup>computed: [block.py](../code/calc/moulin/block.py), [block_attempts.py](../code/calc/variants/block_attempts.py)</sup> The script takes the attempts per signature as inputs, from [the proof file](../proofs/block-sessions.md#7-what-it-costs). At 17 signers round 1 sends 153.3 MB and round 3 sends 71.3 MB. Batches of 32 attempts send 3.44 MB per signature there.

## 6. What the variant gives up

- The first signature waits for the whole block, which is 249 MB at 17 signers. A set of 17 signers must sign 74 messages before blocks do as well as batches of 32.<sup>[computed](../code/calc/variants/block_costs.py)</sup>
- Any one party, or the coordinator, can spoil a block at its last round without being identified. The key file of a resharing waits for a block that passes, so old shares live longer.
- An honest party's own checks end a block twice as often as they end a batch. At 128 signers they end 5% of blocks.<sup>[computed](../code/calc/moulin/block.py)</sup>
- A key of set 5 cannot grow beyond 40 signers. A committee that may grow must take set 6 from the start. For 2 signers this costs 1.890 attempts per signature in place of 1.723, and for 17 signers it costs 1.895 in place of 1.762.<sup>[computed](../code/calc/variants/block_attempts.py)</sup>

- The bound for the whole protocol is [a paper proof](../proofs/block-sessions.md#6-the-bound). The signing layer rests on the theorem for signs on lines and its cap of $`2^{60}`$ attempts. [Lean](../lean/Block/Main.lean) proves it over ideal preprocessing and channels and a trusted coin for each row of Table 1, and joins it to the engine, on programs and layouts written from this file and the engine's specification, checked against the numbers of ciphertexts and pairs in section 2 and the counts of Table 2. The joins have one key, from one try of key generation past the engine's final check, committees fixed in advance, static corruption below the threshold of each, no key file and no products by carries. [The first](../lean/Block/Joined/Main.lean) has ideal channels, tosses, reference string and pads, classical queries and one attempt per request, and also holds for [lists of attempts](../lean/Block/Requests/Joined/Main.lean), [quantum queries](../lean/Block/Plain/Quantum/Main.lean) and [late approval](../lean/Block/Refused/Late/Main.lean), each separately. [The second](../lean/Block/Active/Free/Main.lean) has real messages and exchanged pair keys, with classical queries and one attempt per request, behind a screen that refuses messages under a pair key not yet made, and with digests that are not those of this file.
- The lopsided key, the narrow dithers, three online rounds and the layer that identifies cheaters are not carried over to blocks. Neither are the Lean theorems on the sampler of wide masks beyond [the ideal signer](../lean/Block/Signer/Statement/Masks.lean) and on strong unforgeability. In the bound [over ideal preprocessing](../lean/Block/Main.lean) and in [the first join](../lean/Block/Joined/Main.lean), beside $`T - 1`$ corrupt parties, one command to move the key to a committee whose corrupt parties reach its own threshold ends the count of forgeries under this key, even if the command is refused. Further theorems [for the former](../lean/Block/Refused/Main.lean) and [for the latter](../lean/Block/Refused/Joined/Main.lean), and the linked theorems on lists of attempts, quantum queries, late approval and real messages, count forgeries whatever commands to move the key were given and refused, on a premise that no party can test: no honest holder deals toward a committee whose corrupt parties reach its threshold, and no honest party runs another session on one. Under late approval no step models the consent; the sending of the last round stands for it. The strong form, whole key files and the lifts to adaptive corruption, quantum queries, copies and second committees are [proved on paper](../proofs/block-sessions-lifts.md), and that file names the two steps that Lean checks. Under copies the claims on true shares behind a key file fail. The other claims on key files under copies, and copies beside second committees, stay open.

[Test vectors](../code/moulin/block/vectors/README.md) pin the layout, the two maps and whole runs.
