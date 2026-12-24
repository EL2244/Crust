# Yedoma in two rounds

Yedoma in two rounds is a variant of [Yedoma](yedoma.md). Once the challenge is known, each party sends one message, and these messages settle the standard's rejection tests. After the message arrives, a signature is done in two rounds, unless its block of attempts fails or its hint count ends up on a slow path. The security argument, given here as a sketch, does not program the hash. We build on Yedoma and on the sketch of [two rounds with the stock tests](stock-two-rounds.md), referred to below as the stock-test sketch.

## Background

[Yedoma](yedoma.md) is a threshold signer, and its signatures are FIPS 204 signatures in every respect. Its parties hold secret shares of the key and the nonce and run the very rejection tests of the standard on those shares in MPC, so that the verdict is all that becomes known. Because signing is the standard's algorithm, the proof is a black-box reduction to an unmodified FIPS 204 signer that does not program the hash. Yedoma is slow in rounds. After the message arrives, its parties exchange many messages before a signature comes out.

Consider signers that call the hash as a random oracle, and an adversary that may corrupt the coordinator and one of two or more signers. In that setting there is [no black-box reduction that leaves the hash alone](../../proofs/lower-bounds/reductions.md#one-round) for signing in one round after the message, unless strong unforgeability fails. A proof of that kind needs a minimum of two rounds. A design that garbles the hash itself [escapes this bound](garbled-hash.md), but it needs a dealt key, and its argument is a sketch. Yedoma in two rounds attains this minimum when its first block signs without the slow path.

## Overview

In round 1 the high bits $`\mathbf{w}_1`$ of the commitment become public, and the challenge $`c`$ is computed from them. Round 2 is the last message. Every test must be decided from the one message that each party sends in it, and no interaction follows.

This is why round 2 carries, in encrypted form, everything that depends on a verdict, and why the coordinator decides the tests alone, by garbling. A garbler encodes a small function as tables of encrypted rows. An evaluator that has a label for each input (a string encoding the input's value while keeping it hidden) can decrypt exactly one row of each table, and the output is all it learns. In this design the outputs are keys. After a pass the evaluator holds a key that unlocks the next tests and, after the last test, the response. After a refusal the key it holds unlocks the next attempt instead. An attempt pairs one nonce with one challenge.

An attempt has about a one-in-five chance of passing. A run handles a whole block of attempts together for that reason, and round 2 carries labels for every attempt in the block. If every attempt in a block refuses, another round is needed.

## Setting

The parties are Yedoma's. The adversary may statically corrupt up to $`f \le 12`$ of the key's holders, and it controls the network. Before any message arrives, all $`M \ge 2f + 1`$ holders run preprocessing, a long computation on shares that prepares the nonces, the masks and all the tables described below. The holders generate the key itself jointly, on seeds. When a message has arrived, a fixed set of $`2f + 1`$ or more holders is online, $`f + 1`$ of them approve, and a coordinator gathers their messages. Garbling falls to $`f + 1`$ distinct holders, fixed in advance and never by the request, since otherwise a refused response can open. Only seeds and the key are stored on disk. Attempts and garbled material live in memory and are dropped at a restart, since two responses on one nonce give the key. The verifier runs unmodified ML-DSA-65 under one long-term key.

## A single rejection test from one message

A coefficient is refused when, after the key's shift, it ends up within 196 of an end of its range. The shift itself is never larger than 196. Together the two bounds confine failure to coefficients within $`2 \cdot 196 = 392`$ of an end. In preprocessing these coefficients are placed in slots, enough of them that an attempt which would pass almost never overflows them. A slot records the distance $`d`$ of its coefficient from the end without revealing which coefficient it is. The slots form three stages, two short ones and then a long one. All verdicts of a stage come out together, and no stage is opened unless all slots of the stage before it have passed.

The shift $`e`$ is a coefficient of $`c\mathbf{s}_1`$ or $`c\mathbf{s}_2`$, taken at the slot's secret position. To that end, preprocessing has rotated a copy of the key to that position, as in the stock-test sketch. After $`c`$ is made public, $`e`$ is linear in the shares, and each party computes its share of it locally.

A slot refuses if $`d \pm e \le 196`$, where the end decides the sign. We work with $`x = d \pm e + 265`$ modulo $`1001 = 7 \cdot 11 \cdot 13`$, for which the test reads $`x \lt 462`$. Its digits in the mixed radix 7, 11, 13 are given by $`x = x_1 + 7x_2 + 77x_3`$. As $`462 = 6 \cdot 77`$, the two lower digits have no effect on the outcome, and the slot refuses if $`x_3 \lt 6`$. The small radixes keep the tables below to 7, 11 or 13 rows each.

The value $`x`$ depends on the key and must be kept from the coordinator. In round 2 the parties open a masked form of it, $`v = x + \zeta`$, where the mask $`\zeta`$ is chosen at random in preprocessing and no one knows it. They also open the labels $`K + v\Delta`$ of $`v`$ modulo 7, 11 and 13, one set of them for each garbler. Each garbler knows its $`K`$ and $`\Delta`$, and these are secret-shared among all parties. Each label needs one product of two shared values, and this lets each party compute its part locally. The coordinator obtains the label of $`v`$ and no label of any other value.

The verdict comes from a digit-by-digit subtraction of the mask from $`v`$, with borrows. In an example with $`x = 300`$ and $`\zeta = 800`$, the mask has digits 2, 4 and 10, counting from the lowest, and $`v = 99`$ has digits 1, 3 and 1. A borrow arises at the lowest digit, because $`1 \lt 2`$, and another at the middle digit, because $`3 \lt 4`$. At the top digit the subtraction is $`1 - 10 - 1 = 3`$ modulo 13, which is the top digit of $`x`$. That value is below 6, and accordingly the slot refuses. The verdict is the only thing that may be revealed, and the borrows may never be.

Once garbled, the subtraction works on one table for each digit of $`v`$, with a row for each value that digit can take. Preprocessing builds these tables from the digits of the mask. Each garbler encrypts each row under a key of its own. Each garbler has also contributed small conversion tables, which take its three labels on the residues of $`v`$ to its keys for the three digits of $`v`$. These keys let the coordinator decrypt exactly one row in each of the three tables. Still missing is the way a row passes its borrow on to the table above.

## Rows under one joint key

In its usual form, multiparty garbling gives a row as many keys as there are garblers, with each garbler encrypting all of them, and the cost grows with the square of $`f`$. In this scheme the rows carry the borrow upward by sums of masked strings, with no hash at all.

The strings are bit strings, added by XOR. Of two secret strings, $`\mathsf{N}`$ and $`\mathsf{N} + \Lambda`$, a row must reveal one, and the table above learns the borrow from which one appears. Which one appears depends on the borrow $`b`$ arriving from below and on a secret bit $`\mathsf{A}`$ of the row that records whether $`b`$ changes the result. In symbols, the row has to reveal $`\mathsf{N} + \mathsf{A}b\Lambda`$. (Terms without $`b`$ are absorbed into $`\mathsf{N}`$.)

For this string to come out with $`\mathsf{A}`$ and $`b`$ kept secret, preprocessing chooses random strings $`\mathsf{R}`$ and $`\mathsf{U}`$ and a random bit $`\mathsf{s}`$. Two masked vectors, $`\mathsf{X}`$ and $`\mathsf{W}`$, are stored in the row. The table below reveals not $`b`$ but the masked borrow $`\hat{b}`$, together with one more vector $`\mathsf{Y}`$:

```math
\mathsf{X} = \mathsf{A}\Lambda + \mathsf{R}, \qquad \mathsf{W} = \mathsf{N} + \mathsf{s}\mathsf{X} + \mathsf{U}, \qquad \hat{b} = b + \mathsf{s}, \qquad \mathsf{Y} = \mathsf{U} + b\mathsf{R} .
```

The coordinator evaluates $`\hat{b}\mathsf{X} + \mathsf{W} + \mathsf{Y}`$, which equals $`\mathsf{N} + \mathsf{A}b\Lambda`$. It learns nothing beyond this: once that result is known, $`\mathsf{X}`$, $`\hat{b}`$ and $`\mathsf{Y}`$ are uniform, and $`\mathsf{W}`$ is fixed by them. The pair $`(\hat{b}, \mathsf{Y})`$ is also one of two strings, with the borrow deciding which, and the table below reveals it by the construction just given. No borrow enters the lowest table, whose rows each hold one vector. In total a slot uses $`2 \cdot 13 + 2 \cdot 11 + 7 = 55`$ vectors of 32 bytes, a count that does not change with $`f`$.

The rows of the top table reveal keys for the verdict. A stage has a pass key and a refusal key, and no one knows either. A slot that refuses reveals the refusal key. A slot that passes reveals only a share of the pass key, leaving that key incomplete unless all slots of the stage pass. As no party can encrypt under a key unknown to it, an AES circuit in preprocessing stretches each such key into a pad over one key for each garbler, and the garblers' keys open a key for each party.

## Reuse of garbled material

The masks, labels, rows and stretched keys prepared for a stage, or for the hint count of the next section, are unaffected by any nonce. The keys tie it all into a chain. A stage is encrypted under the pass key of the preceding stage, and an attempt under the refusal keys of the preceding attempts. Most attempts get no further than their first stage, all of whose coefficients belong to $`\mathbf{w}`$. As a result, most of this material is never opened, and material that remains closed may be used again. Before freeing material used in round 2, a party must be shown pass or refusal keys proving that the material stayed closed, and it erases the rest. Opening material twice exposes two labels $`K + v\Delta`$ and $`K + v'\Delta`$, from which a garbler's $`\Delta`$ follows, and a refused response opens.

Also in round 2 are the high bits of the next block, encrypted under all of the current block's refusal keys. If the block's attempts all refuse, those keys unlock the next block's high bits, and these take over from that block's round 1. This is what limits a failed block to one round.

## Counting hints

Hints also go into an ML-DSA signature, one to each coefficient whose high bits the verifier would otherwise get wrong. Under FIPS 204, a response with over 55 hints is refused. Whether a coefficient needs a hint is a function of its secret low part and of the public $`c\mathbf{t}_0`$. The count may not differ from the one fixed by the signature, or it betrays the key.

We count an upper bound, as the stock-test sketch did. Preprocessing sets seven distances from each end of a coefficient's cell, and these distances are the edges. It also sorts the coefficients into classes, a coefficient's class being the pair of edges that enclose its low part. Once the challenge is known, a coefficient's active edge is the lowest edge above $`\lvert c\mathbf{t}_0\rvert`$, and if there is no edge above, the coefficient is counted unconditionally. Leaving the key's shift aside, the hint count is bounded above by the number of coefficients that fall inside their active edge or are counted unconditionally. That number is a sum, with public weights, of the classes' shared bits and of their products, so that each party finds its part locally.

Classes are assigned before the low part is moved by $`c\mathbf{s}_2`$, however, and that shift is bounded by 196. To allow for it, we count against a line lying 196 past each edge, and the active edge becomes the first edge whose line is above $`\lvert c\mathbf{t}_0\rvert`$. No shift can take a coefficient that lies inside its edge outside the line. One that lies 392 beyond the edge, or farther, ends outside the line. Uncertainty remains only for those in between, and they are assigned to a second, larger pool of slots. They are tested as the slots above are, and each adds one to the count if its edge is active and it ends inside the line.

With this change the signature fully determines the sum. It is garbled the way a slot is, and its label opens the response if the count does not exceed 55.

Being slightly too large, the bound refuses some attempts that pass. These go down a slow path: the masked low part is sent in round 2, and Yedoma's exact count comes in one further round, only rarely two. So the count refuses nothing that the standard would sign. In runs with no false report and no abort, and for typical keys, the signatures follow the standard's distribution up to a small distance, led by the chance that the slots overflow.

## Security

Round 2 is encrypted throughout under a key that opens only if the honest parties all hold identical, true high bits. This mirrors [Yedoma's form with fewer rounds](exact-fewer-rounds.md#locked-openings). With that lock in place, a false report of the high bits reveals nothing. If replies are honest, the coordinator is shown the slots' verdicts stage by stage, as far as the first stage that refuses. When an attempt passes, the masked low part, the count and the response are visible to it as well. The distribution of the verdicts does not depend on the key, and all the other values it sees are fixed by the signature. On these grounds, a simulator can run the honest code on garbled material it prepares, putting arbitrary values where the tested ones would be, and at no point does it program the hash.

In this sketch a forgery then reduces to one against the unmodified signer, with a statistical term added, which is a mean over the matrix $`\mathbf{A}`$, as well as the terms of Yedoma's preprocessing engine and of AES. Labels take a further hash as a random oracle, which the reduction to the signer never programs. The streams that AES expands from seeds contribute the largest term. Streams drawn from KMAC avoid it, but the computation becomes much heavier.

## Comparison and limits

Relative to Yedoma, Yedoma in two rounds cuts the rounds after the message to two, when no block fails and the slow path is not taken. The signature distribution is unchanged, and, as before, the argument does not program the hash.

Like this construction, the stock-test sketch signs in two rounds with the standard's tests, but the two differ on four points. First, the sketch releases a key only on a pass, and a separate key for each garbling party, whereas the tables here end in one joint key. Second, the sketch's tables are single-use, while unopened material is reused here. Third, seeds take the place of the sketch's pairwise keys. Fourth, the sketch counts hints more strictly than the standard and loses some passes, which the slow path here recovers.

This construction is costly. The hint count makes up the bulk of its bytes; each party receives a large volume of data; and heavy computation is needed. Having parties beyond $`2f + 1`$ lets one message hold several values ($`\kappa`$ among $`2f + \kappa`$ parties, [nine at 25 with eight corrupt](yedoma.md#cost)), which lowers the amount sent by each party in a larger group. When the hash may be programmed, hints can be counted publicly and most of this cost goes away; [Frazil](frazil.md) programs the hash and sends much less. For 25 parties, [six rounds with packed values](exact-fewer-rounds.md#packed-locked-openings) are also considerably cheaper.

These limits bear on deployment:

- **Cloning the memory of all honest online parties exposes the key,** as do any $`f + 1`$ holders. When round 1 comes from the $`f + 1`$ approvers and from no other party, one resettable party does harm. Colluding with $`f`$ corrupt parties, it reveals the high bits of an attempt on a given message and is afterwards reset. This leaves the attempt unspent at every honest party, still able to sign a message chosen after its high bits became known. Round 1 is consequently sent by every online party, with no separate round of approval preceding it. Once both rules are in place, a sketched argument shows that after the message a clone is harmless if some online party is honest and not cloned. On the old view the clone repeats its messages, and on a different view the lock on the high bits stays shut, because that party refuses spent attempts. The [limits on randomness](../../security/randomness-seeds.md#yedoma) that Yedoma sets apply here unchanged. During preprocessing or key generation, $`f`$ corrupt parties together with one cloned party, or with one whose salts repeat, also expose the key.
- **Each round is answered by a fixed set of parties.** A corrupt party can spoil a table or a label without being detected; no culprit is identified; and an abort after round 2 uses up a block along with its garbled material. Because no term is checked after the message, all honest code has to compute identically.
- **Two rounds is the least count.** A third or fourth round is added when a block fails or the slow path is taken.
- **By aborting, a coordinator can pick among outcomes,** so a signature's bytes are not usable as a seed.
- The model assumes static corruption and classical oracles.

## Credit

For labels and key chains we follow [two-round Moulin](../../proofs/moulin-two-rounds.md) and Frazil, both of which test one number and program the hash. The stock-test sketch supplies the slots, the rotated keys and the second pool, and [Yedoma's form with fewer rounds](exact-fewer-rounds.md) supplies the keys that open only on agreed high bits. [Ball, Malkin and Rosulek](../../references.md#bmr16) are the source of labels on residues and the mixed radix, and [Beaver, Micali and Rogaway](../../references.md#bmr90) of rows that all garblers encrypt. Encoding a product by masked vectors is taken from [Applebaum, Ishai and Kushilevitz, 2011](https://eprint.iacr.org/2012/255). Rows under a single joint key appear, under additional assumptions, in [Ben-Efraim, Lindell and Omri](../../references.md#belo17).

Toward the same goal, [TALUS](../../references.md#talus) signs in two rounds under a capped key, and [THED](../../references.md#thed) needs 2.3 rounds on average, by [our count](../../benchmarks/published.md#thed), at ML-DSA-44, using FHE and secure against passive parties. According to their authors, [Beskar](../../references.md#beskar) uses three rounds per attempt and [Quorus 2.0](../../references.md#quorus-2) four.

Related: [Yedoma](yedoma.md) · [Two rounds with the stock tests](stock-two-rounds.md) · [Frazil](frazil.md)
