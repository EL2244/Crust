# Moulin on a quorum: specification

This file specifies Moulin on a quorum, which is threshold signing for ML-DSA-65 and ML-DSA-87 with an honest majority. Its intended readers are implementers and operators. Key generation, batches and resharing follow [majority Moulin](moulin-majority.md) and its [packed batch](moulin-packed.md) under the [sealed layer](../terms.md#sealed-layer), as amended here, and cannot proceed without all of their parties. The online phase is different. Any quorum of a batch's holders that contains enough approvers (at least $`T`$ holders approving the request) runs it. A [poll](#74-the-coordinator) (of the calling programs) comes first, and when all parties answer correctly, three rounds follow. Chained Moulin, a simpler form in which all signers answer, is in section 11. Section 12 lists the duties that the theorems presuppose. The distributions, constants and public signing algorithms are found in [the lighter layer](moulin-lighter-layer.md). The design rationale is set out in [the page](../ideas/test-hidden/moulin-quorum.md), and the claims are stated in [the proof file](../proofs/moulin-quorum.md).

Notation and step names are as in majority Moulin. The byte appendix ([ML-DSA-65](../machine/quorum-65/moulin/SPEC.md), [ML-DSA-87](../machine/quorum-65/moulin/SPEC.md#11-values-at-ml-dsa-87)) defines labels, encodings, counts and the ordering of values, and writes out each call in full. For bytes and for the steps of a call, the appendix prevails over this file, and [the Lean text](#14-model-code-and-this-file) prevails over the appendix. An entry of the program that is never called is described in section 8, and section 12 specifies which duties are binding. Moulin on a quorum and majority Moulin have no bytes in common: no key, secret or stored share of one serves the other. All figures are for ML-DSA-65, and section 13 covers the other parameter sets.

## 1. Setting

A committee has $`N`$ parties with indices $`1, \dots, N`$ (the code counts from 0), a degree $`f`$, a threshold $`T`$ of approvals and an *overlap* $`n_\cap`$, the number of parties that any two quorums must share. Put $`N_0 = \max(T, 2f + 1)`$. The sizes satisfy

```math
1 \le f \lt T, \qquad N_0 \le N \le 128, \qquad f \lt n_\cap \le N_0 .
```

The degree is free, as in [helped Moulin](moulin-helped.md#1-sets). At most $`f`$ parties are corrupt, besides the [coordinator](../terms.md#coordinator), which relays messages and assembles the signature. Each party has an ML-KEM key, of ML-KEM-768 at ML-DSA-65 and of ML-KEM-1024 at ML-DSA-87. A *run* is a key generation, a batch or a resharing, and a *key run* is the first or the last.

A batch runs on a set $`S`$ of $`m`$ parties. Its *holders* $`W`$ are the $`m_W \ge N_0`$ parties of $`S`$ of least index, and keep its outputs. The other parties of $`S`$ are *helpers*, as in the packed batch. A request needs a *quorum* of

```math
n_{\mathrm{q}} = \max\bigl(N_0, \lceil (m_W + n_\cap)/2 \rceil\bigr)
```

holders, $`T`$ of which approve. Two quorums share at least $`2n_{\mathrm{q}} - m_W \ge n_\cap`$ holders. A party forms $`n_{\mathrm{q}}`$ from its stored share and the task of the batch, never from a request. At 17 of 25 with $`f = 8`$ and 25 holders, the overlaps 17, 13 and 9 give quorums of 21, 19 and 17.

| Symbol | Meaning |
|-|-|
| $`P`$ | the prime $`1944q + 1`$ of 34 bits |
| $`\mathbb{E}`$, $`\mathbb{E}_q`$ | the fields of the check, $`\mathbb{F}_P[Z]/(Z^{12} - 17)`$ and $`\mathbb{F}_q[Z]/(Z^{32} - 5)`$ |
| $`\mathbb{E}'`$, $`\mathbb{E}'_q`$ | the same with degrees 16 and 32, for resharing |
| $`\mathcal{D}`$, $`L_i`$ | the first $`2f + 1`$ parties of $`W`$ (of $`S`$ in key generation, all of $`S`$ in a resharing), and the Lagrange weight at 0 of party $`i`$ within $`\mathcal{D}`$, 0 outside |
| $`\mathsf{Hash}`$, $`\mathsf{XOF}`$, $`\mathsf{PRF}`$ | cSHAKE256 under one customization string for the parameter set, on a label of one byte, a block number, the key if there is one, and the input; each use has a label of its own, but for a few labels whose inputs tell the uses apart |
| $`H`$ | SHAKE256, for $`\mathit{tr}`$, $`\mu`$ and $`\tilde{c}`$, and also for late shifts, the streams under one-time keys (inputs of 52 bytes) and the hash of a description (first byte 255) |

A field element is a digit: 64 bytes of a stream, read as a fraction of $`2^{512}`$, give 8 digits in base $`P`$ or 16 in base $`q`$, with no rejection. ExpandA reads 1,008 bytes of each stream, SampleInBall 256 and ML-KEM's sampler 840, and places that are not filled stay 0.

The *description* of a committee is its *head* (an order number of 8 bytes, $`T`$, $`f`$, $`N`$, $`n_\cap`$) and the $`N`$ encapsulation keys. A party's *secret* is its decapsulation key and its [hedge](moulin-majority.md), the long-term secret through which each draw from the random source passes, both from 128 fresh bytes. A *stored share* has a public part (the name of the sharing, $`\mathsf{pk}`$, $`\mathbf{t}`$, the head, the index) and a secret part ($`[\mathbf{s}]`$ and coefficients 0 to 127 of $`[\Gamma]`$ modulo $`P`$, $`[\mathbf{s}_1]`$ modulo $`q`$, and a pairwise key of 64 bytes for each other party). Stored shares of different names may stand side by side.

## 2. Calls and stores

A party is a program with no input or output of its own, run by a *calling program*. A *process* is one run at one party. It lives in a *store*, two arrays in memory, one public and one secret. A call reads the store, a request and what the caller adds, brings the store up to date, and then gives one reply. Source bytes, period and hedge are those of the sealed layer, and D1 to D13 are the duties of section 12.

| Call | Does | The caller adds |
|-|-|-|
| `make` | forms ML-KEM key and hedge | 128 fresh bytes |
| `keygen`, `batch`, `leave`, `join` | start a process, and send round 1 of a key generation, a batch, or a resharing at an old or a new party | own keys, 64 source bytes, period; for `keygen` and `join` index and descriptions, for `batch` the stored share, for `leave` the stored share and the new description |
| `first`, `step` | take the reply to round 1, and each later reply of a run | |
| `close`, `handed` | disclose on $`\mathsf{End}`$; judge handed tags | |
| `begin`, `assist` | take a request, as an approver or not | $`M'`$ |
| `phase`, `free` | later steps of an online phase | |
| `hear` | one step of a dispute, with no process and no store; never called (section 8) | the stored share |

- A start takes a store of zeros. It refuses if the first public byte is not 0,<sup>[Lean](../machine/quorum-65/lean/Moulin/Refuses.lean "Threshold.Moulin.refuses")</sup> and the rest is duty D4. An answered start sets this byte, and no call clears it.
- A call *changes nothing* if it writes no value that a later call reads. It then has an empty reply, unless its step names one. A refused start is such a call.
- A process *ends* with a failed test of a run (except as sections 3, 4 and 6 say), a false key in `free`, a report, a last message, a disclosure or handed tags. The secret array is wiped, all its phases stop, and later calls change nothing.
- Each reply of a run is taken once and in order, and no call lowers the round.
- The public array, and the values that a call reveals, hold only public inputs, what follows from them alone, revealed verdicts and finished messages. Shares, keys, seeds, expected tags and their sums, kept verdicts and texts before their encryption are secret.
- The call is the approval: `keygen`, `leave`, `join` and `begin` follow one (D2, D8). The program keeps no approvals, key files or marks on stored shares, and reads no clock and no disk.

## 3. Messages of a run

**Task and Admit.** The task holds the kind of run, the number $`K`$ of nonces, the packing factor $`\kappa`$ and $`m_W`$ (all 0 in key runs), both order numbers (equal but in a resharing), $`S`$, then the name of the sharing, $`\rho`$ and $`\mathbf{t}`$ (not in key generation), and in a key run the hash of the description that receives the shares. The old description of a resharing is in no hash of the run. Every party of the run, helpers too, refuses unless these tests pass, and takes sizes, index and encapsulation keys from its stored share and the descriptions, never from the request. A batch takes $`\rho`$ and $`\mathbf{t}`$ from the stored share too.

1. All lengths are exact, each head that the call reads is in the range of section 1, and the store has room for the task.
2. *Key generation.* $`S`$ holds all $`N`$ parties, and the index is in range.
3. *Batch and resharing.* $`S`$ rises strictly, lies in the old committee and has $`m \ge N_0`$ parties, for the $`N_0`$ of that committee. A batch and an old party test that $`S`$ holds the own index and that the name is that of the stored share.
4. *Batch.* $`K = 32`$, $`\kappa \ge 1`$, $`2(f + \kappa - 1) + 1 \le m`$ and $`N_0 \le m_W \le m`$.
5. *Resharing.* The new order number is above the old one. An old party tests the key against its stored share, a new one that its index is in range and that $`\mathsf{pk}`$ encodes $`\rho`$ and the high part of $`\mathbf{t}`$.
6. Each key to which the party encapsulates passes the check of FIPS 203, section 7.2, and its vector $`\hat{\mathbf{t}}`$ is not 0.

The program does not test that keys are distinct, that the own key stands at the own index, or that a stored share is whole (D2, D3). As in [majority Moulin](moulin-majority.md#2-messages-keys-and-tests), test 6 refuses a key with $`\hat{\mathbf{t}} = 0`$, as in a line that was left blank.<sup>[Lean](../machine/quorum-65/lean/Moulin/Blank.lean "Threshold.Moulin.blank_refused")</sup> It reads only the keys to which the party encapsulates, so none in a batch. The calling program refuses a description with a [blank](definitions.md#blank-keys) key, in a wider sense and at any line, before any call (D2). A line counts among the $`f`$ if anyone else can read under its key, which no test finds in general. A new party takes name, $`\mathsf{pk}`$ and $`\mathbf{t}`$ from the request, and only D2 guards them.

**Round 1.** The party makes one draw, $`\mathsf{PRF}(\text{hedge}, \text{kind}, \text{role}, \text{period}, \text{source bytes})`$, and derives its nonce and the secret $`\mathsf{sv}`$ as in item 1 of [the sealed layer](moulin-majority.md#15-the-sealed-layer). In key generation each party encapsulates to each other one. In a resharing each new party does so to all others, and each old party to the new ones. The coins are $`\mathsf{PRF}(\mathsf{sv}, i, j, \text{key of } j, \text{task})`$. The message is the nonce and the ciphertexts. The reply holds all nonces, the ciphertexts for $`i`$, and a list with a hash, for each party, of the ciphertexts that it receives. A false length, own nonce or own hash ends the process.

Then $`\mathsf{rid} = \mathsf{Hash}(\text{task}, \text{nonces})`$, and $`\mathsf{th}`$ starts at a hash of $`\mathsf{rid}`$, the nonces and the list. A pairwise key is formed as in majority Moulin from both secrets and both ciphertexts, with the order number as context in key generation and the hash of the task in a resharing. All other pairwise keys come from the stored share. Run keys join all pairs in a batch, and pairs with an end in $`\mathcal{D}`$ in a key run. In a batch each party of $`\mathcal{D}`$ derives 40 dither seeds from $`\mathsf{sv}`$ and this $`\mathsf{th}`$.

**Round 2** is clear. It holds the deal and, in a batch, hashes of 192 bytes of the party's seeds and run keys. Its reply, like each later one, has the list of hashes of item 2 of the sealed layer, and it has no sum of tags.

**Rounds from 3 on** are sealed, in every run, by item 3 of the sealed layer, with view tags, sums and zero bytes of 64 bytes. No setting turns the layer off. The parties of a round are all those of the run, only $`W`$ after round 18 of a batch, and only the new ones in round 7 of a resharing. Each sends in each round, also an empty text. A last message (round 18 of a helper, round 6 of an old party) carries a hash of each expected tag, on $`\mathsf{th}`$ and both indices, as in item 5.

**Tests on a later reply.** A reply of false form changes nothing. Otherwise the party tests its own entry in the list of hashes, the sum of view tags, the audit's draw, Own, Auth, Fit and the tests of the round, and reveals one verdict after all of them: it goes on, or the process ends with an empty reply (at reply 20 of a batch as in Algorithm 2). In a batch, if Auth is the first test to fail, the reply is a complaint on the least false sender, and the process ends too. After a pass $`\mathsf{th}`$ takes the common part and the list. Echo tags have 32 bytes. In a run an echo counts only with valid tags from all its senders. At the parties OpenShort and OpenLong are majority Moulin's.

**Disclosure.** `close` is $`\mathsf{End}`$, in a batch alone, after the reply to round 1 and before the echo *committed* is formed. The party sends its seeds and run keys as in item 4 of the sealed layer, with 64 bytes for 48, and the process ends. `handed` takes the view tags of a round from 3 on, in a batch that is not ready, replies the first sender whose tag is not the expected one, or nothing, and ends the process. In any other run or state both change nothing.

**The commit point.** A party passes it when the reply to the echo *committed* has passed all tests. It erases $`\mathsf{sv}`$, run keys, seeds and working values once it has formed its next message, a step later than majority Moulin. Rule R stands, since `close` changes nothing once this echo is formed. No message before it reads a share of the key or a pad from a pairwise key. A resharing has no such echo, and Auth on *dealt* takes its place in the sentence before. Section 9 has its erasures.

## 4. Engine and batch check

Key runs use Deal, Reveal, Mul, Keep, Sign, Bit and Less of majority Moulin's section 3, and batches the deal, masks and openings of the packed form. On a mask candidate Less runs on 17 digits. These things change.

**Roots.** The reply to round 3 of key generation carries roots in place of the squares. Each party tests $`0 \lt \varrho \lt P/2`$, and else changes nothing, since $`\mathsf{th}`$ hashes the squares and binds no sign. In a packed batch two logged relations bind each root, so the coordinator picks its sign and no party tests it.

**Products of polynomials** modulo $`P`$ are read from 648 values, as [the layer](moulin-lighter-layer.md#41-a-block-of-32-nonces) says, and 325 of them serve an autocorrelation.

**The check by columns.** It is Algorithm 2 of majority Moulin, or the packed check, with $`M_1 = 972`$, $`\zeta = 17^{(P-1)/1944}`$ and another layout in the first fold. Relations keep their numbers. The appendix cuts them into *segments* of consecutive relations, padded with zero products to one count. Cut a segment that starts after relation $`\iota_0`$ into groups of $`M_1`$ relations. Group $`a`$ gives one column for each position of a product. Entry $`j \lt M_1`$ of the column is $`(\gamma_c^{\iota_0 + M_1 a + 1} x, y)`$ for this product of relation $`\iota_0 + M_1 a + j + 1`$, or $`(0, 0)`$ past the end, and is the value at $`\zeta^{2j}`$. Zero columns follow up to $`M_2`$, which section 13 gives. With $`\mathsf{H}`$ the sum of the products of the columns,

```math
[\mathsf{H}(\zeta^0)] = [\mathsf{z}] - \sum_{j=1}^{M_1 - 1} \gamma_c^{\,j}\, [\mathsf{H}(\zeta^{2j})] ,
```

so each relation is again weighed by the power of $`\gamma_c`$ of its number. In a batch the pairs for linear terms and mixed units fill the last column of the first part: the linear pair is entry 0, and pair $`i`$ of the last $`\mathsf{c}`$ is entry $`i + 1`$, its first factor divided by $`\gamma_c^{i+1}`$. Coins, masks, blinds, the second fold and the last echo are unchanged. Products in $`\mathbb{E}`$ are products of the field, never by coefficient.

Runs keep the rules of [majority Moulin's section 12](moulin-majority.md#12-rules-that-no-test-enforces) on steps and values: each stream value, mask, blind, seed and coin serves once, a coin is listed only in its round, each party derives the audit's draw itself, nothing is drawn or read from disk after round 1, dealt values are trusted only after a test, all compute alike, and steps on secrets take time and memory paths that do not depend on them. Section 12 here replaces its rules for operators and callers.

## 5. Key generation

All $`N`$ parties take part. Distribution, key test and OpenKey are those of [section 3 of the layer](moulin-lighter-layer.md#3-the-key).

**Algorithm 1 (28 rounds).**

1. *Rounds 1 to 3.* Pairwise keys, deal, echo *dealt*, and the squares for 18,728 bits: 7,800 pairs and 92 mask candidates of 34 bits.
2. *Round 4.* Reveal the product of each pair. Each must be a bit, and at least 5,632 must be 0. The first 5,632 such pairs, in order, give the digits of the key.
3. *Rounds 5 and 6.* Keep $`\mathbf{s}`$. Form $`\Gamma`$ under output masks, and $`\Gamma'`$ and the squares of the key test under working masks.
4. *Rounds 4 to 10,* beside these. Test the candidates. Each revealed bit must be a bit, and at least 73 candidates must be good.
5. *Rounds 11 to 16.* Compare the 73 values of the key test with their caps, each under a good candidate of its own. The last round of Less forms the two sums of bits, less 36 and 35, under output masks.
6. *Rounds 17 to 23.* Check and commit point.
7. *Round 24.* Step 1 of OpenKey, with wide masks from $`\mathsf{sv}`$ and the current $`\mathsf{th}`$, weights $`L_i`$ on the shares and pads over $`S`$ from pairwise keys.
8. *Round 25.* Step 2, with OpenShort on $`\mathsf{sd}`$. The seals of this round and the next keep all shares shut unless all honest parties hold the same sums.
9. *Rounds 26 and 27.* Steps 3 to 5. OpenLong $`\bar{\mathbf{A}}\hat{\mathbf{s}}`$ modulo $`q`$, whose second round also opens the other values. Test that both sums are 1, and all 86 rows.
10. *Round 28.* The call returns the stored share, under the name $`\mathsf{th}`$, together with the echo *stored*. The caller writes the share before the echo leaves (D3). Once the reply to this echo has passed, and never from the stored share alone, the party *reports* the name and $`\mathsf{pk}`$.

A failed key generation starts again on new source bytes and new approvals. After round 27 stored shares may stand (D9).

## 6. A batch

A batch is the packed batch on the lighter layer, also at $`\kappa = 1`$, so that $`N_0`$ parties can run it. Then no offset is sent, and each full-degree mask is still formed and subtracted. A stream is read to the end of its count, and no dealt value or mask stays 0. The batch lives only in memory, and prepares three kinds of value apart.

- $`K = 32`$ *nonces,* from 40 rounding pairs, of which 8 are audited.
- 80 *kits.* A kit has two sides, one for each challenge of a nonce, and a side holds $`[E + r]`$ and 122 cell bits. Each side has one mask candidate, and a kit is *valid* if both are good.
- 24 *late coins* $`[\psi_p]`$, each ten uniform values modulo $`P`$.

| Round | All of $`S`$ send | Beside it |
|-|-|-|
| 1, 2 | nonces; corrections and offsets | hashes of seeds and run keys; first salt |
| 3 | squares | echo *dealt*; rounding messages; second salt |
| 4 | the factors of the nonce, and the bits of the kits | audit |
| 5, 6 | the mixed product, then the nonce; products for the kits | |
| 7 to 10 | products for the kits | in 7, $`\mathcal{D}`$ forms $`[u'] = \sum_i x_i \hat{s}_i^\ast`$, with no scale, as 648 values a nonce under output masks, and $`\mathbf{w}^{\rm pub}`$ stands in the common part |
| 11 | bits $`[r \lt P]`$, and the last products of the kits under unpacking masks | echo *held* |
| 12 to 17 | | check |
| 18 | echo *committed*, a helper's last message | |
| 19, 20 | | $`W`$ opens $`\tilde{\mathbf{s}}`$ and all commitments |

Echoes go from all of $`S`$ to $`W`$, and helpers make all tests but Auth on them. Rounding, salts and audit follow Algorithm 5 of majority Moulin, with the dither of the layer. Parties test no row of the audit.

**Algorithm 2 (rounds 19 and 20).** OpenLong among $`W`$ the vector $`\tilde{\mathbf{s}} = \mathbf{s} - \hat{\mathbf{s}}`$ modulo $`P`$ and, for each nonce $`a`$, $`\bar{\mathbf{A}}\hat{\mathbf{y}}_a`$ modulo $`q`$. On the last reply put $`\mathbf{w}_a = \bar{\mathbf{A}}\hat{\mathbf{y}}_a + \mathbf{w}^{\rm pub}_a`$, form $`[u_a] = [u'_a] + \sum_i [x_{a,i}]\tilde{s}_i^\ast`$, with $`[u'_a]`$ read back from its 648 values, and erase $`[\mathbf{x}]`$, $`[u']`$, $`[\hat{\mathbf{s}}]`$ and the second part of each $`[\hat{\mathbf{y}}_a]`$. The holder complains and ends, or replies nothing and is *ready*. Another failed test on this reply is kept as a secret verdict, which nothing lifts. It ends the process, with an empty reply, at the first request that passes the public tests.

**Items.** A phase spends items, and a nonce that it lists behind the one that signs can be *reclaimed* for a later phase (section 7.3). An *item* serves once. It is a nonce item $`(a, \mathsf{gen})`$, nonce $`a`$ after $`\mathsf{gen} \lt 32`$ reclaims, or a phase number $`p`$. Number $`p`$ owns the coin $`\psi_p`$ and the valid kits $`3p`$, $`3p + 1`$ and $`3p + 2`$, counted in rising order. No item is unused before the batch is ready. Then the unused ones are exactly $`(a, 0)`$ for $`a \lt 32`$ and the numbers below $`\min(24, \lfloor n_{\rm v}/3 \rfloor)`$, for $`n_{\rm v}`$ valid kits. Only a reclaim adds to them.

## 7. The online phase

A phase runs among the holders of a ready batch. Round 1 opens a late coin, which fixes the challenges. Round 2 opens the masked test values. In round 3 all responses leave under one-time keys, and the *verdict* of each nonce, 1 or $`-1`$ for the challenge that passes and 0 for none, selects the key that opens.

Write $`G`$ for the holders other than $`i`$, in rising order. The coordinator sends a *list*: a message $`M'`$, a set $`A`$ of holders asked to approve, a *named set* $`U`$ of holders that it expects to answer at once, one to three nonce items and one phase number $`p`$. The $`n`$ nonces $`a_0, \dots, a_{n-1}`$ are the *places* of a chain. Place $`j`$ has the two challenges $`g = 2j`$ and $`2j + 1`$, and takes the two sides of valid kit $`3p + j`$. A set $`Y`$ is *a quorum for $`A`$ at* $`i`$ if $`Y \cup \lbrace i \rbrace`$ holds $`n_{\mathrm{q}}`$ or more holders, $`T`$ or more of them in $`A`$.

### 7.1 Counted openings

A phase does not wait for all holders, so its two openings count tags. The common part of the reply has an entry for each holder of $`W`$, also for silent ones, and the private part a slot for the tag of each holder of $`G`$. Holder $`i`$ tests three things and reveals one verdict.

- At least $`2f`$ slots hold the valid tag of their sender, on the own transcript hash, the label and that sender's entry.
- Own.
- Fit at degree $`f`$ over all $`m_W`$ entries.

Together with its own entry, holder $`i`$ then has $`2f + 1`$ entries from their senders, $`f + 1`$ of them honest, so the polynomial is the true one. A failed test changes nothing and gives an empty reply, with no complaint, and the call can be repeated. Before the verdict, and in round 2 before all places have their challenges, three things hold: nothing is erased, no value is written that a later call reads, and no byte of the next message stands outside the secret array.

### 7.2 One-time keys

Each holder $`\ell`$ *owns* three keys for each place: one for each of its two responses, and one for its message on the next place. One at most opens, and none at a place behind the first verdict other than 0. Here $`\ell`$ and $`k`$ are parties, and all keys and pair values are vectors of ten elements modulo $`P`$, taken coordinate by coordinate. *Pair values* are read from the stream $`\mathsf{PRF}(k_{\ell k}, \mathsf{rid})`$, at positions of their own for each owner, phase number, place and use, so the two ends of a pair have separate ranges. The *peers* of an owner are all other holders. For owner $`\ell`$, peer $`k`$ and place $`j`$ there are four: $`\mathsf{a}_j^{\ell k}`$, $`\mathsf{z}_j^{\ell k}`$ and two more, whose sums over all peers are the owner's secrets $`\mathsf{ka}_j`$ and $`\mathsf{kz}_j`$.

The owner forms two *key polynomials*. The slope $`\mathsf{A}_j`$, of degree at most $`f`$, takes $`\mathsf{ka}_j`$ at 0 and $`\mathsf{a}_j^{\ell k}`$ at the first $`f`$ peers $`k`$. The offset $`\mathsf{Z}_j`$, of degree at most $`2f`$, takes $`\mathsf{kz}_j`$ at 0 and $`\mathsf{z}_j^{\ell k}`$ at the first $`2f`$ peers. Points are indices of parties, never positions in a list. The keys are

```math
K_j(o) = o\,\mathsf{ka}_j + \mathsf{kz}_0 + \dots + \mathsf{kz}_j , \qquad o \in \lbrace 1, -1, 0 \rbrace .
```

$`K_j(1)`$ and $`K_j(-1)`$ are the *accept keys* of challenges $`2j`$ and $`2j + 1`$, and $`K_j(0)`$ is the *reject key*. To encrypt under a key, put 64 zero bytes first and add blocks of $`H`$ on a byte for the use, the key and a counter of one byte. The first byte changes after 256 blocks, so that no block repeats.

Let $`x_j`$ be the share that holder $`i`$ has of the verdict at place $`j`$. Its *part* for this place lists, in this order:

1. $`x_j`$;
2. the *term* $`\mathsf{a}_j^{\ell i} x_j + \mathsf{z}_j^{\ell i}`$ for each owner $`\ell \in G`$;
3. the *own point* $`\mathsf{A}_j(i)\, x_j + \mathsf{Z}_j(i)`$ of its own polynomials;
4. the *corrections* $`\mathsf{A}_j(k) - \mathsf{a}_j^{ik}`$ for the peers after the first $`f`$, and $`\mathsf{Z}_j(k) - \mathsf{z}_j^{ik}`$ for those after the first $`2f`$.

Keys, pair values and polynomials are formed from $`\mathsf{rid}`$, $`p`$ and the pairwise keys in each call that needs them, and are never stored.

### 7.3 The holder

**Algorithm 3 (holder $`i`$).** A phase keeps a *turn*, 1 to 3. Each call of `phase` first tests, on public values and before any write, that number $`p`$ was begun and has not ended, that the turn is the one named below, and that lengths, ranges and encodings are exact. Otherwise it changes nothing. No call of `phase` ends a phase or a process.

0. **Fresh** (`begin` if $`i \in A`$, after the approval of D8, else `assist`). Require that the process is a ready holder; that the items rise strictly, name one to three distinct nonces and one phase number, and are all unused; that $`U`$ and $`A`$ hold only holders; that $`U`$ is a quorum for $`A`$ at $`i`$; that $`i \in A`$ for `begin` and $`i \notin A`$ for `assist`; and that $`M'`$ does not start with the byte 255. Otherwise change nothing. Then apply a kept verdict. Mark all items used, compute $`\mu`$ from $`M'`$ and the stored key, put $`\mathsf{th}_1 = \mathsf{Hash}(\mathsf{th}, \text{items}, U, A, M')`$ on the last $`\mathsf{th}`$ of the batch, and let $`\mathsf{th}_2`$ follow it on an empty common part.
1. *Round 1.* Send a view tag on $`\mathsf{th}_1`$, marked as one of a phase, for each holder of $`G`$. Then send the share of $`\psi_p`$, with echo tags on $`\mathsf{th}_2`$ for all of $`G`$, sealed under the *seal key*, the sum (XOR) of the view tags expected from $`U \setminus \lbrace i \rbrace`$. The turn is 1.
2. *Unseal* (turn 1, on request, changes nothing). Given a slot for each holder of $`G`$, let $`U'`$ be those whose slot holds the expected view tag. Reply $`U'`$ and, only if $`U'`$ is a quorum for the $`A`$ of this phase at $`i`$, the seal key.
3. *Round 2* (turn 1). Test the seal key in the reply and the counted opening of $`\psi_p`$, in one verdict, revealed before the picks run. For each place expand $`\psi_p`$ and $`j`$ by $`H`$ into the *late shift* $`\mathbf{d}_j`$, and run [PickTwo](moulin-lighter-layer.md#6-two-challenges) on $`\mu`$, $`\mathbf{w}_{a_j}`$ and $`\mathbf{d}_j`$, which gives $`c_{2j}`$ and $`c_{2j+1}`$. If one place has no pair, change nothing. Otherwise send in the clear the shares of the $`2n`$ [test values](moulin-lighter-layer.md#7-the-test-and-the-signature) $`v_g`$, each from $`c_g`$, $`[u_{a_j}]`$, $`[\Gamma]`$ and the $`[E + r]`$ of its side, with echo tags on $`\mathsf{th}_3 = \mathsf{Hash}(\mathsf{th}_2, \text{common})`$ under a label that lists the $`2n`$ challenges. The turn is 2.
4. *Round 3* (turn 2). Test the counted opening of the $`v_g`$. Let $`[B_g]`$ be the sum of the cells of side $`g`$ that $`v_g`$ admits, and $`x_j`$ the own share of the verdict $`[b_j] = [B_{2j}] - [B_{2j+1}]`$ (the layer's $`b_1 - b_2`$). Send part 0 in the clear, part $`j \ge 1`$ under $`K_{j-1}(0)`$, and for each challenge $`g`$ the share of the first part of $`[\hat{\mathbf{y}}_{a_j}]`$ plus $`c_g[\mathbf{s}_1]`$ modulo $`q`$ under its accept key: whole if the reply asks for it, else the first 64 bytes of this string, the encrypted zeros. Erase the coin and the kits of the $`n`$ places. The turn is 3.
5. *Check of terms* (turn 3, on request, changes nothing, reads no share). Given a place $`j \lt n`$ and for each peer $`k`$ a value $`x'_k`$ and a term, reply zeros if the term is $`\mathsf{a}_j^{ik} x'_k + \mathsf{z}_j^{ik}`$ in all ten coordinates, and else a *ticket*, a tag under $`k_{ik}`$ from $`i`$ to itself on $`\mathsf{rid}`$, $`k`$, $`p`$, $`j`$, $`x'_k`$ and the term. There is one verdict for each peer and none for a coordinate.
6. *Reclaim* (`free`, with $`p`$, a challenge $`g`$, a bit and a key, all of valid form, on a phase that was begun and has not ended). If $`g \ge 2n`$, end the phase at any turn and reclaim nothing. Otherwise, before turn 3 change nothing and test no key. At turn 3, if the key is the own accept key of $`g`$, reply the whole encrypted response of $`g`$ if the bit is set, turn unused, for each listed item $`(a, \mathsf{gen})`$ at a place after that of $`g`$, the item $`(a, \mathsf{gen} + 1)`$ if it is in range and was never used, and end the phase. A false key ends the process.

The end of a phase erases its coin, the kits of its places, and $`[u]`$ and $`[\hat{\mathbf{y}}]`$ of each listed nonce that is not reclaimed. The mark of the end outlasts the erasure. A phase number and the places up to that of $`g`$ never return. Phases interleave: each keeps its state apart, found by $`p`$, and none changes the transcript hash of the batch.

### 7.4 The coordinator

**Algorithm 4.** A *poll* of the calling programs finds $`A`$ and $`U`$ before round 1. It is a round, and no approval (D8).

1. Open message 1 of holder $`i`$ with the tags of $`U`$ for $`i`$, or with the seal key from unseal.
2. Decode the shares of each opening at degree $`f`$, if $`2f + 1`$ or more of the $`n'`$ entries that came agree, never fewer, and more than $`(n' + f)/2`$. Fill the common part with the values of the polynomials at all holders, and the slots with the tags of the senders of true entries. Ask $`f + 1`$ or more prompt holders for each whole response. If a place has no pair, go to step 5.
3. For $`j = 0, 1, \dots`$ decode the polynomial $`b_j(X)`$ from the open parts. For each owner $`\ell`$ the *release polynomial* $`\mathsf{F} = \mathsf{A}_j b_j + \mathsf{Z}_j`$ has degree at most $`2f`$. Its value is the own point at $`\ell`$, and at a peer with a true share $`x`$ the term, plus $`x`$ times the correction of $`\mathsf{A}_j`$, plus that of $`\mathsf{Z}_j`$. Then $`K_j(b_j)`$ is $`\mathsf{F}(0)`$ plus $`K_{j-1}(0)`$, or $`\mathsf{F}(0)`$ alone at $`j = 0`$. Take $`\mathsf{F}`$ through the first $`2f + 1`$ points, then by unique decoding, and test each candidate on the zero bytes of the one string under this key. If none passes, ask the owner for a check of terms, and interpolate on the own point and $`2f`$ terms that passed.
4. If $`b_j = 0`$, go on with the parts of place $`j + 1`$, or end the phase after the last place. At the first $`b_j \ne 0`$ open the responses of this challenge, interpolate at 0 from $`f + 1`$ of them, and run Assemble on the pick of this challenge and $`\mathbf{d}_j`$. Output the signature if the stock verifier accepts. If it refuses, fetch more responses by `free` with the bit set, and decode them as in step 2.
5. Send `free` to each holder that is not named, with its tested accept key of this challenge, or else with $`g = 6`$, bit 0 and ten zeros.

Three rounds serve if all of $`U`$ answer, no holder sends a false value and $`f + 1`$ whole responses came. Unseal, a check of terms, a repeated reply and a response fetched by `free` add a round each.

### 7.5 Rules that no test enforces

These rules add to [section 9 of the layer](moulin-lighter-layer.md#9-what-a-protocol-must-guarantee). The code enforces those that a call can enforce, and the rest are duties D1, D4 to D7 and D10. [The proof file](../proofs/moulin-quorum.md#9-attacks-outside-the-premises) gives the attacks that the rules prevent.

- **A pair value meets one share.** The three keys of a place lie on one line, so any two give the third. Terms on two different verdicts, or one fault in a value that $`v_g`$ or $`b_j`$ reads, can open both accept keys of a place at all holders. Two responses on one nonce give $`\mathbf{s}_1`$.
- **Keys that do not open stay secret for ever,** as do pair values and key polynomials, since all encrypted responses are public and a reclaimed nonce is encrypted again.
- **No honest share of the coin opens before the honest holders of a quorum have marked the items.** Message 1 opens only on the view tags of a quorum for $`A`$, by $`U`$ or by unseal. Two quorums meet in an honest holder that is not cloned (D6), and it takes an item once.
- **The 32 nonces of a batch are one block.** They are mixed together, and the rejection theorem takes all as unseen. If the batch meets the key at any honest party (from the commit point on) or a message, none may open, before or after, not even an unused one. Values of a disclosed batch never serve a phase.
- **Failed calls can be repeated without end.** All calls of this section compare all slots and bytes, take a time that depends on no secret, and reveal only verdict and reply, neither a count nor the test that failed.
- **All honest parties run one program.** A change of the prime, a field, a length, a count, an order, a position, the pick, a cap, the window, the quorum, a key or a key polynomial takes kind bytes that no build has used, in tasks and draws, new secrets and a new key. Two builds that differ only in the length of the zero bytes open a share on repeated source bytes.

## 8. Option: a dispute on a tag

A false tag or term leaves a pair of parties, one of which lies, and section 10 says what the coordinator does with pairs. No pairwise key is opened. This section describes an option that would open it, since its code, the entry `hear`, is part of the program and a move of the games. [Bell et al., 2022](https://eprint.iacr.org/2022/1461) (section 4.2) and [del Pino et al., 2025](https://eprint.iacr.org/2025/849) identify the lying end by opening the pairwise key after a signed mismatch. With tags alone, a dispute that opens the key can identify only a false accuser. The option is off: the calling program never calls `hear` (D5). Within the count of D6 for life, for classical queries and up to the bound of the theorem, *show*, the call in the table below that opens a key, answers no claim in an honest party's name.<sup>[Lean](../machine/shared/quorum/lean/Moulin/EndN.lean "Threshold.Moulin.heard")</sup> A key therefore opens only if its accuser is corrupt and already holds it, and it is public from then on. The forgery bounds hold with these calls allowed, and so also without them. The pairwise key, however, lasts as long as the sharing, whereas [majority Moulin never opens one](../ideas/test-hidden/moulin-majority-identify.md). Any of the following opens the key of two honest parties: one fault in *accuse* or *show*, one fault in *witness* together with $`f`$ cheaters, two builds that compute a value differently, or a false $`f`$ or $`N`$. With $`f`$ corrupt parties this gives the signing key (D7; [classes of key loss](../ideas/across/key-leaks.md#classes-of-key-loss)). The calls need no approval, so only the refusal at the parties removes this risk, and only if all honest parties of all committees of a key refuse.

A call of `hear` has no process, store, source bytes or approval, and changes nothing. It reads order number, $`f`$, $`N`$ and its index $`\mathsf{me}`$ from the own, whole stored share, and requires exact lengths, a head and all indices in range, and the name and index of this share. A failed test gives an empty reply. The slot of $`\mathsf{me}`$, among keys or notes, is never read. Calls can be repeated without end, so they compare in constant time, on one copy of claim and keys, and reveal only verdict and reply. The *fingerprint* of a pairwise key is a hash of a value derived from it and the name. A *note* from $`i`$ to $`j \ne i`$ is a tag under $`k_{ij}`$ on one index, in a context that hashes order number, name and the digest of the claim or row.

A *claim* names the sharing, an accuser $`i`$, an accused $`j`$, the fingerprint of their key, a kind of value with its public inputs, and a string $`\upsilon'`$. It says that $`\upsilon'`$ is not the value $`\upsilon`$ that $`k_{ij}`$ gives. The kinds are the hash of a view tag, an echo tag (never under the label of notes and tickets), the hash of a run key and a term. One routine forms $`\upsilon`$ from the claim and the key alone, with $`i`$ and $`j`$ from the claim. *Accuse* and *show* first test the whole form of the claim, and refuse alike. Both form the digest themselves, from all bytes of the claim.

| Call | Input | Tests, in one verdict | Reply |
|-|-|-|-|
| row | | | fingerprints of all own keys, and a note on $`\mathsf{me}`$ to each other party |
| accuse | claim; for a term, its ticket | $`i = \mathsf{me} \ne j`$; the ticket holds; $`\upsilon' \ne \upsilon`$; the fingerprint is that of $`k_{ij}`$ | a note on $`\mathsf{me}`$ to each other party |
| witness | $`i`$, $`j`$, digest, a note | $`i \ne \mathsf{me}`$, $`i \ne j`$ | if the note is that of $`i`$ on $`i`$: 1 and, if $`\mathsf{me} \ne j`$, a note on $`i`$ to $`j`$; else 0 |
| show | claim, a slot for each party | $`j = \mathsf{me} \ne i`$; slot $`i`$ holds the note of $`i`$ on $`i`$, or $`f + 1`$ slots outside $`\lbrace i, \mathsf{me} \rbrace`$ hold notes on $`i`$ from their parties; the fingerprint is that of $`k_{ij}`$; $`\upsilon' = \upsilon`$ | $`k_{ij}`$, in the clear |
| held | $`i`$, digest, slots | $`i \ne \mathsf{me}`$ | 1 if the slots pass as in show, else 0 |

No other value of a pairwise key is tested. A change in the form of a claim or in $`\upsilon`$ takes a new first byte of claims, above 5, and a new form of head. Notes, their context and fingerprints never change.

**The coordinator under the option.** [DisputeCoord](../machine/quorum-65/lean/Coordinator/DisputeCoord.lean) is the judge of one dispute, and proved code follows it. The parties keep a table of fingerprints. Where tables give no entry, unequal rows of two ends make a pair, counted as in section 10, or leave both out once $`2f + 1`$ tables came. The events that make a pair in section 10 lead to a claim, as do each tag of a shut message (`handed` is not used) and each tag of a reply that was answered empty. The coordinator calls *accuse* at $`i`$ and, on a full reply, *witness* at all others and then *show*, once, at a $`j`$ that has answered. It names $`i`$ on $`f + 1`$ answers 0, or on a key that meets the fingerprint with $`\upsilon' = \upsilon`$. If neither comes, $`j`$ is left out as late, and so is $`i`$ unless $`j`$ or $`2f`$ others answered 1. A party that complains and makes no claim is left out as late. The sender of a false tag or term is never named. Unless $`2f + 1`$ honest parties with this share answer in time, which is never certain at $`N \le 3f`$, a false claim can end with no name and the honest accused left out.

**Further duties under the option.** The naming would have to fix the option for the whole family. `hear` gets empty arrays and both parts of the stored share from the caller's record, on a copy of its own. *The table (D12).* After a key run the caller keeps, once for each name and for good, the rows of all $`N`$ parties, only if the own row is its own reply, *held* passes for each other row on a digest that the caller forms, and both ends of each pair agree. A table comes from these tests or the own backup alone. The test of D9 also asks for the table, so one party that withholds its row keeps it from passing. *The log.* Each *show* that gives a key is logged durably before the key leaves, and a party that has begun to erase answers no dispute. An accuser that opened a key at an honest party counts among the $`f`$, and operators count it on logs heard in person from $`f + 1`$ other parties of its committee that still hold the share. One whose log holds $`f + 1`$ accusers of one committee, or one known to be honest, tells the users, who cannot test a log. *Claims.* The coordinator gives a claim true names, indices and fingerprints ($`f + 1`$ equal tables, or equal rows of both ends), hears it once, one dispute at a time, and drops findings when an operator tells of a foreign table. [The rules beside the code](../machine/quorum-65/RULES.md#8-callers-that-call-hear) give these duties in full.

## 9. Resharing

A set $`S`$ of $`N_0`$ or more old parties moves the key to all $`N'`$ parties of a new committee by Algorithm 14 of majority Moulin, in seven rounds, sealed from round 3, with the fields $`\mathbb{E}'`$ and $`\mathbb{E}'_q`$ of section 1. The degrees $`f`$ and $`f'`$ come from the two heads. New party $`i`$ has the number $`128 + i`$ and the point $`i`$, and an operator in both committees runs two parties. D2 and D9 replace key file, key hash and rules 2 and 3 there. Stored shares carry no [MACs](moulin-helped.md#6-macs-on-stored-shares), so $`T`$ old parties do not suffice if $`T \le 2f`$. Run keys, $`\mathsf{sv}`$ and a dealer's parts go at the latest with the end of the process. The process of an old party ends with its message of round 6, and its stored share stays until D9 lets it go. A new party gets its stored share with the echo *stored*, keeps it beside earlier ones, and reports once the reply to this echo has passed.

## 10. The honest coordinator

No claim on the key depends on this section. Its findings convince the coordinator alone, and neither parties nor operators act on them. They hold under the following conditions:

- the coordinator is of the parties' build and computes without faults;
- corruption is static and queries are classical;
- one phase or batch runs at a time;
- the coordinator has the true public part of the stored share;
- the count of D6 is respected;
- D11 and G1 to G7 hold.

Names tolerate clones only in phases, on the hash chain of D11. A party is *named* if it is certainly corrupt (or its link key was read). It is *left out as late* if an answer is missing, which proves nothing. Both are *out*. Two functions define the rules: [PhaseCoord](../machine/quorum-65/lean/Coordinator/PhaseCoord.lean) gives the steps and findings of one phase, and [Ledger](../machine/quorum-65/lean/Coordinator/Ledger.lean) the tests that name in a batch. Proved code follows these functions, and they take precedence over the text below. [A longer text](../machine/quorum-65/moulin/COORDINATOR.md) adds a schedule of polls, deadlines and returns of late parties. No theorem covers that schedule.

**Ground rules.** A missing answer, or an empty one where bytes are due, is lateness and never more, and so is an answer off the expected hash chain, which is not judged. No bytes are due after reply 20 of a batch, a reply in a phase or `free` with bit 0. Another whole answer of false form names, where a sealed text is read only if its zero bytes come out. Tags of zeros name nobody, nor do more than $`f`$ false lengths in one round of a batch. Decoding names the senders off the polynomial, and only the shares of phases and of round 19 are decoded, on $`2f + 1`$ agreeing entries. A point off a release polynomial names nobody, and slots that the coordinator filled are never judged. A verdict outside $`\lbrace 1, -1, 0 \rbrace`$, or more than $`f`$ names in one committee, cancels all findings.

**Runs** need all their parties, and one that is silent before its last message ends the run. The rounds of key runs name nobody: an empty answer or a missing report may be a victim's. A batch takes all parties that answer and are not out, less a cover of the dispute pairs. The coordinator draws salts under a hedge, compares the hashes of run keys from both ends in round 2, and makes each public test before its reply leaves. A failed test up to round 17 leads to $`\mathsf{End}`$ and replay, as in Algorithm 10 of majority Moulin, except that the replay runs only if all disclosures came and none names, and names each party whose message differs in any round. A seed names at once only if it meets none of the sender's 40 hashes. The entries of round 20 are compared with the values of round 19.

**Phases.** One phase runs at a time on a batch, and begins only if a quorum that is not out answered the poll, $`T`$ of them approving. No call leaves out of turn. A reply goes again, with more tags, to a holder that answered empty. A holder that misses a deadline gets only the last `free`. Beside decoding, these name holder $`i`$:

- a seal key from unseal that does not open its message or, if $`U'`$ holds all of $`U \setminus \lbrace i \rbrace`$ and these tags came, differs from their sum;
- a false form inside an opened string, or a whole response that differs from the 64 bytes sent first;
- after a check of terms, an own point and the values at passed terms (Algorithm 4, step 3) that do not fit degree $`2f`$, or a key that fails on $`2f`$ passed terms.

**Pairs.** The following make a dispute pair, on a value that came from its sender:

- a complaint;
- unequal hashes of a run key;
- a tag outside $`U'`$;
- a ticket;
- for a shut message, the tag that `handed` shows or that the hashes of expected tags show.

If all tags meet these hashes, the sender is named. Pairs count for one name, and a party in pairs with more than $`f`$ distinct others is named, as in section 10 of majority Moulin. Later sets leave out a cover of the pairs while $`N_0`$ parties stay. After a failure with no finding the next cover is tried, and there can be $`2^f`$ of them. A false echo tag in a phase makes no pair. An empty answer to a reply of a phase is no lateness, since leaving out the victim can stall signing for good. After a failure with no finding, one late party also returns. A pair rests on the links alone. So a party counts among the $`f`$ for pairs if its link key was read, if its store was moved or if it computed a false value. Pairs are dropped as G6 drops findings. The rule that names rests on a count: if each pair holds a party that counts among the $`f`$, any other party lies in pairs with at most $`f`$ others.<sup>[Lean](../machine/shared/quorum/lean/Coordinator/FCount.lean "Threshold.Count.pairs_name")</sup> For a claim on a view tag or a term in one phase, the premise is proved under the conditions above, up to [the bound for a phase](../proofs/moulin-quorum.md#6-an-outcome-and-no-false-name).<sup>[Lean](../machine/shared/quorum/lean/Coordinator/PairStmt.lean "Pairs, proved as Threshold.Moulin.Out.pairs in PairEnd.lean")</sup> The two are joined by hand. No theorem in the game covers pairs from batches, the other rules on pairs or the code that keeps them. The claims on the output of a phase and on names by decoding do not read them.

No theorem on code bounds the number of failed runs, and majority Moulin's bound does not carry over, since decoding here needs $`2f + 1`$ entries whatever was found before.

## 11. Chained Moulin

In chained Moulin every holder of a batch is a signer. All holders approve and all answer, so one silent or false signer stops a phase and can cost the rest of the batch, and no phase names anyone. Chained Moulin is built on the lighter layer ([ML-DSA-65](../machine/chained-65/moulin/SPEC.md), [ML-DSA-44](../machine/chained-65/moulin/SPEC.md#10-ml-dsa-44)), with ML-KEM-768. As on a quorum, that appendix prevails over this file for bytes and the steps of a call, and its Lean text over the appendix. Sections 1 to 9 hold with the changes below.

| | On a quorum | Chained |
|-|-|-|
| sizes | section 1 | $`3 \le 2f + 1 \le T \le N \le 128`$, no overlap |
| batch | $`\kappa \ge 1`$, $`N_0 \le m_W \le m`$ | $`\kappa \ge 2`$, so $`m \ge 2f + 3`$; $`T \le m_W \le m`$ |
| nonces; kits | 32; 80 with two sides | the same |
| number $`p`$ owns the valid kits | $`3p`$ to $`3p + 2`$ | the same |
| places; challenges a place | 3; 2 | 3; 2 |
| late coins; values in a coin or key | 24; 10 | 24; 10 |
| fields of the check; layout | degrees 12, 32; columns | degrees 8, 16; majority Moulin's Algorithm 2 or the packed check, with $`M_1`$ and $`\zeta`$ of section 4, second part in pieces of $`M''_{\rm b}/972`$ (section 13) |
| key generation | section 5, 86 rows | section 5, 49 rows |
| view tags, sums and zero bytes of a seal; zero bytes of a response | 64; 64 bytes | 48; 32 |
| old parties of a resharing | $`N_0`$ | $`T`$ |
| test of the store at a start | first byte | none, so a start on a used store passes (D4) |

**The phase.** A list is a message and items. There are no sets $`A`$ and $`U`$, and no `assist`, poll, unseal, check of terms or dispute. Each request follows an approval.

1. *Round 1* is sealed under the view tags of all of $`W`$.
2. Both openings are OpenShort, with the tags of all signers. A failed test ends the process, with a complaint if Auth is the first test to fail. The picks run before the verdict is revealed. If Fit passes and a place has no pick, the phase ends and reclaims nothing, and a failure with no complaint is kept as a secret verdict. A kept verdict ends the process, with no complaint, at each later call where a message is due and at a reclaim that tests a key. After a failure, revealed or kept, no byte of the next message stands outside the secret array.
3. No verdict opens. Each signer has one key for each challenge, a sum of pair values over all its peers, read at positions of their own for this signer, $`p`$ and challenge. For each phase number the batch deals a uniform mask $`[R]`$ for each signer, challenge and coordinate. Put $`[\nu_{2j}] = 1 - [b_j] + [\sigma_j]`$ and $`[\nu_{2j+1}] = 1 + [b_j] + [\sigma_j]`$ with $`[\sigma_j] = \sum_{j' \lt j} 3^{j'+1}[b_{j'}]`$. Places past the list take the verdict 0. Only the first accepted challenge has $`\nu = 0`$.
4. *Round 3.* For each signer $`\ell`$, challenge and coordinate, signer $`i`$ sends its Lagrange weight in $`W`$ times $`R^{(i)}\nu^{(i)}`$, plus a pad over $`W`$, plus its own key if $`\ell = i`$. The pad is formed as in majority Moulin's section 2, from the streams of all pairs of $`W`$, at a position that both ends share, that serves this $`p`$, $`\ell`$, challenge and coordinate alone, and that no key reads. The sum is $`K + R\nu`$. For each listed challenge, $`f + 1`$ signers fixed by $`p`$ and the challenge add their encrypted share of the response.
5. *Reclaim* is as in Algorithm 3, with no bit and no reply, and a number past the last listed challenge ends the phase. Round 3 and the end of a phase also erase the masks $`R`$. Calls find a phase by the count of requests accepted before it, and read $`p`$ from its list. If all $`f + 1`$ responses of a challenge open, the coordinator sends each signer its sum as the key, tested or not, and else it ends the phase.

Any signer can add a false term to the sum of another, so a response that stays shut names nobody. The rules of section 7.5 hold, less the line of three keys, unseal and the repeat of failed calls, with each mask $`R`$ and each pad serving once, and new kind bytes for a change of the weights in $`\nu`$ or of the rule on who sends responses.

**Small committees and short batches.** Because the programs pack their batches of 32 nonces, a batch needs $`2f + 3`$ parties. The phase needs neither the packing nor this size. On [majority Moulin's own layer](moulin-signing.md), with one challenge for each place and $`[\nu_j] = 1 - [b_j] + \sum_{j' \lt j} [b_{j'}]`$ for the accept bits, it should run on that design's batches, packed or not, once they also open the commitments and deal late coins, spare kits and the masks $`R`$. The rules of [section 9 of that layer](moulin-signing.md#9-what-a-protocol-must-guarantee) on when $`\mathbf{W}`$ opens and on one challenge then give way to the lighter layer's rules from late shifts on. Any $`T`$ parties prepare, also at $`N \le 2f + 2`$, nonces come in blocks of four, so that a first signature needs no batch of 32, and the check has larger fields. That layer's batches cost [more bytes per signature](../ideas/test-hidden/moulin-lighter-layer.md#cost). No program or theorem covers this form here.<sup>sketch</sup>

## 12. Duties

The games hand each process true inputs: fresh bytes for `make`, true descriptions, whole stored shares, blank stores and whole calls. The duties below say what calling programs, operators, applications and users must do for a deployment to be a play of these games. That they suffice is not proved. Majority Moulin has such proofs for [its hosts](../proofs/moulin-majority-hosts.md#2-the-theorems) and for [its erasures](../proofs/moulin-majority-erasure.md#2-the-theorem). They are on other rules and do not carry over. Given that the duties suffice, [two propositions](../proofs/moulin-quorum.md#other-families-and-erasure) cover other families on the same machines and what an erasure leaves. Of these inputs the program tests only what sections 2, 3, 7, 8 and 13 name. The rules beside the code ([on a quorum](../machine/quorum-65/RULES.md), [chained](../machine/chained-65/RULES.md)) give the duties at length, under the same numbers. Each binds its own program wherever it asks more than this section.

A *party* is an order number with an index. A *line* is an index of a description with its key, and a *naming* says who operates each line, and toward which key. A *family* is all committees toward one key: the tries of key generation and their resharings. **A party at which D1 to D5, D8, D10 or the rule on the test in D9 fails counts among the $`f`$ of its committee from its `make` on,** in all past sessions and windows too. A corrupted operator or machine counts once for each party that it holds, backs up or decides for from the earliest time at which it can have been corrupted, new parties too, and for each whose remains it held then. One committee beyond its $`f`$, also an old one or one that got no key, puts the family outside all claims. A *snapshot* is a saved state of a running machine, and a live migration resumes one. D11 and G1 to G7 serve output and findings. All hashes in D2, D6, D8 and D9 are compared whole.

**D1. Secrets.** `make` runs once for a party, on 128 secret bytes from a generator of 256 bits' strength. No snapshot, saved seed or later state of the generator gives them again, also after an erasure. Nothing of them is kept but the secret, and no raw byte of the generator leaves the caller. A snapshot taken between boot and `make` is destroyed unread and never resumed. As in rule 1 of [majority Moulin's section 11](moulin-majority.md#11-resharing), a secret serves one description and no other protocol. It also serves one form, parameter set and build, fixed at `make`. No secret or stored share is rewritten for another or moved to one, and a changed program takes new parties and a new key. Neither ML-KEM keys nor $`\mathsf{pk}`$ name their program, so the caller keeps this against slips, and the operator alone keeps one binary.

**D2. Committees.** Namings, descriptions, reports, $`\mathsf{pk}`$ and approvals of key runs never rest on the coordinator's word, and the operator, never the coordinator, starts and sets the calling program. Operators name a committee and form its description by the first three steps of [Table A of majority Moulin](../proofs/moulin-majority.md#11-inputs-of-the-steps-around-the-code), less its link keys and the signed words of its caption, since words are heard in person here, and with the name of the family for its fresh name. They keep the ledger of this table, off the machine, with the key of each naming and line and the numbers and descriptions that they approved or gave up. No other row of Tables A and B binds, since reports and D9 do here what marks and key files do there. The words, reports and counts of D2, D6 and D9 are heard in person from the operators of a naming, never under a key of a machine or link, and each count is of distinct lines.

- *The naming* also holds owner, use, a new name of the family and the build. These and the sizes are fixed before the first `make` of the family, with $`T`$, $`f`$, $`N`$ and $`n_\cap`$ a function of the order number alone. Sizes chosen later are outside all theorems.
- *Its source* is trusted, as it is there. A naming is chosen whole by its owner, or, under fixed fields that the owner chose, by those whom the use lets choose, and its reader takes each name on which it relies for the one meant (lines among the $`f`$ apart). The word of a coordinator, an organiser or $`f`$ operators does not show this. A party that approves on another naming (to take: old or new) counts among the $`f`$, and a user who takes a key under one has no claim. The application decides by owner and use, on resharings too.
- *Rule (K).* The naming chosen in this way is the *true* one. An operator that has approved a key run on another naming than the true one (to take: old or new), or that takes a name on which it relies in D2 or D9 for another than the one meant (lines among the $`f`$ apart), counts among the $`f`$ at each line that it operates.
- *Words.* Before it approves a key run, key generation too, an operator hears a word from the operator of *every* line of the description that receives the shares: the hashes of description and naming, the build, and the line that the naming gives this operator. An operator gives its word only on a description with the key of its own machine at this line. All words are equal but for the line, and the approval is compared with what was heard. A line that was not heard can be a cheater's further party, and $`f`$ such lines give one cheater the key.
- *Tests of the caller.* The own key stands at the own index. Keys are distinct, none is [blank](definitions.md#blank-keys), and the own key is in one description only. An order number has one description and one naming. Key generation needs a naming with empty $`\mathit{tr}`$. A resharing needs the $`\mathit{tr}`$ of $`\mathsf{pk}`$ in the new naming, no other in the old one, and the same fixed fields in both.
- *An approval* names kind, index, build, order numbers, descriptions with their namings and, in a resharing, name and $`\mathsf{pk}`$. Its start spends it, and it is withdrawn if the run is given up. A committee toward which a resharing was approved holds the key, reported or not, given up or not.
- *A report* holds name, $`\mathsf{pk}`$, the build and the hashes of the descriptions and of the naming. A new party approves only if $`f + 1`$ lines of the old committee, with operators and $`f`$ from its naming, report this name, $`\mathsf{pk}`$, build and naming, with the old description as their own. This is the only guard on the old keys.
- *Each user* takes $`\mathsf{pk}`$, for the owner, use and family of the naming alone, from $`f + 1`$ equal reports of lines of one committee on their own description, with operators, $`f`$ and hash from the user's own copy of the naming. It hears them after the test of D9 has verified under this $`\mathsf{pk}`$, on this name and naming. A new key comes from key generation alone, and a resharing never changes the key that users hold. The bound $`f`$ covers the operators of a committee for as long as anyone may hear them, also after they have erased.
- *Order numbers.* A new committee takes the next unused number of its sizes above all of the family that the operator approved or that $`f + 1`$ lines of one committee say they approved, after all old lines were asked, and none above the time in seconds, as in [Gyre](gyre.md#b1-setting) and [the cap on numbers](../proofs/false-committees.md#3-order-numbers). So a false naming or false words raise the numbers to the present time at most. A naming that is given up uses its number. A number serves one key: a party ends its processes before it approves a further key run, and once a run has left a stored share, another key takes new parties.

The least $`T - f`$ and the least $`n_\cap - f`$ of all committees that ever hold a key count for it. Only $`N - f \ge N_0`$ tolerates $`f`$ parties that stop or are lost.

**D3. Stored shares.** Secrets, stored shares and reports end with a hash of all parts, which the caller tests before each use. They are durable before the reply leaves, and never replace one of another name. `batch` and `leave` get both parts from this record and never from a request, and later calls read the store alone. The public part is cut from the own reply, and the secret part goes to the own disk and backup alone. Nobody else writes them: one byte of a head can give the key.

**D4. Stores.** Each start gets zeros in both arrays, whole. On a used public array old items can serve a nonce twice. Later calls get the same arrays and lengths, unchanged, under the same build. The public array is read between calls only. `make` gets empty arrays.

**D5. Calls.** Calls on a process run one at a time, on private copies of their inputs, and no two calls share workspace or stack. The caller lists the calls that a request may reach: never `make` or `hear`, key runs by D2, and `begin` and `assist` by D8 and D9. No byte leaves before the call has returned and its stored share or report is durable. A call that does not return ends its process, and a store is never cloned or resumed inside a call. A lost reply is sent again from its saved public bytes, never by a second call. A snapshot of the whole machine that resumes the same call counts as the call and a clone. One taken between the reading of the period and the draw counts as a further start, at the time that was read. [The proof on binaries](../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) has the rules around one call of a binary.

**D6. Clones and repeats.** Stores live in locked memory, are never saved, and are wiped on fork, at the end of the process, at a resume and after a lifetime. Source bytes and period never repeat at a party. A party is *hit* if a whole store of it is cloned or rolled back between calls and never read, or if it starts on repeated bytes. At most $`n_\cap - f - 1`$ parties of each committee may be hit. The count runs over the life of all keys of the family, also before any corruption.

- **At $`n_\cap = f + 1`$ no hit is tolerated,** also after a batch has ended: recorded replies replay it on old bytes, and one item taken on two lists can give the key. A log of items or approvals does not help.
- For the bound on forgery the count may instead run in each sliding window as long as the longer of period and lifetime. This takes the clock of item 6 of the sealed layer at all parties, from the first start on and never failed, one count of periods up to known offsets, and the longest lifetime of all, with drift. A start on old bytes counts until its processes have expired, and a clone from its taking until they have expired and it is destroyed.
- A snapshot is destroyed unread. Resumed, it counts as a clone, and under D8. Read or lost, it counts under D7, as does any medium that held secrets and left its owner, unless it is known destroyed unread.
- A backup of secret, stored shares, naming, descriptions and reports, with no memory in it, is no clone if the operator alone holds it and puts it back only in place of the lost party, once nothing else can serve this party, after a fresh boot, on fresh bytes and a time past every start, and with no application, setting, approval or record of approvals from it.
- An operator tells parties and users each count and each failure of the clock at once, and again with each later report or word of D9. Cheaters can tell false counts, so counts on up to $`f`$ parties prove nothing, yet may be true, and users decide. Past a bound no resharing helps: users drop each key of the family, nobody reports it again or gives words in place of reports, and a new key takes new parties.

**D7. Secrecy.** Secrets, private inputs and the secret parts of stores and replies stay unread for ever, also after an erasure. A party that is ever read counts among the $`f`$, and none recovers. Any $`f + 1`$ parties of a committee, also an old one, give the key, whatever $`T`$. A pairwise key is as secret as the share: one key of two honest parties, with $`f`$ corrupt ones, opens all their one-time keys, recorded ones too, and so the signing key. Wipes give no forward secrecy, since run keys, dithers and pair values follow again from secret, stored share or store and the recorded messages.

**D8. Approvals.** The caller forms $`M'`$ itself, with first byte 0 or 1, and reads the own bit of $`A`$ in the copy that the program gets. If it is set, the caller calls `begin`, and only after the application has approved all bytes of this $`M'`$ for key, committee, name, naming and $`A`$ (or each $`A`$), in one record. Otherwise it calls `assist`, unasked, so holders outside $`A`$ see $`M'`$ and spend items.

- An answered `begin` counts as a signature for ever, at a clone too, whatever the coordinator reports. A yes at a poll spends and approves nothing.
- $`T - f`$ honest approvals sign, and the coordinator picks $`A`$, so a refusal is no veto. At $`T = f + 1`$ one honest yes signs.

- **A machine that is resumed, or restored with its application, settings, decisions or records, counts among the $`f`$,** once for each party that it holds or decides for, unless each approval that it can give, also on replayed input, is one by which its operator still stands. This takes decisions from a device of this operator alone that is never cloned or restored, signed over all that the approval names and never taken back.<sup>[sketch](../proofs/moulin-quorum.md#9-attacks-outside-the-premises)</sup> Approvals do not expire here, unlike under majority Moulin's sealed layer.

- A party decides one approval at a time, on bytes whose hash it has tested. It takes an approval, of a message, test line or key run, only on a record that holds the hash of the naming kept with this party. A yes from off the machine is signed or tagged, under a key of this operator alone and not of D11, by a scheme with no coins and no state (which keeps [rule H1 for hosts](../proofs/moulin-majority-hosts.md#1-the-game-with-hosts)), over the yes, all that it names (kind of call, index and the hash of the naming too) and a fresh nonce of the party, and is tested. A scheme that takes a nonce from a source that repeats can show this key, and whoever finds it approves any message. A machine that holds a key that forms such a yes counts as deciding for the party. A bare yes can be replayed. This rule lifts no count, since a resume repeats the nonce.
- A record that spends or counts approvals is kept by $`\mathsf{pk}`$, over all names, sets and parties of the operator and under one lock, is tested and written durably before the yes, and never comes back from a snapshot or backup. It binds two sets only if $`2T - N \gt f`$, where parties that were cloned, restored or lost the record count in $`f`$, and never two committees that hold one key.
- The application refuses a pre-hash below the strength that FIPS 204 asks for. A hash that stands for content binds it at half its bits at most.
- Users verify by ML-DSA.Verify or HashML-DSA.Verify on the message itself, with mode and context of their own choice, never on an $`M'`$, $`\mu`$ or $`\mathit{tr}`$ from the sender, and under a key whose hash is that of the reports (D2) or of the own stored share.

**D9. Test and erasure.** No game here erases or loses a secret or a stored share, so no theorem needs their erasure, and no theorem in Lean covers one. (All but one form of [the adaptive theorems](../proofs/moulin-quorum-adaptive.md#1-the-game) need ML-KEM's seed $`d`$ erased after `make`, as D1 asks.) [Proposition B](../proofs/moulin-quorum.md#other-families-and-erasure), on paper, for classical queries, the count of D6 for life and machines and operators that serve one family, says what an erasure by (a) to (d) below leaves. Up to the bound on consistency, all honest parties of the new committee had stored shares of the key, and at least $`N'' - f'`$ of them held these when their operators spoke. It says nothing on progress or on remains on a disk. The program signs no string with first byte 255, and a signed *test line* stands where majority Moulin has the key file.

- *Test.* A sharing has *passed* once a signature under its key verifies, in pure mode with empty context, on the line "test of sharing" with its order number, its name and the hash of its naming, which each verifier forms itself. A holder answers on a message with this start, inside $`A`$ or not, only if it is the line of the stored share of this batch, in this mode, on a yes of its application and after its own report, which it keeps. So $`N_0 - f \gt f`$ honest parties have reported, less one for each that was rolled back since. A passed test does not show that all honest parties read their shares back, and only count (d) below tells how many hold one. The line is an ordinary message, so **no user accepts a message with this start,** in any context or hashed. Whoever sees the signature hands it on, off the coordinator's path. Parties back up before the test (a miss adds no count).
- *Erasure.* A party that has stored ends its processes and erases secret, stored shares and backups as soon as four things hold for each of its keys, and not sooner. (Other parties on the machine are backed up anew first.)
  - (a) A sharing of higher order has passed under the key of the own share.
  - (b) The operator knows its naming and description.
  - (c) It has heard equal reports on this order number, name, key, own build, description and naming from known operators of $`f' + 1`$ of its lines, with all sizes from this naming.
  - (d) Let known operators of $`N''`$ lines say now that they hold secret and share of this name, with hashes that pass, and have not begun to erase. Then $`N'' \ge N_0'`$; and if $`N'' - f' \lt N_0'`$, or the party has since approved a higher number, the operator accepts that the key can end.
- For (b), the operator has approved to give this key to the description, or reported this name itself, or, of one committee of this key that it knows, more lines than the $`f`$ of that committee say so with equal words. Unless it heard the operators itself for an approval that it gave, it uses one such group for a description, and knows only the operators whom all of the group name at equal lines.
- A party that erases sooner is lost, as is one that is rolled back behind its share with no backup, and one that returns after an erasure holds the key again. No timer erases, nor does a run that seems to have failed, since a held reply or signature can still come. Once its naming is given up and its processes have ended, a party that then has no stored share, whole, damaged or unreadable, on disk or in a backup, erases its secret.
- *Failure.* The coordinator or one cheater can withhold the test or the count. Then all keep shares, bounds and duties, and $`N_0`$ old parties reshare again, on new words and approvals, to the description tried last, unless it was given up, or to the next number. If too few have a report on a key that users hold, equal words on name, key, build, own description and naming from $`f + 1`$ operators of the old naming who hold the share replace the reports that a new party needs, and nothing else.

Parties of a key generation that left shares and never passed have no rule to erase, and such a try can still pass, so that two keys stand for one owner and use.

**D10. Code.** All honest parties run the proved binary, without faults and under [the premises on processors](../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller), and neither kernel nor hypervisor merges or compresses their pages. One flipped bit in a store can reveal a share. The bounds are not stated for the printed C and Rust.

**D11. Links.** These rules stand for the premises on channels in majority Moulin's section 9. Each party has a fresh key for each coordinator, handed over in person, kept secret and drawn from no secret or share. A party whose link key was read counts among the $`f`$ for output, pairs and findings of this coordinator, and in no other count unless it was read at the party (D7). Each request and each answer carries one deterministic MAC on all its bytes, the direction, order number, index, fresh nonces of both ends, its number and, in an answer, the hash of the request. Requests are taken in order with no gap, and the first answer stands. Each answer carries a hash chain of all requests to its store, declined ones too, so that a clone is seen. A store serves one link. A request that reads a stored share carries the hash of its public part, and the caller declines another. Without such links, whoever reaches a party can spend its items.

**D12** belongs to the option of section 8 and does not apply.

**D13. Caps.** The caller caps links, memory and the rate of all requests for each link key, or without D11 for the party. Only this cap slows attacks by faults or timing on repeated calls. Starts that the network hands on late, on links that the coordinator has left, count under it until they expire, and can make a party late that missed no deadline. Majority Moulin has [a condition on caps](../proofs/moulin-majority-hosts.md#2-the-theorems) against this move, and this file has none. No party counts the moves that [the theorems cap](../proofs/moulin-quorum.md#2-assumptions-and-counts), and calls that need no approval are among them.

**The caller of the coordinator.** A lapse can name honest parties (all but G3) or leave them out.

- **G1.** Each answer goes once, in order, to the call that it answers. After a lost, declined or made-up answer nothing more of this link goes to this phase.
- **G2.** Calls run whole and one at a time, on stores that start as zeros and have the lengths of the Lean statements, and requests leave in order.
- **G3.** A deadline is declared only when each open call has had its time, was declined, lies on a link that is down or has missed a deadline, or only reclaims (then nobody is late by it).
- **G4.** One phase runs at a time on a batch, with no other call on its stores, and a phase number serves one list.
- **G5.** Stored share, description and $`M'`$ are those of the parties, run identifier, transcript hash, commitments and holders come from the record that proved code keeps (a false public part of a nonce costs signatures, with no finding), and a list holds only items that each called holder has unused.
- **G6.** Findings are dropped when a link key changes or an operator tells of a moved store.
- **G7.** In a batch all replies of a round share the common part and list that the record holds, each follows a message of its party, none but the last goes twice, and tests see just the bytes and replies that passed on the link.

**Chained Moulin** has duties D1 to D10, with $`T`$ in place of $`N_0`$ and the following changes.

- A committee that receives shares has $`N \ge 2f + 3`$, which the program does not test, and the consent in (d) of D9 is needed below $`N'' - f' = \max(T', 2f' + 3)`$.
- A party or machine that is put back from a backup, also by one file other than an equal copy of the naming, counts among the $`f`$ (a machine for each party that it holds or decides for), as does a party that has ever lost its record of approvals.
- Old bytes in a secret array can enter messages.
- The count of D6 is $`T - f - 1`$ for life, or $`f`$ in each window, one count for all committees, and each snapshot counts at least as a clone.
- An approval names the signers $`W`$.
- The callers in C keep the hash of the naming in the secret, and give it in requests for approval, hashes of descriptions and the test line. They test only the lines on owner, use, family and number of a naming, so operators test its key, sizes and lines. The mark in the secret names set and form alone, so the operator keeps one build.
- As on a quorum, no party counts moves.

## 13. Parameter sets

| | ML-DSA-65 | ML-DSA-87 | ML-DSA-44 (chained) |
|-|-|-|-|
| KEM | ML-KEM-768 | ML-KEM-1024 | ML-KEM-768 |
| draws for the key; needed | 7,800 pairs of bits; 5,632 | 6,500 triples; 3,840 | 3,550 triples; 2,048 |
| values allowed in round 4 | 0, 1 | 0, 1, 2 | 0, 1, 2 |
| bits in key generation | 18,728 | 22,628 | 13,778 |
| $`M_2`$ in key generation | 329 (chained: 43) | 338 | 32 |
| $`M'_{\rm b}`$; $`M''_{\rm b}`$ | $`17056\mathsf{c} + 99043`$ (chained: $`17057\mathsf{c} + 1`$); 235,224 | $`23200\mathsf{c} + 99043`$; 320,760 | $`13057\mathsf{c} + 1`$; 171,072 |
| coefficients of a nonce, also in the bound of the audit | 2,816 | 3,840 | 2,048 |
| bytes read by SampleInBall | 256 | 384 | 256 |
| stored share, public; secret bytes | 6,637 (chained: 6,636); 25,280 | 8,813; 31,424 | 4,460; 21,056 |
| encrypted response, bytes | 3,904 (chained: 3,872) | 5,440 | 3,104 |
| an empty $`M'`$ | taken | refused, also by Assemble | taken |

In a batch $`M_2 = \lceil \max(M'_{\rm b} + 5058\lceil 80/\kappa \rceil, M''_{\rm b})/972 \rceil`$, with $`\mathsf{c} = \lceil 256/\kappa \rceil`$. At ML-DSA-87 the input of SampleInBall has 64 bytes, as $`\mathit{tr}`$ has, so an empty $`M'`$ would make $`\mu`$ a call on the same length. Each program has kind bytes of its own in tasks and draws. Prices are in [the benchmarks](../benchmarks/designs/moulin-quorum.md).

## 14. Model, code and this file

The Lean text of a party on bytes is [Enc](../machine/quorum-65/lean/Moulin/Enc.lean), [Wire](../machine/quorum-65/lean/Moulin/Wire.lean), [Spec](../machine/quorum-65/lean/Moulin/Spec.lean) and [Hear](../machine/shared/quorum/lean/Moulin/Hear.lean), over the model in the library beside them. On the inputs that the games give, each call of the program acts or idles as the Lean text says and wipes listed parts of the store.<sup>[Lean](../machine/quorum-65/lean/Moulin/Fits.lean "Threshold.Moulin.refines")</sup> The games run the program and its binaries themselves, so no bound rests on the match between this file or the appendix and the Lean text, which no theorem states. Some erasures of sections 3, 6, 7 and 9 appear in no statement, and neither do the tests that the code makes twice against faults. No theorem covers two programs on one key or secret.

[A calling program and a coordinator in C](../machine/quorum-65/moulin/caller) run the program. Their C text is covered by no theorem, yet the caller gets its hashes and its tests on namings, descriptions, files, frames, starts and requests from [a second proved program](../machine/quorum-65/THEOREMS.md#9-the-tests-of-the-calling-program). Only [the makefile of the binaries](../machine/quorum-65/moulin/binary/Makefile) links them to the proved binary of the processor at hand, while their own makefile compiles the printed C. The caller keeps D3 to D5, D11 and the tests of D2 and of the test line. It paces only calls that change nothing, and for an erasure it sees no signature and counts no reports. It reads the naming from a text file, whose hash enters secret, words, reports and test line but not the stored share. The file holds SHA3-512 of $`\mathsf{pk}`$ for $`\mathit{tr}`$ and has no field for the build. A mark in the secret stands for the build: it names set, form and printed C, not the binary. There is one hash chain for each link, so a store that is cloned, put back or moved alone counts among the $`f`$ for output and findings. The caller forms $`M'`$ for pure ML-DSA with an empty context. It takes approvals from a script on the same machine, so there a resumed machine counts among the $`f`$ at every overlap. The coordinator calls proved code for phases and names in batches; its links, deadlines, schedule, rounds of runs and rules on pairs are plain C.

The caller never calls `hear`, which stays in the binary, and the coordinator forms pairs as in section 10. It keeps pairs across calls only in a file that its operator sets and drops, and without that file two cheaters among seven can use up the tries of each call. It stops if it finds no cover that leaves $`N_0`$ parties (from $`f = 18`$ it misses some, and it holds 4,096 pairs at most) or its tries are used up. Tests show that calls of a dispute are declined, and that ten plays with false tags, terms or shares end signed.<sup>[measured](../machine/quorum-65/moulin/tests/pairs.py), four parties, one corrupt</sup> The program reads neither mark nor file, so before a key run only the words of D2 show the parties that a committee mixes builds.
