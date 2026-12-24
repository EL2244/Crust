# Nunatak on oblivious transfer

How any $`T`$ of $`N`$ signers can compute the single secret sum of [Nunatak](nunatak.md) without a dealer or helpers, when all but one of them may be corrupt, is the topic of this page. The construction starts from Nunatak. [The comparison of preprocessing mechanisms](../test-hidden/preprocessing-ladder.md) surveys other ways of computing such a sum.

## Overview

[Nunatak](nunatak.md) makes the rejection test public. It wraps the response a second time, and once the message is known it opens two wrapped values, first $`\psi'`$ and then $`\psi`$, for anyone to test. Secrecy is confined to one computation: the top bits of a sum of small numbers, each signer contributing one. It is computed twice in every attempt, an attempt being one nonce used with one challenge. Numbers held as bits cannot be added without multiplying bits held by different signers, and among three parties a dealer keeps the cost of these products low.

No dealer or helper takes part in this protocol, and $`T - 1`$ signers may be corrupt. Instead the products [require oblivious transfer](../test-hidden/preprocessing-ladder.md) (OT), in which a receiver picks up one of two values and the sender does not find out which. An OT can be built from MLWE, with the result that the complete signer depends on the same lattice problems as ML-DSA-65. Its other ingredients are hash functions and standard ML-KEM-1024, which provides the keys for private and authenticated channels between every two parties.

Active security is the chief difficulty, because a corrupt signer can put false values into a transfer. Checks are made once per batch. With no key among the inputs to the sum, the signers compute sums for many nonces in one batch. When the batch is over, all parties check in public that each product in it was correct. Any batch that fails is thrown away, and no nonce is used before its batch has passed.

The signer has two forms. [The proof](../../proofs/nunatak-ot.md) of the first, like Nunatak's, does not program the signature's hash $`H`$, and it reduces to an unmodified FIPS 204 signer. In the second form the proof programs $`H`$. Signers in the first form must in addition prove that their masks lie in their ranges. No such proof is needed in the second, which passes more often when $`T`$ is large. In either form a session is tied to one set of signers, runs several batches and is never stored outside memory.

## Nonce shares and the adder tree

Nunatak gives each piece of the nonce to two parties. In this protocol the pieces go one to a signer: signer $`j`$ holds a uniform point $`X_j`$ on a circle of $`8q`$ points, divided into eight arcs of $`q`$ points. The point is private to that signer.

The sum runs over rounded versions of the points. The arcs are cut into $`2^B`$ steps each, for a $`B`$ of about $`16 + \log_2 (T-1)`$. A signer's index, $`\lfloor 2^B X_j / q \rfloor`$, numbers the step in which its point lies. The signers add their indices and read two results from the sum.

- The top three bits of the sum are the number of the arc containing it. These bits are uniform and convey nothing about the offset within the arc, and for that reason they are opened. Once they are subtracted, the remainder is a short nonce.
- Rounding $`16\mathbf{w}`$ in the same way produces $`\mathbf{w}_1`$. Because the challenge is hashed from $`\mathbf{w}_1`$, $`\mathbf{w}_1`$ must stay hidden until the message. For this purpose every signer adds its pad, a private random number modulo 16, to the top four bits of its index, so that the sum discloses only $`\mathbf{w}_1`$ plus all pads.

When the message has arrived, each signer sends its pad, and the pads open $`\mathbf{w}_1`$. Next $`\psi'`$ is opened and tested, and on a pass $`\psi`$. If it passes too, the signers check one set of MACs on these openings (described below), and each releases its masks only when this check holds.

Rounding brings in an error. Every index loses part of a step, and these parts accumulate, putting the start of the rounding window somewhere in a range of $`T - 1`$ steps plus roughly four points for each signer, because a cheater has some slack in its index. By that amount the public test is made narrower, half at either end. That is the reason a larger group has finer steps and a larger $`B`$.

A nonce whose batch has passed but whose $`\psi`$ has not been opened receives new masks in a later batch, which is said to carry it. A signer joins such a batch only if it has not sent its own share of $`\psi`$ on the nonce and no attempt or batch holds the nonce. A batch locks the nonces it carries, only its pass lifts these locks, and as a consequence signing pauses while the batch runs unless the session fills a second pool of nonces.

A balanced tree of two-input adders sums the indices, and its leaves are the signers. Values inside a node are never shared beyond the signers below it, who form the node's group, and a transfer always runs between two of them. At the root a signer faces all its partners, one level lower half of them, and so on. When there are 16 signers, a signer has 15 partners at the root, then 7, 3 and 1. A signer is consequently involved in about $`2T`$ two-party adders, as opposed to $`T^2`$ if every node were shared among all signers. Share addition in masked implementations follows the same tree ([Coron, Großschädl and Vadnala, 2014](https://doi.org/10.1007/978-3-662-44709-3_11), section 4; [Bronchain and Cassiers, 2022](https://eprint.iacr.org/2022/158), Algorithm 8).

## Selective failure and the packed adder

In the multiplication of a receiver's bit $`x`$ by a sender's value $`y`$, the sender offers $`r`$ and $`r + y`$, and the receiver selects one according to $`x`$. A cheating sender can offer $`r`$ and $`r + y + 1`$ instead. When $`x = 0`$ the result is unaffected and all later checks pass. When $`x = 1`$ the product comes out wrong and some check fails. Hence, with probability one half, the cheater learns $`x`$ and goes undetected. Such a cheater is said to have tested the bit, and this is a selective-failure attack.

Even one known bit of an index does harm. It restricts the honest point to a portion of the circle. The public test does not cover the edges of that portion, and at those edges $`\psi`$ can later reveal a bit of $`c\mathbf{s}`$. It follows that tested bits must sit where they reveal nothing.

The packed adder meets this requirement. It never multiplies two secret bits directly. It hides bits inside long codewords, in which revealing a few values conveys no information.

- One element of $`\mathrm{GF}(2^{17})`$ holds seven bits, via an embedding under which a single product of elements contains seven products of bits.
- Following packed secret sharing, a random polynomial hides roughly 10,000 such elements. Its values at $`M = 25{,}000`$ positions form a row.
- Because the polynomial carries $`P`$ extra random coefficients, every set of $`P`$ values from a row is uniformly distributed, regardless of what the row hides.

Two rows are multiplied position by position. At each position this costs 17 plain transfers, one per bit of a field element, and so a tested transfer exposes nothing beyond its own position. The positions that can leak fall into two sets:

- positions tested by a cheater, though the product test below ensures that a cheater testing more than 128 of them almost surely fails;
- the $`P'`$ columns, each holding the values of all rows at one position, that a coin drawn at the end of the batch opens for all to check.

Setting $`P = P' + 128`$ keeps the two sets together within the $`P`$ values that a row can reveal without leaking.

### Wires and layers

The adder's computation runs on wires, a wire being a single bit position across all coefficients together. Each wire carries a public masked value and a secret mask, and its mask sums one row from every signer in the group. The product of two wires $`\hat{x} + u`$ and $`\hat{y} + v`$, masked by $`u`$ and $`v`$, equals $`\hat{x}\hat{y} + \hat{x}v + \hat{y}u + uv`$. The last term is the only one that multiplies two secrets and needs transfers, and it can be computed beforehand. A layer is the set of products whose operands are ready at the same time. The adders are ripple adders, so each level of the tree spans many layers. A basic batch has four steps.

1. Every signer commits to all of its rows using a single hash tree built over columns.
2. The products of masks are all computed in one go.
3. Layer by layer, one row $`O`$ of masked products is opened for each product of two wires, and from it every signer reads the next masked values.
4. Masked tests verify that the rows are close to codewords and that they hide bits. After that the final coin opens its columns, and every signer checks them.

Since a row $`O`$ holds products, the degree of its polynomial doubles. These rows belong to a code of distance $`D`$, which is to say that any two distinct rows disagree in no fewer than $`D`$ positions. Consequently an incorrect $`O`$ is wrong in $`D`$ or more positions, and except with probability $`2^{-128}`$ the columns opened by the final coin hit at least one of those. Every share is visible at an opened column, so a node's products are also checked by signers outside its group.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/nunatak-ot-columns-dark.svg">
  <img src="../../figures/nunatak-ot-columns.svg" width="640" alt="Rows of packed bits for three signers, drawn as long strips of positions. A cheater can test bits at a few positions, a coin opens a few columns of all rows, and together these stay under the number of positions that show nothing. A false result must change a wide set of positions, which the opened columns meet.">
</picture>

**Figure 1.** Taken together, the positions open to testing by a cheater and the columns opened by the final coin remain within the code's privacy. With $`M = 25{,}000`$, the coin opens $`P' = 980`$ columns, and products lie in a code of distance $`D = 2{,}164`$ ([the sizes](../../proofs/nunatak-ot.md#2-the-engine)).

### The product test

An attacker can also exploit the redundancy of $`O`$. In step 2 a cheating sender can add errors that copy the honest signer's values at $`D - 1`$ positions. In step 3 it holds back until it has seen the honest share of $`O`$. The other positions pin down the polynomial. From them it can compute the correct row and read off its errors, which lay bare the honest values at 2,163 positions. Of these, only $`P = 1{,}108`$ are harmless. Before sending its own share, the cheater subtracts the errors from it, and every check passes.

The product test prevents this attack. It takes place after step 2 and before step 3, while no layer has yet been opened. The signers commit to a masked random linear combination of all their product shares, under weights from a coin that opens after the products. Each opens its combination only when it holds the commitments of all others in the group. The opened sum is required to have the degree that correct products have. A cheater must now cancel its errors before it has seen anything, given that the opened columns also test that this sum is the true one. At each position it altered, all it can do is guess a function of the honest value, and with more than 128 such positions the sum comes out true with probability only $`2^{-128}`$.

The batch, with its one public check at the end, is structured after [Hazay, Venkitasubramaniam and Weiss, 2020](https://eprint.iacr.org/2019/1250) (§2), a clean design on which we build. Their protocol opens no layers. Rather, they reduce the degree locally, open outputs only once the tests are done, and commit to the rows of their tests before opening them (§2 and Figures 6 to 8). The layer openings do not come from that paper. The watchlist mechanism of [Ishai, Prabhakaran and Sahai, 2008](https://www.iacr.org/archive/crypto2008/51570574/51570574.pdf) (§1.2) is a check of a related kind: a party learns the whole state of some hidden simulated parties and audits how they behave. [LevioSA](https://eprint.iacr.org/2020/393) (§1.2), which targets two parties and large fields, is another work that puts packed shares inside the IPS compiler of Ishai, Prabhakaran and Sahai and runs its tests once at the end, before outputs are opened.

## Consistency of bits and residues

The adder sees each index as bits. Later the signer opens values modulo $`q`$ derived from the same piece, and the two must be consistent. The binary commitment is the hash tree with which each signer committed to its bits in step 1. The signer commits to the same bits once more, in a [Ligero](https://eprint.iacr.org/2022/1608) matrix over $`\mathbb{F}_q`$. In the Ligero proof system a party commits to encoded rows with a hash tree, then proves linear and quadratic relations by opening a few columns. Over $`\mathbb{F}_q`$ a linear form links the index to the value, and Ligero proves this relation. In the first form, the same matrix also carries the range proof for the masks.

Next, both commitments must be shown to hold the same bits. On the binary side the signer opens, for each of 128 random subsets of rows, the XOR of that subset under a mask. On the $`\mathbb{F}_q`$ side it proves the number of ones to be this parity plus twice a small integer. With the bits 1, 1, 0 and 1, the parity is 1 and there are $`3 = 1 + 2 \cdot 1`$ ones. If the two copies of a bit differ, each subset lets it through with probability one half. This parity check is patterned on [Aly et al., 2019](https://eprint.iacr.org/2019/974).

### Transfers and MACs

The transfers are generated by the OT extension SoftSpokenOT ([Roy, 2022](https://eprint.iacr.org/2022/192)), which extends a few base transfers to many. The same extension provides linear MACs, and these authenticate the openings after the message. A MAC covers one block, made up of the values at one position in all five or six polynomials of a vector. Acting identically on all polynomials, the challenge $`c`$ maps blocks to signed sums of blocks, and the MACs follow suit. As the key share persists from session to session, each session checks it against a stored MAC. A failed check rules out just one guess at the key of this MAC, or, as specified, one guess for each hash call.

## Security

The model has static corruption of up to $`T - 1`$ parties, an untrusted coordinator and $`T \le 40`$. The hashes of the mechanism are random oracles. The first form adds a premise on ExpandA's matrices, and the second takes $`H`$ and ExpandA as random oracles too. The argument goes from the batch up to the signature in four steps.

1. Correctness. Every opened row of a batch that an honest signer accepts is correct, except with a small probability in each batch, including failed batches.
2. Passing batches. When a batch passes, the pieces held by honest signers are uniform over those consistent with the outputs. No two messages of a signer share a mask. Transfers between honest signers leave their shares uniform given the sum.
3. Failing batches. Even a failed batch must hide the nonces it carries. Whether or not the values that reach a signer are correct, each value of the piece it carries is consistent with the outputs under precisely one value of its pad, which leaves the outputs saying nothing about that piece. Partners who test too many positions or send malformed rows are the exception. No honest signer accepts such a batch, and its nonces are discarded.
4. Signing. This leaves Nunatak's signing layer, in which one MLWE sample hides a rejected attempt, and an accepted attempt is built around a standard signature or, in the form that programs $`H`$, drawn and written over it.

The tally of MLWE terms changes. Knowing the shares of the $`T - 1`$ corrupt signers, the reduction lacks the shares of at most $`n_h = \min(T, N - T + 1)`$ signers in a session, nine at 17 of 25. The opened bits link the pieces of a nonce held by these signers, letting the argument replace all their samples in one step. Both terms of Nunatak's first step become $`n_h`$ terms apiece, and the call to the unmodified signer contributes one term, as before. That makes $`2n_h + 1`$ mask terms for an attempt, 19 at 17 of 25.

### Base OTs

A session begins with 256 base OTs for each pair, and the extension runs on top of them. An MLWE public key appears uniform, which allows a receiver to present two keys $`\mathbf{p}_0`$ and $`\mathbf{p}_1`$ while knowing the secret of just one. In the OT of [Masny and Rindal, 2019](https://eprint.iacr.org/2019/706), a random oracle forces the other key to be random, and the reduction loses the number of queries squared.

Our base OT has a coin-tossed key and builds on that of Masny and Rindal. The receiver commits to a random vector $`\mathbf{r}`$, the sender chooses another, $`\mathbf{r}'`$, and the receiver proves that one of its two public keys equals the sum. The sum comes out of a coin toss, and under MLWE this keeps a ciphertext under that key hidden from the receiver. The statement, for a hidden choice bit $`x`$, is $`\mathbf{r} + \mathbf{r}' = x\mathbf{p}_0 + (1 - x)\mathbf{p}_1`$. As public values, the keys leave the statement linear in the hidden values $`x`$ and $`\mathbf{r}`$, aside from the test $`x^2 = x`$. That is enough for one Ligero proof to cover all 256 transfers, and the reduction loses only their number.

### Tweaks

On top of the base transfers, the extension grows trees of seeds. The sender holds a string for every new transfer. The transfer's two values are this string hashed with and without the sender's secret offset for this pair. Each hash, whether in the trees or on the strings, includes a tweak (a public name of the session, the pair, the direction, the use and the place in a tree or in a call of the extension), used once and hashed together with the value. If tweaks were omitted, a partner that grew all its trees identically would pass every check and learn the honest sender's values. The same flaw appears in another form in the mechanisms of [silent squares](../test-hidden/silent-squares.md). With tweaks in place, a hash query can match at most one hidden node, no matter how many trees have been grown.

### Reuse across batches

A single set of base transfers is used for every batch in a session, forming a link that persists from batch to batch. Each batch's use of the link constitutes a call, which ends in a check reading the sender's offset, the key of the link. Results of the checks come back one by one, and the first failure terminates the link. Hence the loss on this key is counted in links rather than in calls.

### Key generation

The same mechanism generates the key. Each key coefficient is a digit taking one of nine values. Inside the adder it is held in bits, whereas the parties require it as shares modulo $`q`$. Under integer masks, key generation has each of the $`T`$ parties contribute a private 20-bit integer. The digit is opened under their sum with no reduction modulo $`q`$. Since the digit is then linear in the opened value and in these integers, the shares follow. This kind of mask leaks slightly at its edges. Because an attacker can also abort runs, [the bound](../../proofs/nunatak-ot-keys.md#key-generation) depends on the number of runs.

## Protocol rules

Until the MACs are checked, false sums are accepted. For this reason every signer answers each step once, binds a nonce to a single attempt, uses a nonce only after its batch has passed, and joins any later batch only after the session's first batch has passed. A failed check of a batch or of MACs ends the session with all its keys and nonces, because each verdict can reveal a digit of the MAC key, and a cheater that collects the digits forges MACs. Each of these rules guards the key.

Small omissions are enough to break the packed adder. Variants that make such omissions lose the key through an unchecked output, an unbound nonce, commitments that fail to name their owner, or a relation on an index wrapping modulo $`q`$. Around the key share, the key is lost via unchecked transfers in the key check, a coin of that check revealed too early, a pad with unchecked MACs, or a resharing that draws a new matrix $`\mathbf{A}`$. Every one of these calls for a separate countermeasure, and [the tables of inputs](../../proofs/nunatak-ot.md#6-tables-of-inputs) list them step by step.

## Cost

By [a count of the batch's steps](../../code/calc/variants/ot_bytes_recount.py), almost all traffic is made up of products of two signers' bits, each built from a few transfers. The amount sent differs from signer to signer, because a leaf deep in the adder tree has more partners. To even out their load over a session, the signers rotate through the leaf positions from batch to batch. The first batch of a session has nothing to carry, which makes it more costly per signature than later batches. [A second count](../../code/calc/variants/ot_bytes.py) gives the busiest signer and the first batch. All signer messages pass through the coordinator.

One variant, Nunatak on silent oblivious transfer, takes its transfers from [a silent extension](../../references.md#bcgikrs19), which expands many transfers from short seeds with almost no traffic. It assumes LPN with static leakage, a problem that has been studied but lies outside ML-DSA's. In that problem the attacker may test the noise positions once, before any output is revealed.

Next to other designs, this one requires weaker assumptions in exchange for more bytes. [Unaided Moulin](../test-hidden/moulin-unaided.md), which is based on ring-LWE, [sends](../test-hidden/moulin-unaided.md#cost) less at every group size of these counts, with a gap that grows with the group. For groups of at most five, [Rime](../test-split/rime.md) costs much less. Triptych ([Li et al., 2026](https://eprint.iacr.org/2026/3084)) is another design that preprocesses through Boolean computation among all signers, based on silent OT; it evaluates its tests using garbled circuits.

## Variant with band opening

The short masks cost MLWE terms in each attempt, and the larger the group, the narrower they become. Nunatak with a band, the signer of [silent norms](silent-norms.md#opening-the-response-in-two-stages), uses no short masks. It puts wide masks over $`\psi'`$ and $`\psi`$ and, until the tests have passed, opens them only on [the band](band-opening.md), the coefficients in the vicinity of the edges of the tests. No later batch carries a nonce, so a batch that no signer accepts may reveal all its values.

Nunatak with a band on oblivious transfer adopts the packed adder unchanged. Each signer verifies all MACs under one key made up of small digits, and the signers run pairwise tests on the key share. A session always begins with freshly drawn digits, and a failed check stops it before the signer issues one more verdict on those digits. If either condition fails, a cheater recovers the MAC key digit by digit from repeated failures, forges MACs and gets an honest signer to release a refused response. With both in place, the argument runs from the real messages (channels, transfers and key generation among them) to the unmodified signer, for an arbitrary function $`H`$ and for $`T \le 33`$. For the distribution of the signature itself, it then depends on the standards plus a premise on ExpandA's matrices, and the attempts contribute no lattice term. For the mechanism that computes the signature, with its channels, transfers and key generation, it leans on ML-DSA's lattice problems. The variant is heavier in bytes than the one with short masks, and almost all of those bytes go to nonces that are no longer carried.

## Selective failure without packing

The packed adder makes sure that a cheater testing bits of the honest indices learns nothing. A cheaper alternative does not pack the products and lets tested bits appear in the forgery bound as a factor. A short lemma gives the reason this can be enough. Its conditions are that each batch draws fresh hidden bits independently of the key, that these bits are tested once, before any honest message reads them, that nothing reads them after a failed test, that a pass leaves the honest signers as they would be with no test, that the probability of each test can be computed, and that the caps on the attacker's time, queries and form of tests hold on every transcript, including those that no real run gives. Each use must also show that the honest signers' program holds no other test, such as a second test of an old secret or a check that reads the key. A run in which the cheater's tests pass is then no more probable than that run with the tests removed: the passing values are a subset of all values, and a failed batch never touches the key. This bounds the real game by one without tests, in which a test failing with probability $`p`$ assigns weight $`p`$ to the failure and weight 1 to the pass. The lemma can be applied in two ways.

**Using a stop.** Signing is shut down permanently at the first failed check among those of all honest signers, across all batches still open. Runs whose passed tests jointly had probability below $`2^{-\Lambda}`$ are discarded, and together they occur with probability at most $`2^{-\Lambda}`$. In each remaining run the failure probabilities $`p_i`$ of the passed tests sum to at most $`\sum_i -\ln(1 - p_i) \le \Lambda \ln 2`$, which bounds the total weight by $`1 + \Lambda \ln 2`$. For $`\Lambda = 192`$ the forgery bound grows by about 7 bits, plus a term $`2^{-192}`$. A stop that each signer keeps on its own disk admits one failure for each honest holder of the key, two at 2 of 3, and the factor grows with each. Two of the rules that this use needs:

- before a signer runs a check or reveals its part of one, it records the stop on disk, only a pass of this same check clears the stop, and restoring the disk loses it;
- the MAC key is fresh for each batch.

For two signers, unpacked products then save bytes, though this use of the lemma is unproved, and the short MACs on the products add the chance of a forged tag to the bound. [Nunatak for two](nunatak-two.md) supplements such a stop with an audit and a lock.

**Using buckets.** If no stop is used, the products whose hidden bits a cheater can test are XORed in random groups of four, called buckets, so that nothing leaks short of a whole bucket. This application is a sketch, and [a toy](../../code/calc/variants/tested_bits_inputs.py) plays what its rules give away when they are dropped. It takes long MACs and a source of transfers that admits no other test. The factor then stays near 1 over $`2^{56}`$ batches of $`2^{20}`$ buckets, on four conditions:

- the tests are affine: they guess XORs of hidden bits;
- keys are renewed with each batch, and a failed check ends the session with all its batches, since a cheater that goes on after a failure learns the key;
- the products go into buckets in a uniform order set by a coin that is tossed once, after the check of the products has passed, and the simulator can force the coin;
- the same coin marks three products in each batch, which are never read or opened.

Drop the last condition, and the parity of all products is a sum of whole buckets, one that a cheater can test. For non-affine tests, buckets of four do not hold the factor near 1 over $`2^{56}`$ batches, nor do we have a bound with an additive term.

**Stored transfers.** The lemma assumes fresh secrets, and this rules out storing base transfers from one session to the next. The extension's check reads the sender's stored offset, and a partner with no limit on its failures learns it through selective aborts over a series of runs, 256 in this case. This attack on reused setups has been published ([Trail of Bits, 2023](https://blog.trailofbits.com/2023/09/20/dont-overextend-your-oblivious-transfer/)). Sessions therefore begin with fresh base OTs.

## Limitations

- **Masks.** On the instance of ML-DSA-65 itself, the terms for the short masks bring a large loss. At the widths of the masks themselves (MLWE at other distributions) the terms are free for as many attempts as a cap allows, and the cap falls steeply as the group grows. The signer keeps no count, so [each holder's host](../../proofs/nunatak-ot-as-specified.md#2-table-of-inputs) stores counts of set-ups, batches and attempts for the key, raises them before a message leaves and holds each under $`1/N`$ of its cap. A coordinator can exhaust those counts.
- **Memory.** A session is bound to one signer set. Copying a session puts two challenges on one nonce, and that reveals the key.
- **Aborts.** A failure identifies no one, and one cheater or the coordinator can end any session.
- **Channels and order.** Transfers, tags and echoes travel on private, authenticated channels between pairs. [The bound on real parts](../../proofs/nunatak-ot.md#5-carried-nonces-the-key-step-and-the-bound-on-real-parts) counts their terms and fixes an order of steps. [The specification](../../specs/nunatak-ot.md) follows another order, for which no theorem bounds a batch, and its engine serves only the form that programs $`H`$.
- **Random oracles.** The argument covers classical queries. A proof for the quantum case is open. In the base transfer, such a proof could combine online extraction from a hash tree ([Don et al., 2022](https://eprint.iacr.org/2022/270)) with reprogramming at high-entropy points ([Grilo et al., 2021](https://eprint.iacr.org/2020/1361)). Against such queries, Masny and Rindal's OT is not simulation-secure ([Bartusek and Januzelli, 2026](https://arxiv.org/abs/2609.39844)).

## Related pages

[Nunatak](nunatak.md), [the comparison of preprocessing mechanisms](../test-hidden/preprocessing-ladder.md), [silent norms](silent-norms.md), [the band](band-opening.md), [Nunatak for two](nunatak-two.md), [silent squares](../test-hidden/silent-squares.md) and [Unaided Moulin](../test-hidden/moulin-unaided.md).
