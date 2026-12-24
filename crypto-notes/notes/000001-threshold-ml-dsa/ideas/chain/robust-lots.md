# Tested batches: robust nonce preparation from mixed lots

Tested batches let a committee prepare ML-DSA nonces from substantially fewer dealt vectors while up to $`f`$ of its $`3f + 1`$ parties are corrupt. The construction adds a test to [mixed lots](../test-skipped/mixed-lots.md) and operates in the same setting as [range keys](range-keys.md) and [Freshet](freshet.md). When the coordinator is honest and replies arrive on time, false shares and false lots do not stop signing. At 25 parties a nonce needs 2.5 lots, whereas range keys and Freshet deal nine. A summary of the parts of those designs that matter here follows.

## Setting

A committee of $`N = 3f + 1`$ parties acts through quorums of $`2f + 1`$. The adversary statically corrupts up to $`f`$ parties and may also corrupt the coordinator. Any $`2f + 1`$ honest parties should produce a signature irrespective of what the other parties send. For 25 parties, $`f = 8`$, and the requirement becomes that any 17 honest parties sign no matter what the other eight send.

Each signature needs a nonce, a short secret vector, and the nonces here are built from *lots* before signing starts. Each lot is a short random vector $`(\mathbf{x}, \mathbf{x}')`$, and the party that deals it is its dealer. Every party receives a share of the lot from the dealer, who also publishes the lot's *image* $`\mathbf{A}\mathbf{x} + \mathbf{x}'`$. The image is first published under a pad, and the pad is removed only after the first check, once the batches in doubt are listed (see [the order of the checks](#order-of-the-checks)). The dealer is the sole party that knows the lot itself.

In range keys and Freshet a nonce is the sum of nine lots, taken from nine different dealers. At most eight dealers cheat, leaving at least one honest lot among the nine to hide the sum. A nonce in these designs uses up nine lots.

Mixed lots get by with fewer. A matrix of signs relates lots to nonces, with lots as its columns and nonces as its rows: the matrix makes each nonce a signed sum of lots from many dealers and puts each lot into many nonces. Together, the lots of the honest dealers hide all the nonces, with the result that a nonce needs many fewer than nine lots. If parties cheat, mixing is weak in two respects.

- A false share is an incorrect value sent by a corrupt party during the reconstruction of a sum from the parties' shares. The signer of mixed lots is stuck at the first such share.
- A false lot is too long or disagrees with its image. When there is no mixing it ruins one nonce, and when there is, it ruins each nonce it goes into.

Tested batches retain what mixing saves and, with an honest coordinator and timely replies, are robust to both faults.

## Test lines

A *line* means any row of the matrix. In mixed lots, the lines and the nonces coincide. Tested batches add a few *test lines*. Between them the test lines contain each lot exactly once, and they are fully opened before the first nonce is used.

An honest line is short and is consistent with the signed sum of the images of its lots. When a lot is false, the test line holding it fails one of these two checks. A *batch* is the set of lots that one use of the matrix mixes, and the batch of a false lot is thrown out before anything has been signed with it.

Figure 1 illustrates a small case. Each of four dealers deals two lots, and dealer 4 is corrupt. A nonce line combines, with signs, one lot from each of the four dealers, and the eight lots are split between two test lines. The second lot of dealer 4 is false and sits in the first test line, which fails.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-tested-batch-dark.svg">
  <img src="../../figures/side-tested-batch.svg" width="640" alt="Four dealers draw two lots each, and dealer 4 is corrupt. Two nonce lines add one lot of each dealer with signs. Two test lines split the eight lots between them and are opened first. The second lot of dealer 4 is false and enters both nonces and the first test line. That line fails and the other passes, so the batch is dropped before any nonce is used.">
</picture>

**Figure 1.** A batch from four dealers, one of whom is corrupt. The false lot would ruin both nonces, and the one test line containing it fails.

## Opening a test line

An ML-DSA response is the nonce plus the challenge times the key; when the challenge is zero, the response equals the nonce. An opened test line is a response of precisely this kind, which means it discloses nothing about the key.

Opening it does consume one dimension of the batch's hidden noise, the randomness that masks the nonces. Because the argument for mixed lots already accounts for what each line reveals, it applies here unchanged. Conditioned on the tests, the nonces retain the remaining randomness.

With 25 dealers, a batch contains 125 lots, of which 85 come from honest dealers. From these it produces 50 nonces and 5 test lines, or 2.5 lots per nonce ([a toy](../../code/calc/variants/robust_lots_toy.py) runs one such batch). Range keys and Freshet, by comparison, deal nine. If fewer than 25 dealers are present, each batch uses a matrix for 17 dealers and successive batches cycle through the dealers. This raises the number of lots per nonce.

## Cancelling errors

A cheater dealing two false lots might attempt to have their long parts cancel within a test line, letting the line pass. The defence is that, after dealing ends, the lots are put at random positions in the matrix and *rotated*, that is, each is multiplied by a random power of $`X`$. Multiplying by $`X`$ shifts each coefficient by one position and flips the sign of the coefficient that wraps around. After independent rotations, two errors that were chosen to cancel will rarely do so any longer.

One kind of error escapes this defence, namely half the modulus in every coefficient. Since negating such an error changes it only by rounding, no rotation alters it, and two of these errors add up to a short vector regardless of their signs. On every $`2^j`$-th coefficient only, two such errors cancel with chance $`2^{-j}`$. A pair of these errors that meets in one test line passes it and spoils the nonces that its two lots enter. Against such pairs the parties open a small number of spare lots at random, as with range keys, which catches a dealer who deals many false lots.

## Order of the checks

Lots may safely be opened only in a batch that will never sign. That constraint determines the order in which the checks run.

The length check runs first. Parties send their shares of the test line, and those that do are the line's *senders*. Shares are packed as in Freshet, with five values to each polynomial of degree 12, and every party holds the evaluation at the point assigned to it. The line passes only if exactly one polynomial of degree 12 goes through the points of 17 senders. The points of the honest senders always lie on one. Because two distinct polynomials of degree 12 agree on at most 12 points, a second polynomial through the points requires five cheaters among the 17.

When a line fails, the fault lies with a dealer (a false lot) or with senders (false shares), and there is no distinguishing the two without opening lots. For this reason, the coordinator lists the batches in doubt and a quorum echoes the list. Only after that are their lots opened, and from that point on those batches can never sign. The opened lots reveal whether the dealer or the senders cheated.

The check against the images is second. Initially the images are not public. Each dealer publishes them under pads, which are removed with one shared key per dealer. The pads are lifted at the same time as the lots of the batches in doubt are opened, never earlier. This timing is required by the argument. Once the images are public, the argument's simulator has programmed its challenges into them and would no longer be able to open a batch. Consequently, a batch that fails the check against its images is dropped without any party being identified.

## Signing

One dealing of tested batches supports two signers.

The first is Freshet, which signs with the two votes of a view of consensus. Its locks and votes are unchanged; tested batches replace its nonces and nothing else.

The other signer runs three rounds after the message. In this signer the images, together with each nonce's commitment $`\mathbf{w}`$, become public when the tests are complete, before the message arrives. As with mixed lots, the nonce therefore needs a value that is fixed only after the message and shifts it slightly. Every nonce carries an index, and every index has a *coin*. A coin is made up of nine short strings from nine dealers, held in shares, with published digests. The rounds run as follows:

1. **Echo.** Send every party a tag on the request that binds the index, the message and $`\mathbf{w}`$.
2. **Coin.** Once tags arrive from a quorum, send shares of the nine strings.
3. **Answer.** Check the strings against their digests, hash them into a short shift of the nonce, and send one packed share of the response $`\mathbf{z}`$.

A party echoes one request for an index; in later rounds it heeds only a quorum's tags for that request; it takes the strings only in their order, in one encoding, and if they match the digests it kept; and it answers on the $`\mathbf{w}`$ that it echoed. If any of these rules is dropped, a coordinator can put two challenges on one nonce or know the challenge before the request, and two challenges leak the key ([rules and attacks](../../proofs/robust-lots.md#3-what-dropped-rules-give-away)).

A party echoes only an index and a message that its application approved, on a $`\mu`$ that it forms itself, so a signature obtained in this form shows that $`f + 1`$ honest parties approved the request. Because no ledger of used nonces is kept, every dropped request loses one nonce.

In three rounds, shares and echoes live in memory alone, and nothing of a session returns after a restart. On the votes, a party stores only what it holds at the end of the dealing and its record of votes. State that comes back from before the list, or from a session in three rounds, lets a party answer one step twice, and this gives the key ([rules and attacks](../../proofs/robust-lots.md#3-what-dropped-rules-give-away)).

## Security

This is a sketch, modelled on the unforgeability argument for mixed lots, for the dealing that [a file of rules](../../proofs/robust-lots.md) specifies. All lots are drawn as exact Gaussians before any test is revealed. After the list of batches in doubt has been fixed, the kept batches are redrawn conditioned on their tests.

Publishing every image puts a factor $`d_{\mathrm{k}} + 1 \approx 600`$ into the MLWE term, as it does for mixed lots; $`d_{\mathrm{k}}`$ is the number of kernel vectors of a key. With 25 dealers a key needs [up to 20 batches](../../code/calc/variants/_robust_lots.py). Each of these batches holds 85 honest lots under 55 lines and so has 30 kernel vectors. The factor costs about nine bits that range keys do not lose. The argument covers static corruption and classical queries only, and [progress and blame](../../proofs/robust-lots.md#4-progress-and-limits) get a sketch to themselves. Safety owes nothing to the outcome of any test line. The key is compromised once $`f + 1`$ parties are corrupted, as for range keys and Freshet, and this design inherits the limits those designs place on reads, copies and corrupt coordinators.

## Costs and comparison

The saving is in lots per nonce, 2.5 rather than nine at 25 parties. A list of $`2f + 1`$ separate signatures means less traffic for each party, but a reader has to process the entire list. With tested batches, the reader processes $`f + 1`$ *vouches*, which are statements that parties sign with ML-DSA, for every 1,000 messages. After them comes a single standard signature (unmodified FIPS 204). The three-round form also gives the reader a root's certificate to check, which the argument above does not cover. If aborting is tolerable, mixed lots or [groups](../test-skipped/nilas-groups.md) need less traffic, yet they cannot determine which signer to exclude. Votes on a chain are sent to every validator, so the dealing savings barely affect total traffic.

Mixing is less robust than Freshet:

- False lots burn batches before they are used, unless two of them cancel in a test line. Freshet has no such loss. The parts of the key and the coins lie outside every test line. A false one that escapes the spare lots can therefore spoil the key or burn an index that is in use. A false key for a dealer's pads can void most or all of a session, and each cheater can do this once. Five false senders can void a single session one time, or one time per dealer that they forfeit.
- The tests depend on replies arriving on time. If one honest party answers the length check of a line late, a false lot can get through both checks and spoil nonces in use without anyone being identified. A single late party is enough for every such lot in a session, and the same can happen again in any session with a late party. Should five honest parties be late or restart during the opening of a batch, the coordinator may suspect honest senders and exclude them from later dealings.
- A single dealer that stays silent or is caught cuts a key's lifetime much more than in Freshet.
- A false share of a response no longer reveals who sent it.

A catch convinces no one except the coordinator that made it. When coordinators rotate, cheaters can burn batches anew unless a chain keeps a record of the catches. A matrix must hide the nonces for every set of honest dealers, and each of these sets needs checking ([patterns for 7 to 25 dealers](../../code/calc/variants/_robust_lots.py)). This caps a parameter set at about 25 dealers.

## Related work

With hyper-invertible matrices ([Beerliová-Trubíniová and Hirt, 2008](../../references.md#bh08), section 6.2), some outputs of an extraction matrix are opened to check the others. The values in that work are uniform; ours must be short. In the same work, a segment in doubt is abandoned by agreement before it is opened to find a pair containing a cheater (section 6.4, in the spirit of [player elimination](../../references.md#hmp00)), and our batches in doubt are handled in that order. [SPRINT](../../references.md#sprint) (sections 2.1 to 2.4) extracts Schnorr nonces from verifiable dealings, and its checks are exact because it works in a group.

In the three-round signer, the coin round and the answer round reproduce the structure of the robust Schnorr signer of [Groth and Shoup](../../references.md#gs23) for fewer than a third corrupt. That signer shifts an extracted nonce by opening a previously dealt shared value (section 7.2, with roots in [Shoup](../../references.md#shoup23), section 2.4, and [their earlier work on ECDSA](../../references.md#gs21-presig)).

Dealt vectors can be shown short by other means. [Pelican](../../references.md#pelican) (sections 2.1 and 6) applies a masked random projection down to 256 values, following [Gentry, Halevi and Lyubashevsky, 2022](../../references.md#ghl22) (section 3.4). The norm it proves is about ten times the honest norm, and its shares need a wider modulus (sections 1.3 and 6.4). On our packed shares at 25 parties, a mask for its 256 rows would be as long as the share of a lot.

Freshet itself sketches a [sacrifice of paired nonces](../../proofs/freshet.md#7-variants) in its list of variants; this variant uses twice as many lots.

The half-modulus error left after rotation is the factor two of [monomial challenges](../../references.md#bckln14) (Lemma 3.1, Theorem 3.3), which for the same reason can vouch only for twice a value being short.

Amortized proofs show short preimages with spot checks and, after them, random buckets of sums ([Baum, Damgård, Larsen and Nielsen, 2016](https://eprint.iacr.org/2016/538), sections 1.1 and 3.2); each sum there is masked by one prover. [Cramer, Damgård, Xing and Yuan, 2017](https://eprint.iacr.org/2016/681) predetermine the buckets, and [del Pino and Lyubashevsky, 2017](https://eprint.iacr.org/2017/280) (section 5) add monomial challenges, whose guarantee is a short preimage of twice the image.

In federated learning, sums over groups of clients are opened to be tested, the other clients' vectors hiding them. [SAFELearning](https://arxiv.org/abs/2102.02402) (Zhang, Li, Yu and Makaya, 2021, sections 3 and 5.2) checks the leading bits of such sums, over random hidden groups, against those of the global model, and [FedGT](https://arxiv.org/abs/2305.05506) (Xhemrishi et al., 2023, section IV) defines the groups by a binary matrix. Tested batches use a test of this kind for the shortness of lattice dealings, masking with the other dealers' lots.
