# Staged nonces: a local test before a joint one

A threshold ML-DSA design is outlined below for groups in which all but one of the signers may be corrupt and no helper parties are involved. The design splits the nonce into two blocks of coordinates. Like the nonce in [Glaze](glaze.md), one block is generated locally and put through a cheap test. The second is a joint nonce, prepared with the technique of [Moulin in blocks](block-sessions.md), and it faces Moulin's more expensive test only after the cheap test has passed. The design is put forward as an idea. Its security argument is a sketch.

## Background

Glaze and Moulin sit at opposite ends of a trade-off. In Glaze each signer draws its own piece of the nonce, and one joint test rules on the sum of the pieces. An attempt (one nonce used with one challenge) costs little, but the number of attempts is exponential in the number of signers. Moulin instead has the signers compute a joint nonce inside a circuit and test it once or twice. Attempts are few, but each is expensive. One session of Moulin in blocks, run ahead of time, prepares a batch of joint nonces. Each design contributes one part of a staged nonce.

## Construction

The block $`\mathbf{y}`$ hides $`c\mathbf{s}_1`$ in the response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$. A second block $`\mathbf{y}'`$ hides $`c\mathbf{s}_2`$, a feature shared with Glaze. A Gaussian rejection test bases its decision to accept or reject on a log-ratio of densities. That log-ratio is a sum to which each block contributes one term. With the log-ratio split this way, the test factors into two tests, run one after the other:

- $`\mathbf{y}'`$ is local, the sum of the pieces that the signers draw for themselves. Each signer reports its term of the log-ratio, and Glaze's test is run on the sum of these terms.
- $`\mathbf{y}`$ is Moulin's joint nonce restricted to its five polynomials of 256 coefficients: 1,280 coordinates, under half of the 2,816 of a full one with eleven. Moulin's test does not read it until the local test has passed.

The construction has three points in its favour.

1. An untested joint nonce can be used again. Each signer adds fresh noise to its share of $`\mathbf{y}`$ in each attempt. Combined with the part of $`\mathbf{y}'`$ that enters no reported term, this noise makes the commitment uniform no matter what $`\mathbf{y}`$ is. On this account many attempts can share one joint nonce, and it is used up only by an attempt that passes the local test.
2. The secrets in the key may differ in width. $`\mathbf{s}_1`$ can be wide and $`\mathbf{s}_2`$ narrow, as the local test never reads $`\mathbf{s}_1`$. The local nonce of each signer must hide that signer's share of $`c\mathbf{s}_2`$. A narrow $`\mathbf{s}_2`$ makes these shares shorter, and the number of local attempts, which grows exponentially with their length, falls.
3. Under a joint Gaussian test a wide $`\mathbf{s}_1`$ is inexpensive: the test pays once, for the norm of $`c\mathbf{s}_1`$. A public test on a window, by comparison, would have to cover the largest shift in each coefficient, and it is more expensive.

## Signing

The signers pick one prepared joint nonce, commit to several attempts on it (ten, say), each with fresh noise, and send their local terms. For an attempt that passes the local test, they mark the nonce as spent and open Moulin's masked value for it, the one scalar on which Moulin's Gaussian test bases its decision. Three short rounds come next: one for the masked value, one for its check, and one for a verdict that opens only if the coordinator reported the sums of the two earlier openings truthfully to each signer. If the joint test passes, the signers use Glaze's proofs to prove their local terms and release $`\mathbf{z}`$ under Moulin's [conditional release](cover.md), a mask made from MACs that vanishes when the test has truly passed. Each signer first adds pairwise masks modulo $`q`$ to its response, keyed on the attempt, so that the released sum shows no more than its value modulo $`q`$. If the joint test fails, the rest of the attempts on this nonce are lost, and the signers move on to attempts committed on another nonce.

## Security

The security argument is only a sketch. It splits each attempt's fresh noise into two parts. Added to the local nonce, the first part gives a Glaze nonce whose centre is shifted. With such a nonce every commitment is uniform and reveals none of the prepared values. The second part gives the joint nonce enough smoothing for Moulin's rejection theorem to remove $`c\mathbf{s}_1`$. Next, Glaze's argument for its shifted local nonces removes $`c\mathbf{s}_2`$. Both steps are statistical; neither one guesses an attempt. The argument is set in Glaze's weak game, in which any signature on a message that no honest party approved counts as a forgery. The proof of [Moulin's rejection theorem](../../proofs/moulin-rejection.md) covers four full nonces mixed in one block of signs, and the proof of [its form](../../proofs/signs-on-lines.md#1-the-rejection-theorem) for [signs on lines](signs-on-lines.md) covers 238. A block of this kind has $`4 \cdot 2{,}816`$ or $`238 \cdot 2{,}816`$ coordinates, which means it holds 8 or 523 of these shorter nonces. The theorem has to be re-proved for these counts. For these parameters, the conditions on Moulin's window and on the fresh-noise sampler have not been computed. The sketch assumes ideal preprocessing and takes Glaze's constants as given. It covers only a dealt key, static corruption, classical queries and at most $`2^{60}`$ nonces that are tested or, on lines, made. How to generate the key without a dealer has not been worked out.

The key is protected by six rules:

- each attempt uses fresh noise;
- each nonce is tested once;
- the test, the proof and the response all name the same attempt;
- the proofs precede the response;
- a verdict opens only if the masked value was reported truthfully, since a bit read off a false value tests a shifted window;
- Glaze's random coins, the joint nonces and the attempts of a signature all belong to one set of exactly $`T`$ signers, and each signer holds exactly one record of its pieces, its share and the parameter set, and commits only on joint nonces prepared for that set under that record.

If the last rule is dropped, a share from a different deal under the same public key passes the MAC that came with it. The dealer of that share knows the false $`\mathbf{s}_1`$ behind it, which lets it read the local nonce $`\mathbf{y}'`$ off every release. Averaged, those values leak $`\mathbf{s}_2`$. If the set is not checked, a share of $`\mathbf{s}_2`$ for another signer set leaves part of the key untested.

The key leaks if the first rule is broken. When noise repeats, one release makes public the pieces of an attempt that the test rejected, and those pieces still hold their shares of $`c\mathbf{s}_2`$. A cloned or reset signer also leaks the key: it tests one nonce twice, which shows an exact linear relation on the key, or it answers twice. Coins, joint nonces and the marks on them therefore lie in the memory of one process and end at a restart.

## Comparison with Moulin

The staged nonce pairs Glaze's cheap attempts with joint nonces about half the size of Moulin's. Because $`\mathbf{s}_2`$ is narrow, fewer of those cheap attempts are needed. The two designs also pass costs on to it.

- **Assumption.** The core's security reduces to MLWE with a wide secret and a narrow error, at parameters that differ from ML-DSA's. This is [rung 3](../ground/assumptions.md#the-rungs). Moulin with a standard key stays closer to the standards. This section compares the design with [Moulin with secrets of different widths](moulin-keys.md#lopsided-keys), which is also on rung 3.
- **Downloads.** Once the message is known, each signer fetches $`T - 1`$ proofs. At that stage Moulin transmits little data.
- **Rounds and computation.** There are more of both than in Moulin.
- **Seeds.** A party stores $`\binom{N-1}{T-1}`$ seeds, which comes to 735,471 in a 17-of-25 group. There is no way to move the key to a new group.
- **Preprocessing.** The full cost of a session is spent before its first signature is made.
- **Wasted nonces.** The proofs are placed after the second test. One cheater, or the coordinator, can therefore burn through joint nonces by reporting false terms, without exposing itself.

Next to Moulin with secrets of different widths, the staged nonce brings extra downloads, rounds and computation. Next to Moulin with a standard key, the staged nonce also forgoes an assumption closer to the standards.

The cheap stage depends on Glaze's joint test. Suppose signers instead tested their own pieces locally. A pass would then need every such test to succeed, and the number of cheap-stage attempts would grow [exponentially in <i>T</i><sup>3/2</sup> and not in <i>T</i>](glaze.md#the-joint-rejection-test).

## Related work

Delayed acceptance is a technique from Markov chain Monte Carlo ([Christen and Fox, 2005; Banterle et al., 2019](../../references.md#delayed-acceptance)). It tests an expensive factor only after a cheap one has passed. Glaze's two-stage coin is another instance of it. Like this design, [Quorus](https://eprint.iacr.org/2025/1163) (section 3) puts short noise on a joint commitment. In [Sprenkels and Westerbaan, 2020](https://eprint.iacr.org/2020/1158) (section 3), one signer saves the unread part of a nonce to use later. [Nunatak](../test-opened/nunatak.md#reusing-unopened-nonces) re-masks an unopened nonce under MLWE. Keys whose two secrets differ in width are taken from [Zhang et al., 2020](https://eprint.iacr.org/2019/510).
