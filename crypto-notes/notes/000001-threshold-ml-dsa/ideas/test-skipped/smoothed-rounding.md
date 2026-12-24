# A smoothed rounding with no test

The construction described here modifies [helped Whiteout](whiteout-helped.md), a flooded threshold signer whose key is retired after a fixed number of signatures. The group keeps the commitment $`\mathbf{w}`$ secret and releases just its high part $`\mathbf{w}_1`$, which is computed in MPC. As a result each signature leaks far less about $`\mathbf{s}_2`$, and the key can be used for more attempts before it is retired. We refer to the construction as the *smoothed rounding*.

## Setting

Instead of running a rejection test, a flooded signer masks the secret with wide noise. Every signature nonetheless leaks a small amount. For that reason the key has to be retired after a fixed number of signatures, called its *cap*.

In helped Whiteout the nonce $`\mathbf{y}`$ is prepared by helpers, who give it to the signers as pads. Each holder contributes a piece of a noise $`\mathbf{y}'`$, and the group ends up holding $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$. Because helped Whiteout publishes $`\mathbf{w}`$, every signature exposes $`c\mathbf{s}_2`$ with only $`\mathbf{y}'`$ to cover it, and the cap is set by that noise. In the smoothed rounding $`\mathbf{w}`$ is kept secret. The only part published is $`\mathbf{w}_1`$, which the verifier needs in any case.

There are $`N`$ holders in the group, and $`T`$ of them sign. No more than $`f`$ are corrupt, where $`f \le T - 1`$, and $`2f + 1 \le N`$ if the engine on seeds does the rounding. Pieces of $`\mathbf{y}'`$ come from all $`N`$ holders. A corrupt holder knows the pieces it added, which leaves the honest part as the only one that hides anything. That part carries a fraction $`(N - f)/N`$ of the variance, and its standard deviation is denoted $`\sigma'`$.

## Leakage through the rounding

For every coefficient, $`\mathbf{w}_1`$ supplies four bits. They select one of 16 intervals of width $`2\gamma_2`$ modulo $`q`$, which places 16 interval boundaries around the circle for each coefficient. Because $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ and $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$, anyone is still able to compute

$`\mathbf{A}\mathbf{z} - c\mathbf{t} = \mathbf{A}\mathbf{y} - c\mathbf{s}_2 = \mathbf{w} - \mathbf{y}' - c\mathbf{s}_2`$.

The position of $`\mathbf{w}`$ inside its interval, however, is not revealed. When a coefficient of the computed value is far from a boundary, adding $`\mathbf{y}' + c\mathbf{s}_2`$ back does not move it out of its interval. In that case the published interval carries no information. Close to a boundary the interval discloses one bit, namely whether $`\mathbf{y}' + c\mathbf{s}_2`$ pushed the coefficient over. Roughly one coefficient in twenty lies this close.

Leakage is measured here as Fisher information, which for a Gaussian observation equals the precision, that is, the inverse of the variance. Publishing $`\mathbf{w}`$ in the open yields $`1/\sigma'^2`$ on $`\mathbf{s}_2`$ for every coefficient. Publishing the rounded value yields roughly $`1.8/(2\gamma_2\sigma')`$ ([computed](../../code/calc/variants/smoothed_extra.py)). The reason is that the coefficients close enough to a boundary to reveal anything make up only a fraction of order $`\sigma'/(2\gamma_2)`$. Because an interval is much wider than $`\sigma'`$, the leakage of each signature drops sharply and the cap can be raised.

## Computing the high bits in MPC

$`\mathbf{w}_1`$ is computed in MPC, with every value secret-shared among the holders, so that no party sees $`\mathbf{w}`$. The principal part of the circuit is a binary adder, including the carries.

Since rounding error simply adds a further noise term to $`\mathbf{y}'`$, the adder can operate on coarse values. Following [Nunatak](../test-opened/nunatak.md), each holder retains just an *index* of its piece of $`\mathbf{w}`$: the nearest of $`2^{10}`$ to $`2^{12}`$ evenly spaced points modulo $`q`$. The indices are summed and the sum is shifted by half an interval. Its four most significant bits then identify the interval, up to rounding error. One holder rounds down instead of to the nearest point, which makes the boundaries of the sum coincide on average with those of the verifier.

The group opens the sum minus a uniform mask. The adder then restores the mask and keeps only the four most significant bits. It uses either seeds, as in [one engine on seeds](../across/seed-engine.md), or dealt bits, which are random bits that a party has secret-shared beforehand. No residue modulo $`q`$ is shared, and the adder takes no key as input. Once key generation is over, $`\mathbf{s}_2`$ is held by no one.

Otherwise a session follows helped Whiteout, minus the commitments. An attempt pairs a single nonce with a single challenge. Attempts are prepared in batches, and each batch is for one named signer set. Every one of the $`N`$ holders draws pieces and enters its indices, while helpers pass $`\mathbf{y}`$ to the signers as pads. Once a message is approved, the signers open $`\mathbf{w}_1`$, compute $`c`$ and send their responses under masks. A single counter of prepared attempts enforces the cap, and the parties merge their counters at every batch. [The steps and their tests](../../proofs/smoothed-rounding.md#2-the-protocol) are written out, with [the attacks that the tests stop](../../proofs/smoothed-rounding.md#5-what-dropped-rules-give-away).

### Checks

Every string is a valid index. A false index is thus nothing but a shift that the corrupt party knows already, and nothing new is learned from it. Three other checks are needed. The first two stop the leakage from growing above its honest size, and the third guards the challenge.

- Shared values that a party deals are checked to be bits before $`\mathbf{w}_1`$ is opened. Dealt values other than bits get through all the gates and leave [many more boundaries visible](../../code/calc/variants/smoothed_extra.py) than the 16 of an honest run.
- The gates of the adder are checked before $`\mathbf{w}_1`$ is opened. A false gate creates extra boundaries, and with one carry flipped [the leakage doubles](../../code/calc/variants/smoothed_extra.py).
- A signer verifies a tag and only then hashes. The tag is a MAC on $`\mathbf{w}_1`$ under a key in that signer's possession. If the check were skipped, corrupt parties could run a birthday search over false values of $`\mathbf{w}_1`$ and unsigned messages, and forge.

In addition, the pads or MACs on each opening are keyed on the message. In a group of three parties, MACs that ignore the message [make a forgery possible](../../code/calc/variants/smoothed_toy.py).

Each signer computes its Lagrange weight from the signer set of the batch. If it did not, a single released attempt would leak the parities of $`c\mathbf{s}_1`$. The same parities leak when one party both accepts a set naming a non-holder and serves a key it does not hold. For this reason a party refuses both. Finally, every party has to check that no party appears twice in the signer set. When corrupt positions occur two or more times in the list, $`\mathbf{s}_1`$ is scaled relative to the noise and exposed.

## Security argument

The argument is a sketch; [the simulator's rule, its bound for one attempt, the cap and the budgets](../../proofs/smoothed-rounding.md#3-model-and-lemmas) are proved. It needs a simulator able to produce the one-bit observations near boundaries with no knowledge of $`\mathbf{s}_2`$. It applies a technique from [short-lived keys](short-lived-keys.md): one noisy copy of the key that can answer Gaussian hints. Here a Gaussian hint means a noisy reading of the key in the sense of Hint-MLWE, and differs from the hint bits of a signature. Every hint uses up its precision out of a bounded total. Hints for all coefficients would cost as much as an open $`\mathbf{w}`$ and bring no benefit, and so the bulk of the coefficients must be decided with no hint.

Lengths are measured in units of $`\sigma'`$. A coefficient lying at distance $`t`$ from a boundary crosses it with probability $`Q(t - x)`$, with $`Q`$ the normal tail and $`x`$ the corresponding coefficient of $`c\mathbf{s}_2`$. The value $`x`$ is small. Its deviation is seven times the width of $`\mathbf{s}_2`$ over $`\sigma'`$, which at [our parameters](../../proofs/smoothed-rounding.md#4-rows-of-parameters) for an honest majority is about two hundredths under the lattice problems of ML-DSA, and about a hundredth or less under MLWE at other widths (see below for both assumptions).

- Within one unit of a boundary ($`t \le 1`$), the simulator asks for a hint with unit noise and crosses when that hint is larger than $`t`$. This step is exact: the hint is $`x`$ plus a unit Gaussian, and the true shift is likewise $`x`$ plus the honest noise.
- Farther out, in most cases a coin that ignores the key makes the decision. Now and then the simulator instead queries a sharper hint, one with less noise, and tests it against a threshold. The chance of such a query decreases with the crossing probability. It stays several times the crossing probability, and far from the boundary the ratio is larger.

The query probability, the sharpness of the queried hint and the threshold are the three tuned parameters. They are set so that the value and the first two derivatives in $`x`$ match the true probability $`Q(t - x)`$. As $`x`$ is small, the remainder is of third order, and a [Rényi divergence step](../ground/proof-recipe.md) of order 256 absorbs it at a small loss.

A query touches only one coefficient, so for each polynomial of $`\mathbf{s}_2`$ the precisions of all queries accumulate as a matrix. In a row of $`\mathbf{A}\mathbf{z}`$, the positions of the coefficients are uniformly distributed. It follows from a matrix Chernoff bound that the sum stays near its mean, and that mean is a small multiple of the Fisher information. The simulator spends a few times the amount the leakage carries, which is far less than an open $`\mathbf{w}`$ would demand.

Until the number of attempts reaches the cap, the argument bounds a forgery by MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, which are the lattice problems of the standard itself. The adder is treated as an ideal rounding, and the customary random-oracle terms are included. Alternatively, the argument can be based on MLWE at other widths, under which the key has a longer lifetime.

## Cost and comparison

The longer lifetime costs the traffic that the adder sends. A fair comparison with helped Whiteout matches the two on loss, counted as the bits lost in the reduction, and on pass rate. [Compared this way](../../code/calc/variants/smoothed_table.py), the smoothed rounding outlasts helped Whiteout under both assumptions. In most settings it sends more bytes for this. For three parties on pair seeds, the gain is smaller and the number of bytes does not go up. The number of extra bytes depends on what the adder is built from: one seed to each set of $`N - f`$ holders, keys shared by small sets of holders, or packed sharing, which puts several values on one polynomial.

Other designs send fewer bytes in small groups and when all parties but one are corrupt. In small groups these are designs that run a rejection test, with parameters sized for the same cap. In the 2 of 3 case with one party corrupt, [Ogive](../test-hidden/ogive.md) sends about the same and has no cap whatsoever, if all three parties stay online.

[A public window](../test-opened/capped-window.md) eliminates the leakage on $`\mathbf{s}_2`$ for a finer rounding. [What a longer cap costs](../across/longer-caps.md) weighs one against the other.

## Limitations

The cap does not go away. Once the count passes it, the leakage grows with each doubling of the count, and in the end plain regression recovers $`\mathbf{s}_2`$. Under ML-DSA's lattice problems, the first thing an overrun invalidates is the argument built on them.

Counting, as in helped Whiteout, requires one honest disk between two batches. Each party writes its shares, seeds and one counter to disk, and that disk must preserve the counter. Where only some parties count a batch and their counters do not merge, no honest disk may ever roll back or fork. This is the case for three parties on pair seeds whose helper does not count, and for sets of at most $`(N + f)/2`$ preparing holders. Among three, a rollback of a signer next to a corrupt party makes room for attempts that no other party counts, and enough of them go past the count at which plain regression recovers $`\mathbf{s}_2`$. When there are more holders, the remaining honest counters limit the total, though not to the cap. One false counter, coming from the coordinator or from one corrupt party, puts an end to the key.

Seeds stay stored after use, so any $`f + 1`$ disks open $`\mathbf{w}`$ for all recorded batches, even for a larger $`T`$. When the key is shared on a polynomial of degree $`f`$, those disks reconstruct the key. At degree $`T - 1`$, part of a spent key's margin is lost.

The argument leaves copied memory aside. Alongside $`T - 1`$ corrupt signers, a copy of one signer's memory discloses the key. Corruption is static in the model, and quantum queries are not considered.

Each batch involves all $`N`$ holders. A batch is used by one signer set and resides in memory. The count could be kept by more than $`(N + f)/2`$ parties, with less noise, but the adder needs $`2f + 1`$, so this is an improvement only where $`N \gt 2f + 1`$ ([a sketch](../../proofs/smoothed-rounding.md#2-the-protocol), Table C).

Aborts are not identifiable. Because an attempt can fail after it is released, one approval may lead to several signatures.

The keys are generated by a dealer, which checks $`\mathbf{s}_2`$ and resamples every matrix with a row that vanishes in some NTT slot. With no dealer, each party would sample its piece of the key following [Flurry's key generation](../../specs/flurry.md#4-key-generation), redraw it until it passes the check, and reject such a matrix. In that case one honest piece is the target, and the rest are known shifts ([a sketch](../../proofs/smoothed-rounding.md#3-model-and-lemmas)).

## Related work

Externally, this signer matches the one in [Raccoon](https://eprint.iacr.org/2024/1291): noise on $`\mathbf{w}`$, a rounding, and no rejection.

[TALUS](../published/published-stock.md) adds up local nonces and caps its key without putting noise on $`\mathbf{w}`$. In a sum, the high bits depend on the carries out of the low bits, and TALUS gets $`\mathbf{w}_1`$ by a secret computation of those carries. Before the message, it filters out nonces near a boundary. It does so for correctness and makes no secrecy claim for this step (section 4.2). The same filtering would not help here, because dropping nonces leaves an empty zone around each boundary, and the two edges of that zone leak what the boundary leaked.

Noise before a secret rounding appears in [Quorus](https://eprint.iacr.org/2025/1163) as well, paired there with secret tests.

For the Gaussian hints we use those of [Kim et al., 2023](https://eprint.iacr.org/2023/623). The Rényi step is the one in [Bai et al., 2018](https://eprint.iacr.org/2015/483), with the high order from [Prest, 2017](https://eprint.iacr.org/2017/480).

Leakage is accounted for in related ways by three earlier results:

- [Alwen et al., 2013](https://eprint.iacr.org/2013/098) (Lemma 3.3, sketched in section 1.1) count against a rounding only the few positions that cross a boundary. Their unit is bits of entropy, and they work at a modulus that grows with the number of samples.
- In [Cohen and Lyu, 2023](https://arxiv.org/abs/2302.11044), a boundary wrapper assesses a private test by the probability of its less likely outcome.
- [Grama and Nussbaum, 1998](https://arxiv.org/abs/2412.15057) match one-bit observations of a smooth function, with probabilities bounded away from 0 and 1, to Gaussian observations. Their global bound on the distance shrinks only as a small power of the number of observations (Theorems 3.7 and 3.8, section 4.4).

Key recovery from leaked bits appears in other work:

- [Bashiri, Geuenich and Mittmann, 2026](https://eprint.iacr.org/2026/580) recover a key from noisy single bits of the nonce, as leaked by an implementation.
- [Azevedo Oliveira et al., 2025](https://eprint.iacr.org/2024/1373) recover $`\mathbf{t}_0`$ using inequalities that signatures reveal.

Security proofs that hold despite such leakage appear in other work:

- [Lyubashevsky, Nguyen and Seiler, 2021](https://eprint.iacr.org/2020/1448) let a proof leak one sign bit of a one-time secret, assuming an extended form of MLWE.
- [Wang, Lai and Liu, 2024](https://eprint.iacr.org/2023/826) derive the hardness of MLWE under linear leakage from search MLWE.
