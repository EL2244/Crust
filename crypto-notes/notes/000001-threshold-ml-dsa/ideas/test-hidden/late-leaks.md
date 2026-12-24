# Late leakage of stored shares in tracked Moulin

In most security proofs for threshold signatures, the corrupt parties are fixed before the game begins. Stored shares leak differently. A backup may be read years after its owner signed, at a time the attacker chooses after it has seen everything else. The generic workaround is to guess, at the start, which set will leak. The loss from this is a factor $`\binom{N}{T-1}`$, or 3 bits for 3 of 5, 21 for 17 of 25 and 89 for 67 of 100.

We show how to remove the guess from [tracked Moulin](moulin-tracked.md). All Moulin variants compute the signature in one circuit, which the parties evaluate as an MPC on shares of the key, and the tracked version is no exception. The tracked version adds one more ingredient. Each party publishes commitments to its share, and later has to prove relative to these commitments that the share it used was its true one. The commitment we propose is binding for every real party, yet the proof can open it to any value. This commitment makes the *static bound* (the bound proved when the corrupt parties are fixed before the game) hold also for stored seeds that leak at any time. The argument is given in sketch form. Still open are a leak during key generation and steps of the static bound itself. Designs are compared on this point in the page on [adaptive corruption](../across/adaptive.md).

## Why a reduction has to guess

A reduction does not know the secret of the public key it embeds, and so it can answer at most $`T - 1`$ requests for shares. Consider public data that *pin* each share. Exactly one value agrees with them, and anyone can check a leaked share against them. Two examples are [FROST's verification shares](../ground/yardsticks.md) and [Rime's images of pieces](../test-split/rime.md). Every share is then determined by the time the key is published. The reduction knows at most $`T - 1`$ of them, yet the attacker is free to ask for a different set. If nothing pins the shares, the reduction can instead wait, drawing each share when it leaks. The setting in Figure 1 is 3 of 5, with two leaked shares. Each share is drawn when it leaks, and every key is still consistent with everything seen so far.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/late-leaks-pins-dark.svg">
  <img src="../../figures/late-leaks-pins.svg" width="640" alt="Five shares of a key at threshold three. If public data pin each share, the polynomial is fixed from the start and a reduction must guess which shares will leak. If commitments can be opened to any value, shares are drawn when they leak, and after two leaks every key still fits.">
</picture>

**Figure 1.** Pinned and unpinned shares, with five shares and threshold three.

In other designs, too, pins make the guess hard to avoid. In Rime's case the loss is [unavoidable](../../proofs/adaptive-rime.md#4-the-guess-is-forced-for-a-uniform-matrix) for a class of reductions. These are the classical, straight-line and black-box reductions that start from non-interactive assumptions and keep the public matrix uniform. A new problem is needed for fully adaptive proofs of FROST ([Crites et al., 2025](https://eprint.iacr.org/2025/1061); [Crites and Stewart, 2025](https://eprint.iacr.org/2025/1001)). Threshold BLS has a tight adaptive proof, which assumes one-more discrete logarithm in the algebraic group model ([Bacho and Loss, 2022](https://eprint.iacr.org/2022/534)).

The public data on shares cannot simply be dropped from tracked Moulin. In the *key step*, which happens whenever a batch of nonces is ready, each party publishes its share of the key minus a mask. The party then has to prove that its true share went into the key step, and without public data that proof could not be checked. That leaves the commitments in place, and they have to be constructed so that they do not pin the share.

## A commitment with many short openings

We want a commitment that no real party can open in two ways, yet which the holder of a trapdoor can open to any value.

Computations are modulo $`P`$, the MPC's prime. ML-DSA itself uses the modulus $`q`$. The share $`\mathbf{a}`$ held by a party is made of 18 polynomials whose coefficients are full-size. They comprise its shares of $`\mathbf{s}`$ and of the product of the key with itself, plus a second sharing of $`\mathbf{s}_1`$ modulo $`q`$.

The public matrices $`\mathbf{B}`$ and $`\mathbf{B}'`$ are derived from a random oracle, apart from an identity block at the start of $`\mathbf{B}`$. An *opening* $`\mathbf{u}`$ is a vector of 240 polynomials with small Gaussian coefficients. The commitment is 24 polynomials long. Its six upper rows contain the share mixed by $`\mathbf{B}'`$, and its 18 lower rows contain the share unmixed:

```math
\mathsf{com} = \mathbf{B}\mathbf{u} + \begin{pmatrix} \mathbf{B}'\mathbf{a} \\
\mathbf{a} \end{pmatrix}
```

$`\mathbf{B}_1`$ and $`\mathbf{B}_2`$ denote the upper and lower rows of $`\mathbf{B}`$. Since the lower rows of $`\mathsf{com}`$ equal $`\mathbf{B}_2\mathbf{u} + \mathbf{a}`$, knowing the opening is enough to read off the share.

The commitment is binding. If $`\mathbf{u}`$ and $`\mathbf{u}'`$ open one commitment to different shares $`\mathbf{a}`$ and $`\mathbf{a}'`$, the lower rows show that $`\mathbf{a} - \mathbf{a}' = -\mathbf{B}_2(\mathbf{u} - \mathbf{u}')`$. Hence the two openings are distinct, and the upper rows imply $`(\mathbf{B}_1 - \mathbf{B}'\mathbf{B}_2)(\mathbf{u} - \mathbf{u}') = 0`$. As both openings are short, their difference is a short nonzero kernel vector of a matrix determined by the oracle. Finding such a vector is the MSIS problem.

Yet the commitment does not determine the share. Counted in polynomials, an opening is ten times the size of the commitment. This makes $`\mathsf{com}`$ almost uniform, and any given share has many short openings. This follows from the regularity lemma of [Lyubashevsky, Peikert and Regev](../../references.md#lpr13) once the width reaches approximately $`2 \cdot 256 \cdot P^{24/240} \approx 2^{13.4}`$, with $`P`$ the 44-bit prime. Openings in [the specification](../../specs/moulin-tracked.md) are drawn with deviation 104,580, close to $`2^{16.7}`$. A trapdoor for $`\mathbf{B}`$ makes it possible to sample one of them.

The commitment doubles as storage for the share. On disk, every party keeps a seed, its *stored seed*. During key generation a party derives its opening by expanding a short string, encrypts that string under its stored seed and publishes the result. When the share is needed again, the seed decrypts the string, re-expanding the string gives the opening, and the share is read from the lower rows.

The proof relies on binding before it relies on the trapdoor.

1. With the honest matrix in place, binding excludes any cheater that opens a commitment in two ways.
2. Next, $`\mathbf{B}`$ is swapped for a matrix with a trapdoor, a switch that relies on 192 uses of one MLWE problem, and uniform values are published in place of the honest commitments.
3. Once party $`i`$ leaks, the proof draws its share, uses the trapdoor to sample an opening for it, and programs the oracle so that the party's string expands to that opening.

Step 3 requires coins under which the Gaussian sampler outputs a chosen value. Such coins are easy to draw when the sampler merely sums values taken from a table. The specification, however, does not prescribe a sampler.

The share is not fixed by anything else. Earlier key steps reveal it masked, and earlier responses reveal it hidden by uniform shares of the nonce. The masks and nonce shares were erased together with the processes that held them, as were the openings of the commitments to them.

Shares have to be fixed early in just one place, key generation. There each party's contribution is checked against a coin tossed jointly by all parties, and the shares must be set before that coin is tossed. With a trapdoor in $`\mathbf{B}`$, though, $`\mathsf{com}`$ fixes nothing. For this reason key generation adds a second commitment, one that is statistically binding. Each party erases its opening of it before the public key exists. With this, the proof can invoke hiding to replace the second commitments of all honest parties, regardless of which of them leak later.

## Identity keys and running processes

The party's *identity key*, with which it signs in its own name, is also derived from the stored seed. Two rules of tracked Moulin open a gap here. A party proceeds to its key step only once all parties have signed one common transcript of the batch, and the parties of a failed batch open their masks so that it can be replayed.

Say an attacker reads a stored seed during a batch. It could sign the transcript as the owner while the owner is opening its masks for a replay, and a key step of some other party would then use a mask already opened. The proof cannot permit this: at the commit round it resamples the hidden values of one party that was honest at the start of the run, and that party may be the one that leaks.

The gap closes with three additions:

1. At its start, each process draws fresh bytes, hashes them into the seeds of this run and no other, and erases them. Provided memory never reaches the disk, the disk then tells nothing about any run.
2. Who takes part is fixed by a signed first message. Only a holder of the identity key can forge it, so the party concerned counts as leaked for this run.
3. The first message names a hash-based one-time signature key derived from the fresh bytes, by the digest of its public key. The party uses this key to sign its transcript once and then erases it, [like a vote key after its term](../chain/committees-and-clients.md). These signatures are also a precondition of the key step, so material leaked later cannot sign a different transcript.

The three additions amount to some extra bytes and one ML-DSA-87 signature for each party in each run.

## Security bound

Once these additions are in place, each run becomes a static game in the proof whose corrupt parties are those that had leaked by the start of the run. A party that leaks partway through a run is still honest for that run, its process running on fresh bytes.

The sketched theorem permits two kinds of event. A seed may leak at any point, and a machine may be taken over while idle, which here means that it holds no prepared nonce, takes part in no run and keeps no secret of an earlier run, not even through the state of its random generator.

The static bound holds, with [additive extra terms](../../proofs/moulin-tracked.md#5-leaks-at-any-time) for hash queries on seeds and for each commitment that the trapdoor opens, as long as at most $`T - 1`$ parties are ever corrupt, leaked or taken over. The static bound already contains the MSIS and MLWE terms. The proof singles out no party as honest in advance and never guesses a leaked set. [The proof of tracked Moulin](../../proofs/moulin-tracked.md#5-leaks-at-any-time) contains the sketch.

## Limitations

The theorem does not extend to a takeover of a running process, live memory and all. A running process holds shares of prepared nonces and the opening of a binding commitment to the key's mask, and along with the key step these determine its share of the key. Two honest parties may also have opened one $`\mathbf{w}`$ on different messages, while the simulator is limited to planting one challenge.

A [sketch](../../proofs/adaptive-gyre.md#6-tracked-moulin) suggests that, assuming erasure and a premise on the proof system, three additional changes free the *core* of the proof from the guess in this case as well, the core being the part dealing with how signatures are distributed. The message of each session carries a one-time signature. The commitment to the key's mask is duplicated, so that the opening of the copy that is shown can be erased. Lastly, the coins of each proof are erased along with its step.

These changes do not remove a loss that grows with the number of signers. When a party is taken over, the rounding error in its nonce share becomes known. Consistency with the responses already seen pins that error to one coset of a fine grid. The proof samples most of the error beforehand and adds a narrow component that moves the sum onto this coset. The factor lost in this step is less than $`1 + 2^{-270}`$. The loss originates in the Rényi steps on samplers and dithers, which are now needed for every honest signer: the static factors $`e^{0.09}`$ and $`e^{0.014}`$ in [the bound](../../proofs/adaptive-gyre.md#the-theorem-for-memory-with-erasure) are replaced by $`e^{0.09T}`$ and $`e^{0.014T}`$, an extra 2.4 bits at 17 signers and 9.9 at 67. The terms incurred at the commit point of each batch, the ring-LWE term included, are likewise multiplied by $`T`$. In these factors $`T`$ is the largest size of a signer set, so if all 25 or all 100 parties may sign together, the Rényi factors cost an extra 3.6 or 14.9 bits in place of 2.4 and 9.9, and the commit-point terms grow to match. Guessing one party that is still honest at the end introduces the factor $`N/(N - T + 1)`$, worth 1.5 bits at 17 of 25 and 1.6 at 67 of 100, and a binomial factor is still attached to the hiding of the second commitments in key generation. The two factors just named vanish if no party is corrupted during a key generation and its mask, openings and coin key are erased when it finishes.

Other limits:

- The design has no refresh, so leaks accumulate for as long as the key is in use.
- The commitments add MSIS and MLWE at [sizes we set ourselves](../../proofs/moulin-tracked.md#1-model-and-assumptions), which places them on rung 3 of [the assumption ladder](../ground/assumptions.md): problems at distributions or sizes that differ from the standards'.
- The committee is fixed in advance, and the proof programs points late, so oracles are classical. A leak inside key generation is [open](../../proofs/moulin-tracked.md#6-what-is-open), as are steps of the static bound.

## Related work

Tracked Moulin puts a trapdoor commitment on the share. [DOTT](../published/published-own-verifier.md), a published design with its own verifier, puts one on the nonce. The technique has two classical forms: Pedersen commitments to shares ([Abe and Fehr, 2004](https://eprint.iacr.org/2004/119); [Das and Ren, 2023](https://eprint.iacr.org/2023/1553)) and oracle pads programmed at a corruption ([Nielsen, 2002](https://www.iacr.org/archive/crypto2002/24420111/24420111.pdf)).

When the majority is honest, shares check one another, and [majority Moulin](moulin-majority.md) accordingly publishes nothing that pins a share and requires none of this. Designs whose public commitments pin the shares suffer the guessing factor $`\binom{N}{T-1}`$ in the hiding of those commitments, and for small committees that is acceptable. Whether the commitment described here can be used instead of theirs turns on where their proofs invoke binding.
