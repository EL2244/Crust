# Self-checking votes and verifiable unpredictable functions

As this page shows, a vote that is publicly verifiable against public data fixed in advance, and that fixes its party's part of the seed, is the proof of a verifiable unpredictable function (VUF). In particular, a short post-quantum vote with this property would lead to a VUF with proofs just as short. The result is a barrier rather than an impossibility. [The overview of seeds](seeds.md) has background on uniqueness.

## Setting

On each view, which is one step of consensus, the parties jointly open a random value, the seed. Each party votes on the view, and any $`T`$ of the votes open the seed, which should stay secret until it is opened. Threshold BLS handles this well. Its votes are 48 bytes, and any verifier can check one against the public key of the party that cast it, a key fixed once and for all.

Our post-quantum seeds each sacrifice one of these two properties. Votes in the [committee-checked seed](checked-seeds.md) are short, but check data has to be published before each window of views. [Self-contained votes](self-contained-votes.md) bring their proof with them and need no data published in advance, but their size is measured in kilobytes.

The results below give part of the reason. Whenever data fixed in advance determine what a vote contributes, that vote is the proof of a verifiable function. Once inputs are unbounded, the verifiable functions on lattices or block ciphers that we compare below have long proofs or a large key.

## Pinned votes are VUF proofs

In 3-of-4 threshold BLS, the partial signature from party 2 is a genuine BLS signature under that party's key share. It is the unique value that verifies, and under the assumption of the proof for BLS it cannot be predicted without that key share or the three other partials.

These properties extend to a much wider class of schemes: those whose test for accepting a vote examines only the vote and data fixed before it. The part of a party's vote that affects the seed is that party's *contribution*. A vote *pins* its contribution if it fixes that contribution: no second accepted vote has a different one.

The contribution of each party has to be unpredictable. A prediction of it could be combined with the votes of $`T - 1`$ other parties to open the seed before that party votes, one vote sooner than allowed. The vote shows that the contribution is the correct one. Together these requirements define a *verifiable unpredictable function* (VUF). As in a VRF, the holder of a VUF key computes one output on each input, with a proof that can be verified publicly against the key. The output need not be pseudorandom, but without the key it cannot be predicted on a new input. VUFs underlie unique signatures [[Micali, Rabin and Vadhan, 1999](https://doi.org/10.1109/SFFCS.1999.814584)] and, once their output is hashed, VRFs.

**Theorem.** Suppose each accepted vote pins one contribution, in the sense that the seed is an efficient function of only the public data and the contributions, which are read efficiently from the votes, and that a party with at most $`f - 1`$ corrupt helpers can produce two accepted votes of its own on one view with different contributions only with small probability. Then the public data, the contribution and the vote form a VUF, as its key, output and proof respectively. An adversary that predicts its output breaks the secrecy of the seed, and the reduction loses nothing beyond the scheme's errors and the probability of guessing the seed.<sup>[proof](../../proofs/lower-bounds/checked-votes.md#theorem-1-a-pinned-vote-is-a-vuf-proof); [Lean](../../lean/LowerBounds/CheckedVotes/Statement.lean) for honest parties with one fixed vote per view, no hash oracle and no count of work</sup>

The reduction is short. Equipped with a predictor, it collects the votes of $`T - 1`$ other parties and adds the contribution that the predictor names for the party still missing. It opens the seed from these and checks it against the string that it must distinguish from random.

## Openings that pin

A linear opening pins as soon as the seed is unique. If the votes are combined with invertible weights (Lagrange weights over a field are invertible), distinct contributions could share a seed only through a collision in the seed's hash. So if the seed is unique, the contribution is too.<sup>[Lean](../../lean/LowerBounds/CheckedVotes/Statement.lean)</sup> BLS is one instance. Others are [Varve](varve.md) and both split seeds, which publish a table or rows ahead, on condition that the table or rows are part of the public data. Varve's growing windows, where several views share one row, are outside the argument's scope.

A noisy opening pins nothing: answers that differ slightly round to the same seed, so a party can nudge its contribution and still be accepted.

For this case there is a second theorem. It puts into the public key the states of $`T - 1`$ other parties, the secrets they vote from. The verifier then recomputes their votes itself from static states, with coins taken from a random oracle, and the seed is the VUF's output.<sup>[proof](../../proofs/lower-bounds/checked-votes.md#theorem-3-any-opening-with-the-quorums-other-states-in-the-key)</sup> The theorem's hypotheses add two properties of the scheme:

- Secrecy when $`T - 1`$ parties are corrupt. With a dealt key and static corruption, the usual reduction for BLS gives it for the signature hashed by a random oracle. Varve [achieves it](../../proofs/varve.md#4-secrecy) for states read once its session has been erased and its table is final. For the committee-checked seed it fails.
- Uniqueness when the adversary knows every state. Self-contained votes are left with only about 40 bits of it.<sup>[proof](../../proofs/lower-bounds/checked-votes.md#theorem-3-any-opening-with-the-quorums-other-states-in-the-key)</sup>

## Consequences for vote length

Under the hypotheses of either theorem, a vote checkable against fixed data on any view is a VUF proof. A vote shorter than the proof of every known VUF from the same assumptions would therefore amount to a new VUF.

Besides BLS, we compare two published VRFs for unbounded inputs, and both have long proofs. On lattices, the shortest published one that we know for such inputs has 10.5 kB proofs ([Esgin, Steinfeld, Liu and Ruj, 2022](https://eprint.iacr.org/2022/141)). A block-cipher baseline needs 40 kB ([Buser et al., 2021](https://eprint.iacr.org/2021/302)). [Note 000013](../../../000013-pq-vrf/designs/d-lattice/README.md) gives a VRF from module-LWE with proofs of 886 bytes and a key of 323 kB. Our self-contained vote is of comparable size to the published lattice one. It falls under the second theorem only if it has secrecy when $`T - 1`$ parties are corrupt, which is open, and then with uniqueness of only about 40 bits.

The theorems go one way: they do not turn a short VRF into a seed.

## Bounded runs of views

The barrier is a statement about unbounded inputs, and bounding the views weakens it. Public data limited to a fixed run of $`V`$ views, a [term](term-roots.md), leave the VUF with only $`V`$ inputs.

Each party can then commit to the pins of all views in the term under one hash root, with a row of data for every view. A vote bundles its row of check data with a Merkle path to the root. Using the same digests and one value at each leaf, such a vote is a bit longer than an indexed VRF (a VRF on a bounded set of inputs) for one party ([Esgin, Ersoy et al., 2022](https://eprint.iacr.org/2022/993)).

Three ways avoid the path, and all but the first stay within the model of fixed data:

- A stateful verifier. A verifier that remembers earlier votes can work from a single digest, carried along a hash chain. The data it checks against then shift with every view, so they are no longer fixed.
- Signed rows. The path gives way to a signature on each row, if some party can produce one.
- Every row in the key. Publishing all rows ahead is the limiting case of a term: the key holds data for each view, and votes are short.

## Limits

- The result is a barrier and does not prove impossibility. Short post-quantum VUFs have not been shown impossible, and the VRF of note 000013 above has proofs of 886 bytes.
- The derived VUF is a weak variant. Its key comes from a setup procedure, its uniqueness covers only keys made that way, and it may be stateful. In the terms of [RFC 9381](https://www.rfc-editor.org/rfc/rfc9381) (section 3.3), such uniqueness is *trusted*. The VRFs above are unique under any key, so their sizes are evidence and do not set a bound.
- Noisy votes can get around the bound. Suppose an opening is noisy and secrecy holds with only $`f`$ corrupt parties. Then the states of only $`f`$ parties go into the public key, and the derived proof consists of $`f + 1`$ votes. This needs uniqueness to hold against a party that knows all states and alters all $`f + 1`$ votes. The bound on one vote is divided by $`f + 1`$. With 25 parties, 10.5 kB constrains a vote only if it is smaller than 1.2 kB.<sup>[proof](../../proofs/lower-bounds/checked-votes.md#theorem-3-any-opening-with-the-quorums-other-states-in-the-key)</sup>
- The bound limits the proof. It says nothing about the public key, which may be large.
- With a short seed the statement is weak. A 16-bit seed can be guessed, so at 128 bits eight views must be joined into one input and eight votes into one proof, unless the contributions themselves are secret.<sup>[proof](../../proofs/lower-bounds/checked-votes.md#what-it-says)</sup>
- The statements are classical. If secrecy is limited to views fixed in advance, the VUF is unpredictable only on an input that is named first.

## Related work

It is folklore that a partial BLS signature is a unique signature. [Das, Pinkas, Tomescu and Xiang, 2024](https://eprint.iacr.org/2024/198) give a definition of threshold VUFs (Definition 3). Our model's structure already appears in the dual-threshold coin of [Cachin, Kursawe and Shoup, 2000](https://eprint.iacr.org/2000/034) (section 4.3 of the journal version). More sources and related results are listed in [the proof](../../proofs/lower-bounds/checked-votes.md#neighbours).

[The proof file](../../proofs/lower-bounds/checked-votes.md) contains the model, the proofs and the table of published VRFs. It is accompanied by the [Lean development](../../lean/LowerBounds/CheckedVotes/Main.lean) and the [lower bounds on seeds](../../proofs/lower-bounds/seeds.md).
