# Glaze with more signers than the threshold

If more than $`T`$ parties sign under a single [Glaze](glaze.md) key, every signer's share holds a smaller part of the key, and in large groups the joint rejection test requires many fewer attempts.

At a given threshold, Glaze's cost is determined by its worst case, where exactly $`T`$ parties sign. In that case each signer is solely responsible for one entire piece of the key, and the joint rejection test has to make every response independent of that piece. Committees frequently have more than $`T`$ parties on hand. When all of them sign, each piece is divided among several holders, every response contains a smaller portion of it, and there is less for the test to conceal. Nothing changes in the key, and what the verifier sees is one standard ML-DSA-65 signature, as before. Glaze's assumptions apply without modification, and the corruption bound is the same: $`T - 1`$ statically corrupt parties, with an untrusted coordinator.

## Shares with exactly $`T`$ signers

A Glaze key is the sum of pieces $`\mathbf{s}_U`$, indexed by all sets $`U`$ of $`T - 1`$ parties. The piece $`\mathbf{s}_U`$ is held by every party not in $`U`$, which gives each piece $`N - T + 1`$ holders. Within the signing set $`S`$, a signer responds with its share of each piece it holds, where every piece is divided equally among those of its holders that sign:

```math
\text{share}_i = \sum_{U \not\ni i} \frac{\mathbf{s}_U}{\lvert S \setminus U\rvert}.
```

As an example, consider the 2-of-3 case with parties $`a`$, $`b`$ and $`d`$, each missing the piece named after it. When $`a`$ and $`b`$ sign, $`a`$ is the only one of them holding $`\mathbf{s}_b`$, which makes its response $`\mathbf{s}_b + \mathbf{s}_d/2`$. With all three signing, its response becomes $`(\mathbf{s}_b + \mathbf{s}_d)/2`$. Measured in units of a single piece's variance, the variance of its share drops from 5/4 to 1/2.

The same holds at any size. When exactly $`T`$ parties sign, $`i`$ is the sole member of $`S`$ holding the piece $`\mathbf{s}_{S \setminus i}`$. This piece is what remains hidden when all other signers are corrupt, which requires it to be hard in isolation.

In addition, the Glaze key contains noisy sums of pieces, namely the *estimates* from [group estimates](../test-split/rime-wider.md). From its share, a signer subtracts a public combination of its estimates, and the difference is its *rest*: the portion its test has to conceal. When exactly $`T`$ parties sign, the estimates cannot eliminate the piece with a single holder, and the rest stays large.

## Signing with $`T + e`$ parties

Consider a signing set of $`T' = T + e`$ parties. Each piece then has at least $`e + 1`$ holders in $`S`$, none answering for more than $`1/(e + 1)`$ of it, and the estimates remove most of the remainder. The rest is therefore smaller. The number of *attempts* (an attempt being a single nonce paired with a single challenge) grows exponentially in the Glaze exponent, which is about $`9.5\sqrt{T}B`$ and scales as $`T`$ times the standard deviation of a rest. Consequently, in large groups, adding even a single signer cuts the number of attempts sharply.

## Weights and parameter sets

The joint test acts on *scores*, one contributed by each signer, and passes if their sum lies inside a window. Every score is padded to a public length $`B`$, which is determined by the parameter set for the given key and number of signers. A rest is hidden by the padding only when its length does not exceed $`B`$.

For this reason, the weights of the combination mapping a share to a rest are integers, fixed prior to key generation for each set permitted to sign, and key generation verifies the rest of every party in every such set. Each size of signing set that may sign has a parameter set of its own ([in Glaze's proof](../../proofs/glaze.md#larger-rows), and [with the cheaper components](../../proofs/glaze-variants.md#the-rows-and-their-checks)), and a size with none does not sign. A check done for one set does not cover any other, and a signer uses a rest and the values that the check gave for it only for the signer set and parameter set under which they passed.

The weights must not be chosen by the coordinator at signing time. Any rest not checked during key generation may exceed $`B`$, and if it does, the honest test fails to hide it. Checking the rest during signing would not help, because whether the check passes depends on the secret key, and the outcome leaks information about that key.

## Security proof

[The argument](../../proofs/glaze-variants.md#more-signers) runs as for Glaze, and the lemma on rests below is also [in Lean](../../lean/Glaze/Statement/Larger.lean). Fix a set $`U^\ast`$ of $`T - 1`$ parties that contains all corrupt parties, and write $`H = S \setminus U^\ast`$ for the set of honest signers, which has at least $`e + 1`$ members. Each piece other than $`\mathbf{s}_{U^\ast}`$ is held by some party in $`U^\ast`$, while the honest signers collectively answer for all of $`\mathbf{s}_{U^\ast}`$:

```math
\sum_{j \in H} \text{rest}_j = \mathbf{s}_{U^\ast} + (\text{terms that the proof gives to the adversary}).
```

Besides the key check, the Glaze lemmas on the test invoke this fact about rests and no other, and it holds without assuming $`\lvert S\rvert = T`$. The existing simulator samples the sum of the honest responses for any number of honest signers. For any $`T'`$, at most $`T - 1`$ of the parties in $`S`$ are corrupt. The level of the test is chosen for $`T'`$ scores, and in a few counts $`T'`$ replaces $`T`$.

One step needs more work. Glaze signers consume a *pool*, material prepared in advance for the joint test. When $`T' \gt T`$, each session includes at least two honest signers, and the proof has to show that their views of the pool agree. The Glaze lemmas on the pool prove exactly that, however many honest signers there are. If a parameter set also brings in the cheaper components of Glaze and a centred row, the argument is [a sketch](../../proofs/glaze-variants.md#more-signers).

## Checking proofs on a ring

A Glaze signer checks the proof of every other signer before it answers, so if all $`N`$ parties signed, each would check $`N - 1`$ proofs. Not all of these checks are needed.

Signers send their responses under pairwise masks. Each pair derives its mask from a *label*, its view of the session. The masks cancel only if all honest signers have answered under one label. As one honest refusal blocks the release, a corrupt signer's proof need only be checked by one honest verifier.

The signers are placed on a ring in index order, and each checks the proofs of the $`f = T - 1`$ signers that precede it. Any corrupt signer has at most $`f - 1`$ corrupt companions, and hence some signer among the $`f`$ that follow it is honest.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-ring-dark.svg">
  <img src="../../figures/glaze-ring.svg" width="640" alt="Seven signers on a ring, three of them corrupt and in a row. With three verifiers the proof of the first cheater reaches an honest party, and with two it does not.">
</picture>

**Figure 1.** Arrows mark who checks party 1's proof, and jagged parties are corrupt. Three verifiers detect a run of three corrupt signers, and two verifiers do not.

The coordinator gathers the scores into a list. It could give each signer a list that is false only in entries that signer leaves unchecked. To rule this out, the label hashes the list of scores in its entirety, along with the pool, the message, the commitments and the attempt number. Every signer has two values in the list: its score as sent, with its share of the test's secret exponential variable $`E`$ added, and its share of the *link*. The link, a masked value that is opened in the pool, binds the claimed shares of $`E`$ to the shares the MPC produced. A signer refuses a list unless it holds exactly one entry for every signer, in order, because an extra entry would disable the test. Beyond this, it checks its own entry and confirms that the link's shares sum to the opened value and that the scores sum into the window. It needs exactly one reply from each of the $`f`$ signers that precede it, and checks each proof against that signer's entry in the list. When the honest signers all answer under one label, they all hold the same list. In that list the honest entries are correct, each corrupt signer's entry carries an accepted proof, and the sum the test ran on was the correct one. In every other case each answer stays uniform. No round is added, and the bound acquires one term for a collision of labels ([Lemma V](../../proofs/glaze-variants.md#fewer-verifiers-for-each-proof)). Neither the count $`f`$ nor the order may be taken from the request: $`f`$ must come from the key's description, and the order from the signer set.

## Availability and cost

The saving requires that every party in the chosen signing set be present and behave honestly. False commitments and responses do not identify any party. A signing set of all $`N`$ parties includes every corrupt party, and any one corrupt party blocks every set that contains it. A random set of 17 out of 25 omits a single corrupt party with probability 8/25, and a random set of 18 with probability 7/25.

The pool is tied to one signer set, and if any signer in that set is absent, the pool goes unused. Key generation must check the rests of every set of every size that may sign. Checking only the sets of size $`T`$ does not suffice. Unforgeability against $`T - 1`$ corrupt parties holds for every size whose parameter set is covered by [the proof](../../proofs/glaze.md#larger-rows). The cost a deployment can count on, however, is that of Glaze with precisely $`T`$ signers.

## Related work

The same observation, that additional signers reduce what each test must hide, appears in [Shorter Rime](../test-split/rime-shorter.md) for the local tests of Rime in a first-order model. In a closely related published scheme, [Celi, del Pino, Espitau, Niot and Prest, 2026](https://eprint.iacr.org/2026/013) treat the case of exactly $`T`$ signers by assigning entire pieces to them through a partition that minimises the maximum load.

The number of verifiers and their arrangement in a ring follow [PeerReview](../../references.md#peerreview) (sections 4.3, 5.3 and 5.4), a system that detects faults after the fact. Masks keyed on the view are due to [Espitau, Katsumata and Takemure, 2024](../../references.md#tanuki) (section 2.1) and [Katsumata, Reichle and Takemure, 2024](../../references.md#krt24-static) (section 1.2). In this design they make one honest refusal sufficient. In [Garillot et al., 2021](../../references.md#gkmn21) (section 9), masks are also used to convey the verdict on a proof, and in that scheme all the other signers verify. Reducing the number of verifiers is most useful where corrupt parties are a minority, as in [Glaze on a ramp](glaze-ramp.md).
