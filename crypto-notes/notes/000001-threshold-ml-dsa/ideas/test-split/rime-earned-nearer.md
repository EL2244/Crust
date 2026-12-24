# Earned responses on a menu

[Earned responses](rime-earned.md), called the base scheme below, is extended on this page to 17-of-25 signing with sixteen corrupt parties. The extension uses a key that carries one parameter set for each size of signing set. Five changes are gathered: one for signing sets larger than 17, and four for sets of exactly 17. The second half applies the construction of [keys on small groups](../test-hidden/glaze-group-keys.md).

## The base scheme

Under the base scheme, a signer has a short vector, its *key piece*, for every signing set that includes it. This vector is the signer's part of the key for that set. If every co-signer of a signer is corrupt, they know everything except this piece, and nothing else is left to hide the key from them.

An attempt uses one nonce with one challenge. A signer's response in it is the nonce plus the challenge times its key piece, and that product is the *shift*. A local rejection test runs before the response is released, and it accepts only when the response reveals nothing about the shift. Signing uses neither MPC nor a preprocessing pool, and keeps no counter across the key's lifetime.

An attempt ends in a signature only if all signers accept. If every one of 17 signers accepts once in $`M`$ tries, they all accept together once in $`M^{17}`$. Failed attempts cost messages, with the consequence that traffic grows exponentially in the shift that each test hides. Because of the same exponent, a 5% reduction in $`M`$ more than halves the attempt count.

The changes listed next shorten the shift or loosen the test.

The security argument, as for the [variants limited in attempts](../test-hidden/glaze-sized.md), covers $`2^{44}`$ attempts by each party, which are not counted, under static corruption. The verifier is ML-DSA-87 unchanged, and only the key is narrower. That key is shaped like a category 5 key, yet its estimated security for one run of key generation is at least that of ML-DSA-65 and less than category 5.<sup>[estimated](../../proofs/glaze-narrower-key.md#4-how-narrow)</sup> For the signature distribution the assumptions are MLWE with continuous (Gaussian) errors at the key's widths (rung 3 in [the ranking of assumptions](../ground/assumptions.md)) and SelfTargetMSIS. For the mechanism that computes it, the assumption is rung 1.

## One more signer

When sixteen parties are corrupt, a signing set of 18 includes at least two honest signers. The gain comes in two forms.

**Shorter key pieces.** What the corrupt parties lack is held jointly by the two honest signers, and so a key piece has to cover only half of the hidden key. Each key piece also has a component that the argument grants to the corrupt parties, and that component shrinks less. With both counted, a key piece's variance drops by two fifths ([Table A4](../../proofs/rime-earned-nearer.md#larger-groups-on-chained-seeds)).

**Masked sums.** The base scheme already masks the responses it sends, so no honest response can be seen individually, only the sum of the honest ones.

The reason this matters is how a rejection test behaves deep in the tail. There the test has to clip its acceptance ratio at 1, which leaves the distribution of accepted responses short of some probability mass: the *clipped mass*. When a response is seen individually, the argument loses an amount proportional to that mass. In a sum, the nonce of either honest signer smooths what the other's test clipped. The loss is now the clipped mass averaged under that smoothing (a second moment). Being much smaller, it leaves room for a looser test.

There is a small gain for sets of exactly 17 as well. For a set of 17 to have a single honest signer, it must contain all sixteen corrupt parties. Nine sets are like this, one for each honest party, and only there does the argument pay the full cost of a response seen alone.

**Parameter table.** The correct length for a key piece now varies with the signer count. In response, the key holds a table, the *menu*, listing one parameter set, or row, per size of signing set. The coordinator contacts each party present and indicates the row. A signer keeps to that row throughout the session and refuses a set of another size, since in a set smaller than its row the tests [leave part of the hidden key untested](../../proofs/rime-earned-nearer.md#more-signers-than-the-threshold). Each row earns its own credit, the balance in memory that attempts raise and responses spend. The worst row sets the security bound.

## Exactly seventeen

With eight parties absent, a signing set can include just one honest signer, and the change above helps only slightly. Most of the gain comes from four other changes.

**Chained seeds for larger groups.** The design in [keys on small groups](../test-hidden/glaze-group-keys.md) gives each small group of parties a shared seed and derives the key pieces from those seeds. The larger the groups, the shorter the key pieces, but each group needs a distinct seed, sent during key generation.

Chaining keeps this burden small. The seed of a group is computed by hashing the seed of the group obtained by removing one member, and a public rule fixes which member that is. The seed is sent to that member and to no one else. Sending seeds to all receivers, omitting the hash or leaving the group out of its label each [gives the key away](../../proofs/rime-earned-nearer.md#larger-groups-on-chained-seeds).

With three parties, numbered 1, 2 and 3, party 2 hashes its seed into the seed of the pair {2, 3} and sends the result to party 3. Parties 2 and 3 then hash the pair's seed into the seed of the triple, which goes to party 1. The hash hides the pair's seed from party 1. A party stores its seed and the seeds sent to it, between a fifth and a quarter as many strings as without chaining, and recomputes the others. With chaining, groups of six cost approximately what groups of five cost without it ([Table A4](../../proofs/rime-earned-nearer.md#larger-groups-on-chained-seeds)).

**Checking the key on all sets.** If no check is made, the argument must account for the worst key that key generation could output. A check by sampling, run during key generation, wins back most of this loss. A party is in 735,471 sets of 17 and holds as many key pieces, all of which it tests against sampled challenges. Because the samples are public, one vectorised program checks the key pieces in batches of 32. Short key pieces call for fewer samples than long ones.

**A larger pool of offsets.** ML-DSA rounds the commitment into cells, and when a commitment is near a cell boundary the signature must include a hint. The coordinator moves each commitment off the boundaries by shifting it with one of many public offsets. Fourier transforms let it try $`2^{22}`$ offsets, up from $`2^{16}`$. In a pool that large it finds an offset that leaves fewer hints, and with fewer hints the noise can be wider.

There is also a smaller change. In each attempt a hash chooses one of the better candidate challenges (for instance, one of the top 13 out of 16), after which the chosen challenge must pass a public test. Because a *ranked selection* sorts the candidates that would fail that test to the end of the order, candidate lists can be longer. The two changes together cut the bytes sent at 17 of 25 by 12 to 19%, with the offsets accounting for most of the saving. The figure is taken from a model of the hints and has not been measured.<sup>[estimated](../../code/calc/variants/earned_nearer_shorter_attempt.py)</sup>

**Shaped nonce.** All shifts are multiples of the key piece, and the test clips along those multiples. That is why, as in [shaped Rime](rime-shorter.md#further-optimisations), the nonce is made slightly wider along them. To each nonce the signer adds its key piece multiplied by a fresh, small, secret polynomial, called the *multiplier*, and the test compensates for the added width. The gain is largest once a key check has been done. Rows that rely on masked sums take no multiplier, since no bound is known for the two steps together, and [the proof](../../proofs/rime-earned-nearer.md#a-shaped-nonce) takes the samplers at a real centre, which this nonce needs, as a premise.

## Comparison with Glaze

Glaze is the competing option at 17 of 25 when sixteen parties are corrupt. It runs one joint test on checked inputs in place of the many local tests, and this makes its number of attempts grow more slowly with the number of signers.

When a signing set is used only once and has exactly 17 signers, the Glaze form to compare with is the first signature of [Glaze with commitments by one sample](../test-hidden/glaze-lasting-samples.md). [Graupel](../test-hidden/graupel.md) is on rung 4b. It sends a great deal less than either and is compatible with the standard ML-DSA-65 verifier.

A further difference is lifetime. [Glaze on groups of five](../test-hidden/glaze-group-keys.md#the-joined-form) lasts for $`2^{64}`$ signatures.<sup>[proof](../../proofs/glaze-groups.md#4-the-theorem)</sup> In the design here, $`2^{44}`$ attempts correspond to $`2^{37}`$ to $`2^{39}`$ signatures at exactly 17 signers.<sup>[computed](../../code/calc/variants/earned_nearer_costs.py)</sup> [Glaze on a menu](../test-hidden/glaze-menu.md) is the Glaze form for the same $`2^{44}`$ attempts.

Local tests gain most from the first one or two parties above the threshold that join in signing, and their rows grow lighter with each further one.

## Lower bound

[A bound on proofs](../../proofs/lower-bounds/reject-earned.md) constrains one class of designs. Within that class the nonce pieces are fresh and Gaussian, the signers have equal shares of the nonce's variance, the key pieces have one length and make up an exact linear sharing of the key, and no key check is run. The argument relies on the standard simulator. This simulator samples the accept bit of each honest signer (whether its test passed), draws every released response from a centred Gaussian, and handles both through Rényi divergences at one order. The low bits $`\mathbf{t}_0`$ of the public vector are taken to be independent of the hidden key. Once offsets or a centred row depend on the matrix, this independence becomes an additional premise.

The bound is not an attack. Its floor lies well beneath the rows here, which in any case fall outside its class because they use shaped nonces, grids and sessions. The same is true of kept pieces, of joint tests and of having more signers than the threshold.

With unequal key pieces the bound drops. Even so, a search over three classes at 7 of 10 and 17 of 25 that began from unequal key pieces ended up back at the equal split.<sup>[computed](../../code/calc/variants/earned_nearer_larger_groups.py)</sup>

## Limitations

- The worst case is exactly 17 signers, and corrupt signers go unidentified. If eight parties are absent, the row for 17 is forced, and a single corrupt signer can cause every session it joins to fail without being identified. [Forced draws](rime-forced.md) make each failed session end either with an identified party or with bad luck at almost the honest rate. These need a dealt key, a public bulletin board and an honest coordinator, and even with them a refusal to join or approve is not attributed.
- The key is protected by the masks. For rows with 19 or more signers, and for 18 when there is no key check, the argument provides no bound on an individual response viewed in isolation, at the Rényi order of [the menu](../../proofs/rime-earned-nearer.md#more-signers-than-the-threshold). On the key of [earned responses](rime-earned.md) on small groups, a single leaked pairwise mask key combined with the stored state of the sixteen corrupt parties recovers the signing key after between two and six released responses wherever small denominators reach the range of the key. That condition holds for 76% of pairs and coalitions at 7 of 10 and for 77% at 17 of 25. At 7 of 10, almost all the remaining pairs and coalitions yield to least squares over at most 91,000 responses, while at 17 of 25, 9% remain unreached.<sup>[measured](../../code/experiments/attacks-earned/tests/earned_responses_masks.rs)</sup>
- The key check is lengthy and runs before the key exists. Every party waits on it, and the run is ended by a crash, a failed check or a single corrupt party. With each doubling of the number of runs, a bit is lost, so key generation counts its runs on disk.
- A long-term seed has to be erased. From a single seed a party derives both its identity key and its ML-KEM key for key generation. With a recording of key generation and the state of the sixteen corrupt parties, that seed discloses most of what its party hides, and with some sets of corrupt parties it is [enough to recover the key](../../proofs/rime-earned-nearer.md#larger-groups-on-chained-seeds).<sup>[computed](../../code/calc/security/attacks-earned-nearer-lasting.py)</sup>
- The commitment to a shaped nonce comes early. From the first round its session is tied to one signing set. Leaked multipliers, combined with the signer's responses or nonces, expose that signer's key piece. Leaked nonces that were accepted but never answered expose it with no multiplier, given $`2^{27}`$ to $`2^{30}`$ of them.<sup>[measured, scaled](../../code/calc/security/attacks-earned-nearer-shaped.py)</sup>
- At exactly 17, signing takes a signer 0.5 to 2.9 s of one core.<sup>[estimated](../../code/calc/variants/earned_nearer_costs.py)</sup>
- At these widths the MLWE instances [differ widely from those of any standard](../test-hidden/glaze-narrower-key.md#limits).
- This design inherits the limitations of [the base scheme](rime-earned.md#limits) and of [its key](../test-hidden/glaze-group-keys.md#limitations). A single party can keep a veto that stems from key generation, and a process that is cloned loses its share. [Quantum random oracle queries and several descriptions](../../proofs/rime-earned-nearer-properties.md) (records of parties, their keys and the parameter table) are each covered, and their combination is open. At an equal margin, [adaptive corruption](../../proofs/rime-earned-properties.md#the-five-changes-under-falls) roughly doubles the bytes when the prices for the wider pair $`(0.7, 0.5)`$ are used. [The margins](../../security/margins.md) list no price for that pair itself. With the original widths, the rows at two bits hold the security level against as many as 14 such corruptions.<sup>[computed](../../code/calc/variants/earned_adaptive_nearer.py)</sup>

## Related designs and credits

[Fewer rounds at FROST's corner](corner-rounds.md) gives up bytes to save rounds. Tests under masks are also loosened by [the all-live signer](all-live.md) and by [Rime on a ramp](rime-wider.md), at the worst challenge. The key pieces of [Glaze with more signers](../test-hidden/glaze-more-signers.md) are shorter, and Glaze checks every signing set beforehand.

The chained seeds also appear in [the file on few vectors](../../proofs/lower-bounds/few-vectors.md#3-few-seeds), and the seeds are modelled on [sequential key derivation](../../references.md#aki03). The masks are the ones used in [Threshold Raccoon](../../references.md#raccoon-t). Local tests on short pieces originate in [Finally!](../../references.md#finally), and [Mithril](../../references.md#mithril) adapts that work to ML-DSA.
