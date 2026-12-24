# Seeds without unique signatures: requirements and lower bounds

Three questions are taken up here: what a consensus protocol draws from the uniqueness of BLS signatures, why ML-DSA cannot provide that uniqueness, and which lower bounds any substitute seed must meet. In brief:

- A seed should come within reach of the corrupt parties at exactly $`f + 1`$ honest votes, neither sooner nor later.
- No unique seed can come from values that the parties draw independently from their keys.
- If the seed is to open at a quorum, every share must be bound by public data. The share of a party that missed the set-up must be fixed by others, delivered to it in secret and bound.
- A post-quantum design with short votes for any view, checked against data fixed once, is left open. The end of the page treats the relaxations that can be achieved.

## Background

Lacking a nonce, a BLS signature is a function of the key and the message. Consensus is organised into *views*, each of them a slot during which a leader proposes a block and the parties vote. A threshold BLS signature on a view number is then a random value that every quorum computes identically and that cannot be biased. It amounts to a beacon built on a unique threshold signature ([Cachin, Kursawe and Shoup, 2000](https://eprint.iacr.org/2000/034)). [Commonware's Simplex](../chain/commonware.md) puts one 48-byte share in each vote and combines the shares into a *seed* for leader election and for applications. The same value is also the decryption key in identity-based encryption, and that enables a timelock to any future view. One key covers every view, and there is no precomputation.

ML-DSA signatures lack this uniqueness. Under one key a message has a great many valid signatures, as many as there are nonces that pass the rejection test. The choice among them belongs to the party that completes a signature. A signer that holds the whole key in this way secures its preferred outcome, one of 8, in each of 48 views.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup>

A [presigned signature](seeds-from-one-key.md) leaves no such choice. The group signs the view number once, before the view, and the response stays shared until that view arrives. Each vote then includes a share of that response. Little is gained by presigning, since those shares must still be checked separately, as the shares of any shared random value would be. The approach that does succeed is to prepare in advance what the key cannot produce on demand.

## Requirements for a seed

Out of $`N = 3f + 1`$ parties, $`f`$ may be corrupt, and a quorum consists of $`N - f`$ votes. A block that gathers a quorum of votes is *notarized*, and the votes form its *certificate*. Each party extends its vote with a *field* for the seed, made of additional bytes that the party computes locally and non-interactively. A field passes if it satisfies the scheme's check; the form of that check depends on the design. The requirements are as follows.

- *Uniqueness:* every choice of $`N - f`$ passing fields results in the same seed.
- *Secrecy:* before enough honest parties have voted, the seed appears random.
- *Completeness:* any honest party can produce a passing field, even one that was offline during the set-up.

### The release point

There is a definite number behind "enough". That number is the *release point*, the count of honest votes after which the corrupt parties are able to compute the seed. Its largest possible value is $`N - 2f = f + 1`$, because with that many honest votes the $`f`$ corrupt shares complete a quorum.

It should not be set any lower. An example with $`N = 4`$, $`f = 1`$, a corrupt leader and a release point of 1 shows why. The leader shows a block to one honest party, collects that party's vote and computes the seed. If the seed turns out unfavourable for that block, the leader shows a second block to the other two honest parties. Those two votes and the leader's notarize a block picked with the seed already known. With a release point of 2, the leader must use up two honest votes before it learns the seed, and the honest party left over cannot carry a new block. Simulated, the substitution wins the leader the seed it prefers in every view when the release point is 1, and in none when it is 2.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup>

For general $`f`$, the substitution succeeds whenever the seed opens at $`f`$ or fewer honest votes, and fails when it opens at $`f + 1`$.<sup>[proof](../../proofs/seed-forms.md#release-point)</sup> With $`N = 25`$, it works for release points of 1 through 8 honest votes and fails at 9.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup> BLS with threshold $`N - f`$ has a release point equal to $`f + 1`$. The dual-threshold coin of Cachin, Kursawe and Shoup demands the same. Such a coin bounds the corrupt parties with one threshold and the shares needed to open it with another. The release point to aim for is $`f + 1`$, the one Figure 1 marks.

[Commonware's documentation of its seed](https://docs.rs/commonware-consensus/2026.10.0/commonware_consensus/simplex/scheme/bls12381_threshold/vrf/index.html#using-the-vrf) observes that the leader retains a small choice even at this release point. Votes on different blocks still open the same seed, as a BLS share signs the view number and refers to no block. The leader can split $`f + 1`$ distinct blocks among $`f + 1`$ honest parties, one block to a party, and compute the seed from their votes. After that it is free to finish one of those blocks or to let the view fail. It gains nothing by showing more than $`f + 1`$ blocks. If the leader bets on one of eight outcomes, its win rate is double the chance rate at $`N = 4`$, and it wins every time at $`N = 25`$.<sup>computed ([script](../../code/calc/security/attacks-seed-leaders.py), [test](../../code/experiments/attacks-varve-freshet/tests/exposure_chain.rs))</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/seed-release-point-dark.svg">
  <img src="../../figures/seed-release-point.svg" width="640" alt="A line of honest votes: a degree-f sharing opens at the first, BLS and our seeds at f + 1.">
</picture>

**Figure 1.** The release point for $`N = 3f + 1`$. With the corrupt parties holding $`f`$ of the $`f + 1`$ points that determine a sharing of degree $`f`$, such a sharing opens at the first honest vote.

## Sources of a view's value

Table 1 of [Naor, Pinkas and Reingold, 1999](https://link.springer.com/content/pdf/10.1007/3-540-48910-X_23.pdf) lists three approximations of a distributed PRF (a function that a quorum evaluates together). In these, the parties respectively combine partial values *algebraically*, hold *many ordinary PRF keys*, and consume a *bounded supply* of shared values. The first two expand a long-term secret; the third uses up fresh material. Threshold signers confront [the same choice](../across/patterns.md) when they make nonces.

### Algebraic threshold PRFs

BLS works in the exponent, and there Lagrange interpolation is exact. Exact algebraic threshold PRFs of this form do not survive a quantum computer, since a quantum attack breaks any exact homomorphism on keys over an abelian group ([Alamati, Montgomery and Patranabis, 2019](https://eprint.iacr.org/2019/608)). Isogeny-based group actions stay exact, yet the parties have to apply a shared key in sequence ([De Feo and Meyer, 2020](https://link.springer.com/chapter/10.1007/978-3-030-45388-6_7), section 3.1).

In the absence of a hard group, each view could release exact low-degree values in a fixed key. Such values [run out](../../proofs/lower-bounds/seeds.md#low-degree-runs-out), since linear algebra derives later values from earlier ones. If all states together hold $`L`$ field elements, linear values last for at most $`L + 1`$ views. Higher degrees allow considerably more views by this count, although multiplying shared values requires interaction or spare parties. Degree-2 values in 6 and in 12 field elements run out after 27 and 90 views, respectively.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup>

The remaining option is noisy algebra. Because a noisy lattice-based distributed PRF is homomorphic only up to small errors, two quorums may round to different values. The *split seed* eliminates these errors by publishing the low digits of every partial value beforehand, which makes all quorums round identically barring rare cases. The seed itself comes from the high digits, which stay close to uniform. [Seeds from one key](seeds-from-one-key.md) describes the construction.

### Many PRF keys

Consider parties that use only hashes and, in each view, hash some of their secrets. When a given hash value is computable by at most $`f`$ parties, the remaining $`N - f`$ form a quorum unable to compute it. Since every quorum has to arrive at the same seed, the seed cannot depend on that value. Values known to fewer than $`f + 1`$ parties cannot contribute.

Yet a value held by many parties frequently has a corrupt holder. A random coalition of $`f`$ avoids every holder of such a value only if it falls entirely among the non-holders, of whom there are at most $`2f`$. The probability of this is at most $`\binom{2f}{f} / \binom{N}{f}`$. For $`N = 4`$, such a value has two or more holders and the bound equals one half. Consequently, unless a view reads roughly $`\binom{N}{f} / \binom{2f}{f}`$ of these values, a random coalition knows all of them and hence the seed. The ratio comes to 2 for $`N = 4`$, 84 for $`N = 25`$ and $`4 \cdot 10^7`$ for $`N = 100`$.<sup>[computed](../../code/calc/seeds/numbers.py)</sup> With 25 parties, the probability that a random coalition knows all of a view's values is 0.91 if the view reads 8 keys and 0.37 if it reads 84.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup>

Covering designs approach this count. Each key goes to a set of $`f + 1`$ parties, and the sets are chosen so that every coalition lacks at least one key. The complements of these sets form a *covering design*. When the parties follow the protocol, covering designs achieve the ratio up to a factor $`\ln\binom{N}{f}`$ ([Benhamouda et al., 2021](https://eprint.iacr.org/2021/1223), section 3.3, following Micali and Sidney). On their own, such keys give no protection against false values, since a corrupt holder can report a wrong value and nothing in the construction detects it. Replicated PRF keys in their basic form cost more, since they assign a key to every set of $`f`$ parties and give it to all parties outside that set. When the holders of every value are fixed beforehand, and nothing is dealt or passed from one view to the next, the only alternative is a set-up that holds fresh entropy for every view.<sup>[Lean](../../lean/LowerBounds/Seeds/Main.lean)</sup>

### A supply of shared randomness

The third source, a supply of fresh entropy for each view, traces to [Rabin's dealt coins](https://courses.csail.mit.edu/6.852/15/papers/rabin.pdf) of 1983. Its basic form has no dealer. In the *low-threshold seed*, all parties share random values at degree $`f`$. A vote conveys one signed share of 26 bytes, and Reed-Solomon decoding weeds out false shares. A dealing has its degree checked, and no individual share is committed or proved.

This construction has a release point of 1, far below the target of $`f + 1`$. The first honest vote opens the seed, because $`f`$ corrupt shares and one honest share are $`f + 1`$ points, and that many points determine the seed. At $`f = 1`$ and $`f = 2`$, a run reads the seed after one honest vote.<sup>[computed](../../code/calc/security/attacks-seed-forms-reads.py)</sup>

An application can win the guarantee back through delay: its draw for view $`u`$ is made from the seed of view $`u + 1`$. With one leader per view and no early votes, an honest party votes in view $`u + 1`$ only after view $`u`$ is certified, and $`f + 1`$ of the votes in that certificate are honest. For this, the sharing must be hiding and binding, and the delay fails at the end of an epoch. No such draw exists for the last view. After the last block is notarized, corrupt parties can read a draw and then end the epoch, so the choice between this draw and none is theirs.<sup>[proof](../../proofs/seed-forms.md#low-threshold-seed)</sup> A simulated bet on one of eight outcomes wins every time with early votes and an eighth of the time without them. There remains the leader's choice among $`f + 1`$ blocks.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup>

### The design space

Figure 2 arranges the designs on a grid. A row says where a view's value comes from, and a column says how many shares open a view. The target is the quorum column.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/seed-space-dark.svg">
  <img src="../../figures/seed-space.svg" width="640" alt="Seeds by the source of a view's value and by the point at which it opens.">
</picture>

**Figure 2.** The space of seed designs. No post-quantum entry fills the BLS cell, algebra that opens at the quorum. Varve, our seed, draws from a table prepared in advance; the alternatives of public dealing and late binding are described with it in [seed-forms](seed-forms.md). HashRand and Silk are published beacons built from hashes. The next section bounds the last row, seeds from the parties' own keys. The checked forms (votes with proofs and the stateless signer) are left to the final section.

## Seeds from the parties' own keys

With a verifiable random function (VRF), the holder of one key can compute, for each input, a unique random value and a proof of it. Post-quantum VRFs are known for a single key. Proof sizes in a 2022 table range from 608 bytes to 40 kB ([Esgin, Ersoy et al., 2022](https://eprint.iacr.org/2022/993), Table 1). The shortest comes from an *indexed* VRF, whose guarantees are modified and which supports $`2^{18}`$ inputs. This section shows that no seed results from combining each party's own VRF values.

The argument places three conditions on each party's value: it reads no message of its view, it is independent of the other parties' values given the public data, and anyone can generate values with the same distribution. Hashes of secrets under each party's name fulfil them, and so, up to pseudorandomness, do VRF outputs. A pairing escapes them at $`N = 4`$, as do values dealt to a party by other parties. Under these conditions the keys cannot agree. Divide the parties into groups, none with more than $`f`$ members. If all quorums must compute one seed, the seed cannot depend on any one group, because some quorum excludes that group, and a seed that depends on no group is public. If instead quorums may arrive at different seeds, the last parties to reveal decide whether to reveal or withhold, and withholding is the same as [rerolling the seed](../across/keys.md).<sup>[proof](../../proofs/lower-bounds/own-keys.md#1-own-keys-cannot-agree)</sup>

By the same rerolling in key generation, corrupt parties can fix $`b`$ chosen bits of the key in about $`2^b`$ runs.<sup>computed ([Moulin](../../code/calc/security/attacks-moulin-unaided-keys.py), [Rime](../../code/calc/security/attacks-rime-runs.py))</sup> For seeds, the parties revealing last secure a bit of their choosing in 0.75 of the views at $`N = 4`$ and in all of them at $`N = 25`$.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup>

The bias this produces is large. Imagine each value used as a ticket, where the lowest ticket in a certificate names the next leader. A certificate is complete with $`N - f`$ votes, so a corrupt leader omits the $`f`$ lowest honest tickets from the certificate it assembles. For the coalition to lose the leadership, the $`f + 1`$ lowest tickets overall must then all be honest. At $`N = 25`$ the chance of this is 1 in 84, for an average stay in power of 84 views. In 1,500 simulated runs the coalition stays for 82 views; when every ticket counts, it stays for 1.5.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup>

In *chained reveals*, each leader mixes a previously fixed value into a running seed. Ethereum's RANDAO mixes in a BLS signature on the epoch number, and the [hash-chain RANDAO](https://eips.ethereum.org/EIPS/eip-8321) draft proposes a hash chain instead. Since a leader may reveal or withhold, a run of $`j`$ corrupt leaders just before a seed is read has $`2^j`$ seeds to choose from ([Alpturer and Weinberg, 2024](https://arxiv.org/abs/2409.19883)). In simulation, runs of 1, 2 and 4 leaders choose among 2, 4 and 16 seeds.<sup>[computed](../../code/calc/security/attacks-seed-leaders.py)</sup> If the running seed draws each next leader without delay, the corrupt share of leaders rises from 0.33 to 0.45 at $`N = 100`$ (0.451 in 60,000 simulated views).<sup>computed ([count](../../code/calc/seeds/numbers.py), [simulation](../../code/calc/security/attacks-seed-leaders.py))</sup>

## Opening at the quorum: share verification and late parties

If a seed is to open exactly at the quorum, two requirements follow. Each share must be checked, and a party that arrives late still needs a way to contribute.

### Verifying shares without a pairing

In BLS a pairing checks each share, but a post-quantum seed has no pairing to use. A sharing that opens at a quorum must have degree $`N - f - 1`$. At that degree a quorum holds no spare share and decoding is of no help, so public data must do the work of the spare shares. Uniqueness, recall, requires that all certificates (all quorums of passing votes) give the same seed. The following argument shows how much the public data must determine.

At $`N = 4`$ we have $`f = 1`$, and a quorum has three parties. Look at two sharings whose public data coincide and whose shares for parties 1 and 2 agree. Elsewhere they may differ. Under the first sharing, have a corrupt party 3 send the share it would hold under the second. Parties 1, 2 and 3 then form a certificate that is honest for the second sharing and opens to the second seed. Applied to the first sharing, uniqueness makes the same certificate open to the first seed, and the two seeds must be equal. Parties 1 and 2 number $`N - 2f`$, and the two sharings were arbitrary ones with the same public data that agree on these parties. Public data and $`N - 2f`$ shares are thus enough to determine the seed.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Short.lean#L73 "LowerBounds.Seeds.ClaimPins, LowerBounds.Seeds.pins")</sup> Here $`N - 2f = f + 1`$, so without such data the seed follows from $`f`$ corrupt shares and one honest share, a release point of 1.

Since the argument assumes uniqueness against unbounded adversaries, a later release point remains reachable in two ways.

- The public data, with $`N - 2f`$ shares, may determine the seed and hide it from bounded adversaries only. BLS takes this option.
- Alternatively, the public data may hide the seed and bind only bounded adversaries, who are unable to find a share of the second sharing that passes. Pedersen commitments work this way. Varve's check values have the same bounded binding, and their hiding holds only against bounded adversaries.

For uniqueness, one hash of the seed would do. A failed check, though, would not say which vote was false, and a collector could do no better than try subsets. Consensus needs more than this. It judges a vote when the vote arrives, and any quorum of passing votes must open the seed. Therefore, and since at this degree the seed changes with each share, each share must be bound by public data under which a second passing share is hard to find. BLS gets this binding from the public key shares, which bind shares for all views at the same time.

### Serving a late honest party

A set-up must finish even with $`f`$ parties silent, and when delay has no known bound it cannot tell whether a missing party has crashed or is merely slow. At $`N = 4`$, the network may hold honest party 4 back until the set-up is over. Later, any quorum must be able to open the seed, and parties 1, 3 and 4 form one. If party 4 holds nothing secret, the shares of parties 1 and 3 are enough, and a corrupt party 3 needs just one vote, that of party 1. The release point is the number of honest votes the corrupt parties need, and it drops by one for each honest party that is left out or whose share is opened in public.<sup>Lean ([count](../../lean/LowerBounds/Seeds/Statement/Short.lean#L159 "LowerBounds.Seeds.release"), [delay](../../lean/LowerBounds/Seeds/Statement/LeftOut.lean#L106 "LowerBounds.Seeds.LeftOut.ClaimLeftOut, LowerBounds.Seeds.left_out"))</sup> For $`N = 25`$ and $`j`$ honest parties left out, the corrupt parties need $`9 - j`$ honest votes.<sup>[computed](../../code/calc/security/attacks-seed-release-point.py)</sup>

Hence the other parties must fix a late party's share, deliver it confidentially and bind it. [Varve](varve.md) provides all three at sizes close to [the lower bounds](seed-forms.md) for hashes, in their models. Resharing suffers from the same delay, an honest party held back until a set-up ends, which cuts [a reshared key](../walls/handover.md) down to $`N - 2f`$ signers.

## Post-quantum threshold VRFs and their relaxations

A *post-quantum threshold VRF* would fill the BLS cell of Figure 2. Such a scheme would have short votes, work for any view, open at a quorum, and check each vote against public data fixed once for all views. We give neither such a scheme nor a bound that rules one out from lattices. There is, however, a barrier. A check of one vote against fixed data that binds the party's share [makes the vote the proof of a weak VRF](checked-vote-vuf.md), for any number of inputs. Among lattice VRFs that accept any number of inputs, that of [Esgin, Steinfeld, Liu and Ruj, 2022](https://eprint.iacr.org/2022/141) has proofs of 10.5 kB (Table 1 states 10.3 KB, counting a KB as 1,024 bytes). The proof in [note 000013](../../../000013-pq-vrf/README.md) is 886 bytes, with a 323 kB key.

### Long votes

If votes need not be short, the cell can be filled. With the noisy lattice PRF of the split seed, a vote can [carry its own proof](self-contained-votes.md) against a fixed key, but votes are long and keys large. In that case uniqueness holds up to rounding: in rare cases a view can have two values.

### Short votes

The designs below keep votes shorter and relax a different requirement.

- Varve drops "any view", with the committee publishing a table covering the views of one epoch.
- The split seed gives up "fixed data". Before the views, each party independently publishes a short value per view, with one zero-knowledge proof for each window of 8,192 views. A party's per-view data are referred to as its *rows*.
- If each party puts the rows of a million views [under one hash root](term-roots.md), the data stay fixed for a term.

Two further designs check rows without a proof system. The committee can [check them itself](checked-seeds.md), either from one module-LWE key or from hashes only. In both cases, any $`f + 1`$ stored shares give the key. [Windows on pair keys](checked-seeds.md#windows-on-pair-keys) are an idea with no long-term key: secrets are dealt in advance, window by window, as the chain runs, and votes in a window wait for a separate agreement among the parties. There too $`f + 1`$ stored records open a window until it closes, and $`f + 2`$ of the listed ML-KEM keys open every recorded window of their listing.

### Unique signatures from stateless signers

With few parties, uniqueness itself can be regained. If a group derives its nonce from the message using replicated PRF keys, one key per set of $`f`$ parties as above, the message fixes the nonce and the group releases one signature per message. Hashing its signature on the view number gives a beacon, which a stock verifier, one running FIPS 204 unmodified, checks under one key. This uniqueness is limited to a fixed version of the protocol rules. No verifier can check it. Also, from $`f + 1`$ stolen states one can compute many valid values, and with four parties, two stored states expose the key and all values.<sup>[computed](../../code/calc/security/attacks-stateless-states.py)</sup> This [stateless signer](../test-opened/stateless.md) supports up to roughly 13 parties, with about 1.5 MB sent per view.<sup>[proof](../../proofs/stateless-engine.md#the-beacon-on-gyres-circuit), [computed](../../code/calc/variants/stateless_costs.py)</sup> As with the low-threshold seed, the stateless signer opens at $`f + 1`$ shares, which is a release point of 1: the first honest share opens it. Its key generation is proved safe in a single bound together with signing.<sup>[proof](../../proofs/stateless-engine.md#the-setting-of-key-generation)</sup> A variant [on checked seeds](../test-opened/stateless-seeded.md), offered as a sketch, may abort and needs every party to respond.

The same approach appears in three other signer designs. A variant [based on local nonces](../test-hidden/stateless-local.md) receives its keys from a dealer. The distribution of its signatures relies on module-LWE with distributions or sizes that differ from ML-DSA-65's. [Stateless Yedoma](../test-hidden/exact-stateless.md) outputs signatures distributed as the standard signer's and scales to 25 parties with a dealt key. With packed votes, its seed starts opening at the first honest vote.<sup>[sketch](../../proofs/exact-stateless.md#4-the-theorems)</sup> [Stateless Frazil](../test-hidden/frazil-stateless.md) is a sketch that should reach the same 25 parties with a dealt key.

In stateless Yedoma and stateless Frazil, a seed is opened by releases, each release being a vote or a point in a test of the response. Frazil's seed stays uniform until $`f + 1`$ honest parties, in addition to the $`f`$ corrupt ones, have approved its release. This holds if a party releases a point of the response, or of a test of it, only once it has itself approved and holds tags from $`2f`$ others.<sup>[sketch](../test-hidden/frazil-stateless.md)</sup> The [idea page](../test-hidden/frazil-stateless.md) describes the votes this requires, which are unpacked and hidden under a sharing of zero of degree $`2f`$, each with a tag for each other party.

## Related pages

- [Varve](varve.md), the seed drawn from a per-epoch table, along with [the alternatives](seed-forms.md) of public dealing and late binding.
- [Seeds from one key](seeds-from-one-key.md), the split seed, and [a committee-checked variant](checked-seeds.md).
- [Timelocks](timelocks.md), with [Varve keys](varve-keys.md).
- [The lower bounds](../../proofs/lower-bounds/seeds.md) and [further arguments](../../proofs/seed-forms.md).
- What a chain does with [no seed](../chain/vote-lists.md#limits).
