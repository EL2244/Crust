# Varve: a random beacon for consensus from hashes, Shamir sharing and ML-KEM

Varve equips each consensus view with one random seed that stays hidden from the corrupt parties until enough honest parties have voted, a guarantee shared with the seed of threshold BLS. It needs nothing beyond hash functions, Shamir sharing and ML-KEM. Which properties of the BLS seed are matched here is explained in [the overview of seeds](seeds.md).

A chain proceeds in *views* and *epochs*: a view is one round of consensus, and an epoch is a long run of views under one committee. In threshold BLS each view carries a seed, a predetermined value that becomes known only once enough honest parties vote. Varve gets the same effect out of hashes by setting up a row of data for each view before that view begins.

The committee has $`N`$ parties, of which $`f`$ are corrupt, and a quorum has size $`T = N - f`$. While one epoch runs, the next committee fixes a secret polynomial $`P_u`$ of degree $`T - 1`$ for each view $`u`$ of the epoch it will serve, and each party holds one point of it. Voting on $`u`$ publishes the voter's point, and the seed is a hash of $`P_u(0)`$, which can be interpolated from any $`T`$ points. At $`N = 3f + 1`$ the $`f`$ corrupt parties hold $`f`$ points and no more, so the seed stays out of their reach until $`f + 1`$ honest parties have voted, at which point their points and the honest ones total $`T`$. The BLS seed becomes known at the same moment ([release point](seeds.md)).

BLS verifies a share through a pairing, but Varve must make do with hashes to check points, and two problems arise. A quorum of $`T`$ votes brings precisely $`T`$ points and leaves none spare for error correction, so a receiver must check the points separately, and a point can be checked by hashes only if it has been committed in advance. The natural party to commit a point would be its holder, yet the set-up cannot wait for a *late* party — an honest party that is slow while the epoch is being prepared and that is needed later. Three linear techniques solve both problems, and no proof system is involved: random pads chosen by the parties act as the points, each pad is bound by a MAC, and helpers fill in for a late party. The outcome is a public *table*, one *row* to a view, with each row holding the data that votes are checked against. The table replaces the pairing.

The committee builds the table in a *session*, held once every epoch. Within a session each party acts as a *dealer*, sharing random values it has drawn among the others by posting signed messages to a *log* that all parties read. On a chain the log is simply the chain, and a log is *timely* if all parties read one sequence of posts, each deadline is a position in it, and it admits a post only with all its data, and admits every honest post before its deadline.

| Varve | |
|-|-|
| Setting | $`N = 3f + 1 \le 128`$, $`T = N - f`$, one final chain; $`f`$ corrupted adaptively, with erasure |
| A receiver checks | one hash and one linear equation per vote, against the table ($`f + 1`$ of each for a late party) |
| Assumptions | random oracle, ML-KEM-1024 (IND-CCA), ML-DSA; the standards themselves in the [classification of assumptions](../ground/assumptions.md), both for the seed and for the mechanism that computes it |
| Rounds | none in a view; up to ten posts on the log per epoch, and two more where parts of the session travel from peer to peer |
| Bytes | vote 32 B, certificate 544 B (the [seed fields](#binding-pads-by-a-mac-with-a-delayed-key) of $`T = 17`$ votes, which carry their short keys), session 4.0 kB sent per view at $`N = 25`$; 32 B, 2,144 B and 17 kB at $`N = 100`$; all parties present |
| After a deviation | on a timely log the session continues without the dealers that deviated |
| State | a signing key, a 64-byte secret, a durable record of each session joined, and the epoch's table with its join list; the session lives in memory alone |

[Lean](../../lean/Seed/) proves, for an ideal chain, that a table that reached finality with at most $`f`$ corrupt members fixes one value for each row and hands each uncorrupted party, for each row, a seed field that passes the check against that row. It also proves that a seed is secret and unbiased whenever at most $`f`$ parties had their memory read by an attacker during its session ([exposure](#exposure-during-preparation)) and fewer than $`T`$ are corrupt, were read or have voted on it. A [paper proof](../../proofs/varve.md) covers the other claims, among them progress on a timely log. Both proofs assume classical adversaries. The [crate](../../code/varve/) implements the [specification](../../specs/varve.md), and a [refinement proof](../../lean/ties/Refine/Seed/Main.lean) connects it to the model's rounds and, in part, to its bounds. The refinement is conditional on every call of ML-KEM, and every hash that draws values modulo 3329, returning. No bound is placed on the steps of either loop, so a run in which one of them would not end lies outside the claim ([bounds](../../lean/BOUNDS.md#s82)). The costs reported for the crate come from measurement. The premises of these proofs appear under [Security](#security).

## A high threshold from sharings of degree f

Verifiable sharing and error correction are easy at degree $`f`$, for which $`3f + 1`$ points leave redundancy. We exploit this by building a high threshold from sharings of low degree. For every view, each party $`i`$ samples a random *pad* $`x^{(i)}`$ and shares it at degree $`f`$. The view's polynomial is defined by the pads of $`T`$ parties, called the *base*, through $`P_u(i) = x^{(i)}`$. Any other point is a fixed linear combination of these $`T`$ values, and so the parties hold it in shared form without any more messages.

A party $`j`$ outside the base has shared a pad in the same way. The committee opens the *offset* $`o = P_u(j) - x^{(j)}`$. This opening reveals nothing, as the pad is uniform and used once. After this, a party's point equals its pad plus a public offset (zero in the base), and no share has to be sent to any party. The degree-<i>f</i> shares are erased at the end. After that, $`P_u(0)`$ can be recovered only from $`T`$ points (Figure 1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/seed-polynomial-dark.svg">
  <img src="../../figures/seed-polynomial.svg" width="640" alt="The pads of five base parties define a polynomial; a sixth party has an offset, and a late seventh party has helpers.">
</picture>

**Figure 1.** A view with $`N = 7`$, $`f = 2`$ and $`T = 5`$, in which any five points determine the value at 0.

## Binding pads by a MAC with a delayed key

A voter must show that its point is the one it shared. The first case to treat is single values in a large field. The party derives a 32-byte *short key* $`\kappa`$ for the view from its long-term secret and hashes it into a pad and a *mask*, $`(x, r) = H(\kappa)`$. Pad and mask are both shared. When all sharings are fixed, the committee opens a jointly generated coin $`\Delta`$. After that it opens the *check value* of every party,

```math
\chi = r + \Delta x ,
```

a value entered in the view's row of the table. The mask hides the pad. The seed field of a vote is $`\kappa`$. Any verifier can hash it to $`x`$ and $`r`$ and check the equation against the row, and the voter's point follows as $`x`$ plus its offset. The equation is the [information-theoretic MAC](../test-hidden/cover.md) that authenticates shares in dishonest-majority MPC. The one difference is that here the key becomes public after the values are fixed.

A cheating party needs a second key $`\kappa'`$ with a different pad $`x'`$ and $`r' + \Delta x' = \chi`$. If $`\kappa'`$ was hashed before the coin was opened, $`x'`$ and $`r'`$ were already fixed, and one and only one value of the coin satisfies the equation. If the hash is computed after the opening, $`r'`$ is fresh and has to equal one specific value (Figure 2). The argument needs the coin to stay a shared secret until every sharing is fixed. Deriving the coin by hashing the transcript would let a cheater search on both sides, and a birthday collision would need only about $`2^{123}`$ hash calls on each side.<sup>[proof](../../proofs/seed-forms.md#hashed-coin)</sup> [Experiments at small sizes](../../code/calc/security/attacks-varve-hashed-coin.py) confirm the way the number of calls grows.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/seed-check-value-dark.svg">
  <img src="../../figures/seed-check-value.svg" width="640" alt="A short key hashes to a pad and a mask; a coin opens later and fixes the check value.">
</picture>

**Figure 2.** By the time the coin opens, pad and mask are fixed, and the coin determines the check value.

Arithmetic is modulo 3329, the prime of ML-KEM, as [Varve keys](varve-keys.md) require. Pads and masks are vectors of 21 entries (245.7 bits), because one residue modulo this prime is nowhere near large enough for a MAC. The coin, too, is a vector, and $`\Delta x`$ denotes the product of the Hankel matrix $`(\Delta_{i+j})`$ with $`x`$. Whenever $`x' - x`$ is nonzero this product is uniform,<sup>[Lean](../../lean/Seed/Main.lean)</sup> and no extension field is needed.

## Late parties and helpers

A late party $`j`$ was absent while the epoch was prepared. Having shared nothing, it owns no pad and no short key with a check value in the table. Even so, its point $`P_u(j)`$ exists in shared form. Although the polynomial has degree $`T - 1`$, the point is a linear combination of the base's pads, each shared at degree $`f`$, and is itself shared at degree $`f`$ for that reason. Applying the same combination to the base's masks yields a matching mask. Consequently, each present party $`h`$ holds one degree-<i>f</i> share of both, namely $`y`$ of $`j`$'s point and $`y'`$ of its mask. These shares have to reach $`j`$ secretly, in a form that becomes publicly checkable once $`j`$ reveals them.

Prior to the opening of the coin, $`2f + 1`$ present parties take the role of *helpers*. Helper $`h`$ encapsulates a key to $`j`$'s long-term ML-KEM key and, per view, derives from it a short key, a pad $`x`$ and a mask $`r`$, using the same derivation by which a party obtains these values for itself. The helper then publishes both shares, masked by $`x`$ and $`r`$ respectively, as $`o = y - x`$ and $`o' = y' - r`$.

Once the coin $`\Delta`$ is opened, the committee additionally opens, as a complete polynomial, the masked combination of $`j`$'s two sharings (the sharing of the mask plus $`\Delta`$ times the sharing of the point). As a result, $`y' + \Delta y`$ becomes public for every helper; subtracting the values that helper published leaves a check value for its pad:

```math
\chi = (y' + \Delta y) - o' - \Delta o = r + \Delta x .
```

On coming online, $`j`$ decapsulates, derives the helpers' short keys, hashes every one of them to a pad and a mask, and checks the results against these check values. Since no fewer than $`f + 1`$ helpers were honest, no fewer than $`f + 1`$ keys pass, and they are included in $`j`$'s vote. From each key comes one share $`y = x + o`$, and with $`f + 1`$ shares of a degree-<i>f</i> sharing, $`j`$'s point is determined. Because a dishonest helper can contribute nothing but a key that fails the test, none of the ciphertexts has to carry a proof.

## The dealing session

All rows of the table are prepared by the committee in a single session, which is a dealing run on a log. The row for a view contains what votes are tested against, namely the check values, the offsets and the entries of the helpers. The session has eight steps.

1. Join: every party posts fresh ML-KEM and ML-DSA keys for this session under its long-term key. An *attempt* is one run of the session, and a session that stops is run again as a new attempt. A party joins no more than once within an attempt, which a durable record written before the join guarantees. The session's name hashes chain, epoch, committee, parameters and attempt together with the list of joins, keys included, so that parties that restart cannot [open two coins on one mask](../../code/experiments/attacks-varve-freshet/variants/varve-run-without-keys.out). Between the join and the signed root of the table (step 8), a post counts only under the session key, the ML-DSA key posted at the join, so that a party corrupted after its erasure cannot [complain or echo to lagging parties](../../code/experiments/attacks-varve-freshet/variants/varve-late-complaints.out).
2. Deal: for every receiver, a dealer encapsulates a key and expands it into a stream; the shares are sent as differences from these streams. In addition, a single blinded random combination of all the dealer's polynomials goes out in the clear.
3. Check: every receiver verifies its shares against that combination and afterwards either approves or complains. Answering a complaint opens the complainer's share. For that reason a guard allows a receiver to post a complaint only if the check fails again on a second run and the receiver approves $`T`$ dealers.
4. Answer: the dealer responds to a complaint by revealing the 32 bytes from which the complainer's ciphertext is reproduced, after which the test can be rerun by anyone. A dealing is accepted if it has $`T`$ approvals (a quorum) and every complaint has an answer that passes this test.
5. Help: any party whose dealing was not accepted is handled as a late party, for which helpers post their encapsulations and masked shares.
6. Echo: every party signs a single digest covering everything above, then waits until it has $`T`$ equal signatures. This fixes everything before the coin opens and ensures that no mask is ever used with two coins (runs with the echo at [2f](../../code/experiments/attacks-varve-freshet/variants/varve-echo-on-2f.out) and at [2f + 1](../../code/experiments/attacks-varve-freshet/variants/varve-echo-on-2f-plus-1.out) signatures).
7. Open: error-correcting decoding at degree $`f`$ opens first the coin and afterwards the check values and offsets.
8. Erase and certify: during step 7, every party erases the shares and keys of the session, with its session signing key going last. A process that stopped erases too, at a local deadline at the latest and before its party's first vote in the epoch that the table serves. After step 7, $`T`$ parties store the table with the list of joins and sign the root of the table with their long-term keys, and each row is verified against that root via its Merkle path.

A light client does not have to store the table. In Simplex, after seeing a notarization, a party casts a second vote in the view in order to finalize, by which time it has already opened the seed. For this reason the seed is signed by the finalize vote as well (the caller signs, and [`named`](../../code/varve/src/lib.rs) in the crate counts such votes). Since all honest parties on one chain sign one and the same seed, a finalization consists of $`T`$ votes on a single block-and-seed pair. It delivers the seed to any holder of the voters' public keys who also knows the epoch and the domain under which they sign.<sup>[proof](../../proofs/varve.md#3-uniqueness)</sup>

It can happen that an epoch runs past the rows prepared for its views. To cover this, 960 spare rows are assigned to *growing windows* of views, namely sixteen windows of one view, followed by sixteen of two, sixteen of four, and so on up to view $`2^{64}`$.<sup>[computed](../../code/calc/seeds/numbers.py)</sup> Within such a window, a seed is a hash of the view's number together with the value opened by the row. This seed remains unique and fixed in advance, yet it becomes known as soon as its window begins.

## Security

### Uniqueness

A vote's short key is tested against a check value of 21 values modulo 3329. The upshot is that a false key passes with probability $`3329^{-21} \approx 2^{-245.7}`$ on each hash call and that the true points all lie on a common polynomial $`P_u`$.<sup>[Lean](../../lean/Seed/Statement/Session.lean#L362 "Seed.Session.Frame.Claim, Seed.session_claim"), [as two openings of one row](../../lean/Seed/Whole/Main.lean "Seed.Whole.one_value")</sup> For this, at most $`f`$ parties may be corrupt until the chain has fixed the table. After the table's root is final, the keys in votes need no such bound. From then on a signed seed is as secure as the finalization that includes it, which needs all honest voters to be on the same chain.

### Secrecy and absence of bias

The proof shifts $`P_u(0)`$ by an arbitrary amount and shows that this leaves the adversary's view unchanged. For a small instance, $`N = 4`$ gives $`f = 1`$ and $`T = 3`$. The base is 1, 2, 3, and party 4, which lies outside it, has an offset. Party 1 is corrupt from the start, and party 2 has voted. Any amount $`\zeta`$ can be chosen, and with it the quadratic $`g`$ for which $`g(1) = g(2) = 0`$ and $`g(0) = \zeta`$.

If parties 3 and 4 had drawn the pads $`x^{(j)} + g(j)`$ and the masks $`r^{(j)} - \Delta g(j)`$, their check values $`r + \Delta x`$ would come out the same. The polynomial would become $`P_u + g`$. Party 4's point and pad would both shift by one and the same amount, leaving its public offset as it was. Their sharings could be adjusted to match, with party 1's shares left untouched. The adversary's view is identical in the two cases, but $`P_u(0)`$ differs between them by $`\zeta`$. Accordingly, $`P_u(0)`$ is uniform.

In the general case, $`g`$ vanishes on up to $`T - 1`$ corrupt parties and voters, and the sharings leave intact the shares of up to $`f`$ parties that were read before erasure. The transcript shows both sets. In this way the proof covers [adaptive corruption](../across/adaptive.md), the setting where the adversary chooses its victims as the run goes on, with no need to guess the corrupt set. Lean stretches this argument across the session from start to finish, for processes that run against an adversarial log. It reduces ciphertexts to IND-CCA and signatures to EUF-CMA in a game, stronger than the usual one, in which the caller supplies the coins (`Seed.session_hashed`).<sup>[Lean](../../lean/Seed/Main.lean#L109 "Seed.session_hashed")</sup> Freedom from bias follows: while a seed is secret, it falls into a set that the adversary names at most as often as a uniform value does, up to the bound on secrecy.<sup>[Lean](../../lean/Seed/Whole/Main.lean "Seed.Whole.no_bias")</sup> Lean proves this for committees with up to 25 members, and for a set named before any seed is tested.

### Scope of the proofs

Lean proves uniqueness, secrecy and completeness of fields for the session with restarts, equivocation and erasure, for any signature scheme and any KEM that spreads its coins over many keys, as ML-KEM does for all but $`2^{-211}`$ of the functions $`G`$.<sup>[proof](../../proofs/varve-padding.md#6-how-ml-kem-spreads-its-coins)</sup> The proofs work in a model with an ideal chain, honestly generated long-term keys for all parties, a voter's test of the session's name built in, and attempts, committees and one plan (the session's parameters) fixed before the run. The use of Merkle paths in these claims, committees chosen during the run, malformed signed posts, the two rounds in which parts of the session travel from peer to peer (which are not implemented), the step from seed fields to a signed seed, and progress are argued in writing and not machine-checked. Lean leaves the steps of its reductions uncounted. The refinement proof relates the crate to the model's rounds up to collisions, treating calls outside the crate as premises.

### Concrete security

The proofs here deal with classical adversaries. The routes still open to such an adversary are a hash call on an ML-KEM key that it should not know and a forged signature. Among the ciphertexts and signing keys of all sessions, the reduction guesses the one that is hit and loses a factor equal to their count. ML-DSA-87 for the session keys and ML-KEM-1024 for all ciphertexts absorb this factor. The dominant term is the forgery of one of the $`N`$ long-term keys, as it would be for a simple list of votes. For one set of these keys used over $`2^{20}`$ epochs, the bound falls 4.6 bits short of one ML-DSA-65 key at $`N = 25`$ and 6.6 bits short at $`N = 100`$. Decapsulation failures add to this a fixed error of about $`2^{-144}`$ at $`N = 25`$.<sup>[estimated](../../security/margins.md)</sup> In Lean's bound at $`N = 25`$ the hash terms are $`q/2^{221} + q^2/2^{369}`$ for $`q`$ calls. They reach 1 near $`2^{184}`$ calls, or $`2^{202}`$ gates, so forgery stays the dominant term. Secrecy pays each term twice.<sup>[Lean](../../lean/Seed/Whole/Main.lean "Seed.Whole.at_size")</sup>

### Quantum adversaries

[Quantum versions of the proofs](../../proofs/adaptive-seed.md#2-quantum-queries) and [of secrecy](../../proofs/varve-quantum-erasure.md#2-the-theorems) are stated apart from these and leave the design untouched. Their levels vary with the *depth*, a bound on how many gates the attacker can apply one after another. For secrecy, the bounds have proofs, and the levels are estimates from [a script](../../code/calc/security/varve-quantum-erasure.py).

| Against quantum queries, $`N = 25`$, bits | depth $`2^{40}`$ | depth $`2^{64}`$ |
|-|-|-|
| uniqueness, at the level of its signatures and 48-byte digests | 187 | 180 |
| secrecy, if at most $`f`$ parties of one committee, fixed ahead, are ever corrupted | 187 | 171 |
| secrecy, if more parties are read after erasure | 179 | 156 |

The figures in the two secrecy rows leave aside the fixed errors and the honest work that the reductions run. These stop the first row's bound from going below about $`2^{-121}`$ and $`2^{-115}`$, and the second row's from going below about $`2^{-114}`$ and $`2^{-100}`$ ($`2^{-106}`$ at the smaller depth when classical hash calls are all counted as tests of fabricated fields).<sup>[proof](../../proofs/varve-quantum-erasure.md#2-the-theorems); levels [estimated](../../code/calc/security/varve-quantum-erasure.py)</sup>

When $`N = 100`$, the ML-KEM term of the bound stays under a square root, and the proof establishes 90 and 82 bits for secrecy at the two depths, though no attack we know of approaches these figures. Uniqueness keeps 185 and 177 bits.<sup>[the bound](../../proofs/varve-quantum-erasure.md#2-the-theorems); levels [estimated](../../code/calc/security/adaptive-erasure-seed.py)</sup>

## Costs

The code's costs are in Table 1. Each cell gives two figures, first with all parties present and then with $`f`$ of them late, since a late party's vote comes with $`f + 1`$ helpers' keys and its helpers fill every row. The fields of $`T`$ votes go into a certificate. The session rows count one party, and the session that runs once per epoch is amortised over the epoch's views. For reference, threshold BLS adds 48 bytes both to a vote and to a certificate. An epoch of 16,384 views at $`N = 25`$ comes with a 17 MB table and occupies one core of each party for 1.7 seconds and one core of the log's operator for 5.1 seconds.<sup>[measured](../../benchmarks/designs/varve.md#t17-n25-f8-views16384-late0)</sup>

| Per view | $`N = 10`$ | $`N = 25`$ | $`N = 37`$ | $`N = 100`$ |
|-|-|-|-|-|
| longest field in a vote, B | 32 / 144 | 32 / 304 | 32 / 432 | 32 / 1,104 |
| fields in a certificate, B | 224 / 560 | 544 / 2,720 | 800 / 5,600 | 2,144 / 37,520 |
| check of a vote, with the head hashed once, µs | 0.89 / 4.2 | 0.91 / 9.6 | 0.91 / 14 | 0.92 / 40 |
| opening a certificate, µs | 10 / 20 | 21 / 91 | 30 / 189 | 93 / 1,513 |
| row of the table | 410 B / 1.5 kB | 1.0 kB / 9.1 kB | 1.5 kB / 20 kB | 4.2 kB / 141 kB |
| session: sent by a party | 1.5 kB / 917 B | 4.0 kB / 2.3 kB | 6.0 kB / 3.5 kB | 17 kB / 11 kB |
| session: read by a party | 2.5 kB / 3.0 kB | 6.9 kB / 16 kB | 11 kB / 33 kB | 32 kB / 278 kB |
| session: processor, ms | 0.039 / 0.044 | 0.10 / 0.19 | 0.15 / 0.37 | 0.55 / 3.3 |

**Table 1.** All parties present / $`f`$ parties late, on one core. The runs at large $`N`$ are short, so fixed costs of a session weigh more there.<sup>[measured](../../benchmarks/designs/varve.md)</sup>

### Running on a chain

[The adapter](../../commonware/prepared) runs Varve inside Commonware's published Simplex consensus and leaves that consensus unmodified. The chain acts as the log, votes travel in [lists of ML-DSA votes](../chain/vote-lists.md), and fields on finalize votes replace the signed seed. Where votes must have a fixed size, the seed field is padded to the size of a late party's (304 bytes at $`N = 25`$, and 312 in the adapter, which adds the view's number).

If the chain is to be a timely log, no vote may wait for data. Were a vote to wait for the data of each post, a cheater could give its data only to the leader, and $`T - 1`$ other voters would have to fetch it within the view's timeout. Consider a model of the posting stage with rotating leaders, where data comes only from its maker. In that model this costs $`f`$ honest posts per window tried (8 at $`N = 25`$, 33 at $`N = 100`$). When voters may fetch from the leader and the fetch lasts longer than a view, posts are lost over a window of up to $`f (f + 1)`$ heights. Under the rule below, that window never exceeds $`f`$ heights.<sup>[measured on a model](../../code/calc/security/attacks-prepared-votes-that-wait.py)</sup> Hence blocks carry signed digests and signed receipts. A post counts only if $`T`$ members have signed that they hold its head (everything except the parts for single readers), mirroring [Narwhal's](https://arxiv.org/abs/2105.11827) certificates of availability (section 3.1). A member missing a counted piece retrieves one erasure-coded shard per holder, following [Cachin and Tessaro's](https://dominoweb.draco.res.ibm.com/reports/rz3569.pdf) dispersal (sections 3.3 and 3.5). With these measures in place, no honest post is lost to $`f`$ cheaters. This requires that each deadline leaves time for the bytes, for one step of the session and for honest leaders whose blocks hold all entries, and that no link delays data from one session into the next.<sup>[proof](../../proofs/simplex-prepared.md)</sup>

## Limitations

### Exposure during preparation

Until the session's state is erased, the memories of any $`f + 1`$ of its parties open the entire epoch. In runs at $`N = 4`$, 7 and 10, the heaps of $`f + 1`$ parties open all views from the join to the coin, while those of $`f`$ parties open none. After the erasure, none open.<sup>measured: [test](../../code/experiments/attacks-varve-freshet/tests/exposure_reads.rs), [output](../../code/experiments/attacks-varve-freshet/variants/varve-points-kept.out)</sup> From that point on, an attacker needs $`T`$ long-term secrets. $`T`$ of them open all views and $`T - 1`$ open none, whether or not some parties are late.<sup>[measured](../../code/experiments/attacks-varve-freshet/tests/exposure_reads.rs)</sup>

The guarantee covers parties that accepted the table's root as final before more than $`f`$ long-term keys were read. If all keys are renewed every [term](../../terms.md#term) (a run of consecutive epochs served by one committee with its vote keys), an epoch that starts a term gives lagging parties the same guarantee, provided that no more than $`f`$ of its members are corrupt or read up to the point where an honest node accepts the root, and that no more than $`f`$ members of any earlier term are faulty at the time the party accepts their blocks. A key carried from one term to the next counts in both terms. Inside one term, at $`N = 3f + 1`$, $`f + 1`$ late reads mislead $`f`$ lagging parties.<sup>[proof](../../proofs/varve-terms.md#7-which-reads-count-where)</sup>

Every set-up that fixes the seeds and can finish without $`f`$ late parties has this window. The result holds in a linear model with hash checks, assuming the late parties have published nothing but public keys and nothing is proved about ciphertexts.<sup>[proof](../../proofs/seed-forms.md#session-memories)</sup> [A variant on enrolled pads](varve-enrolled-pads.md) drops that assumption. Its window stays open longer. Opening it requires more memories, but only when two conditions hold. There must be a public board that the keys of the read parties cannot fork, and fewer than $`f`$ honest dealings that miss its deadline.

### Faults during the check

A fault at an honest party during its check of the dealings is regarded as an exposure of that party. Absent the guard of step 3, one flipped bit in the party's ML-KEM key for the session draws a complaint on every other dealer. All of those dealers answer, and together with $`f`$ exposed parties all seeds open with no vote. When the fault lies in the check of one dealer, the seeds open one vote earlier. With only $`f - 1`$ exposed parties no seed opens. Once the guard is in place, no complaint goes out, and no seed opens beside $`f`$ exposed parties ($`N = 4`$, 7, 10 and 25).<sup>[measured](../../code/experiments/attacks-varve-freshet/variants/varve-check-faults.out)</sup> The guard does not stop a second fault that gets around it, nor a lasting fault or an unequal build that spoils at most $`f`$ dealers. The latter costs a vote for each dealer. Two such parties that spoil $`N - 2f`$ honest dealers between them therefore open all seeds together with $`f`$ exposed parties. If the log is not timely, the guard can stop a party that has a complaint and fewer than $`T`$ approvals.

### Long-term keys

An attacker that controls the network and reads $`f + 1`$ long-term keys, each of them once, opens any epoch whose committee lists those keys and whose join list is taken after the reads.<sup>[proof](../../proofs/varve-terms.md#7-which-reads-count-where)</sup> Runs at $`N = 4`$, 7 and 10 show these reads opening all seeds of three later sessions. Reads of $`f`$ keys open none, and neither do reads by an attacker that does not control the network.<sup>[measured](../../code/experiments/attacks-varve-freshet/tests/exposure_chain.rs)</sup> Key renewal in each term mitigates late and passive reads, but vote keys survive on old disks and can mislead nodes that lag behind.<sup>[proof](../../proofs/varve-terms.md#7-which-reads-count-where)</sup> When the attacker runs the log, renewal works only if posts are timely and a party whose place was stolen is restored from outside.<sup>[proof](../../proofs/varve-terms.md#8-limits)</sup>

### Progress requires a timely log

On a timely log the session completes even with $`f`$ corrupt, late or restarted parties, unless a cheater's search turns up a decryption failure of ML-KEM. Under a heuristic reading of the failure rate in FIPS 203, our bound for this is close to $`2^{-40}`$ for one attempt at $`2^{128}`$ hash calls and 128 parties.<sup>[proof](../../proofs/varve.md#5-completeness-and-progress)</sup> A chain does not ensure that no link delays data from one session into the next, and its deadlines are costly. Voters announce each block, so that one handed to only a few parties spreads anyway. For links at 1 Gbit/s with 100 ms round trips, a table at $`N = 25`$, leaders drawn at random, a per-epoch probability of $`10^{-6}`$ that some deadline is too short, and [premises on streams](../../proofs/varve-chain-waits.md#2-streams), our sufficient conditions ask for epochs of about 4,100 heights if holders answer each request within two round trips. Slower holders push the figure to 10,800, assuming no reader drops a stream early.<sup>[computed](../../proofs/varve-chain-waits.md#5-what-the-waits-cost)</sup> For at least 30 parties (28 with slower holders), or at least 12 (10) with keys for a timelock, only a chain that slows down while the session runs can meet these conditions.<sup>[computed](../../code/calc/chain/prepared_waits.py)</sup> Since coding, long steps and the bytes of blocks are left out of these counts, we do not establish the premise for any concrete deadline, and progress on a chain is conditional on it. Safety holds on any log, given one final chain. We conjecture that with the asynchronous dealing of [Gyre](../test-opened/gyre-async.md) the session can do without deadlines on the log, and keep only waits that terminate and the local deadline for erasure.

### Views without a seed

An epoch whose session did not finish has no seeds, and each view that times out uses up a fresh row. If the holders of each hash value are fixed in advance and no state passes from view to view, a construction from hashes alone needs such a supply fixed in advance, short of exponentially many keys or [dealing while the chain runs](checked-seeds.md#windows-on-pair-keys), much as a [short-lived signing key](../test-skipped/nilas.md) spends a budget fixed in advance.

### Session names

Before its first field under a table, however it got the table, a voter has to test that the table's name belongs to its own chain and epoch, because short keys are hashed under the session's name. The test is run against the session's list of joins, which at 25 parties is 104 kB, [one ML-KEM-1024 and one ML-DSA-87 key for each](../../specs/varve.md), before any phase keys. Under this test, a committee in the adversary's hands opens no seed of any other committee (a run opens none with the test in place and all of them without it<sup>[measured](../../code/experiments/attacks-varve-freshet/variants/varve-field-without-list.out)</sup>), on condition that one chain is final and its voters accept only roots carrying the signatures of $`T`$ members. A corrupt committee from the epoch before can make both conditions false.<sup>[proof](../../proofs/second-committees.md#11-varve-and-varve-keys)</sup> In a run under a false table of that sort, on a model chain at $`N = 3f + 1`$, each view has two seeds: one honest vote opens the second, and the true seed does not open.<sup>[measured](../../code/experiments/attacks-varve-freshet/tests/exposure_chain.rs)</sup>

### Repeated views

After a relaunch or a roll-back, an epoch must take a new tag for the chain, a new domain for its votes and a table under that tag, and a new attempt does not serve in their place. Otherwise its seeds repeat or open early. In a run under the old tag, all 4 seeds are known in advance; under a new tag, none of them are.<sup>[measured](../../code/experiments/attacks-varve-freshet/tests/exposure_chain.rs)</sup>

### Clones

A cloned process is reckoned corrupt. [A finer count](../../proofs/resets-range-keys.md) puts it down as *doubled* instead, in the case where its clones sign two different digests at the echo (step 6). Even so, a stored clone deprives the party of the benefit of erasure.

### Early knowledge of the seed

Before any certificate exists, corrupt parties can collect $`T`$ points, and with them the seed, after which they may let the view fail; the same is possible with BLS.<sup>[measured](../../code/experiments/attacks-varve-freshet/tests/exposure_chain.rs)</sup>

### Table size

Verifiers need the table. With each late party, every row gains entries for $`2f + 1`$ helpers; at $`N = 25`$, $`f`$ late parties make the table nine times larger.

## Related work

Rabin (FOCS 1983) first proposed shared coins dealt in advance, with a trusted dealer. The construction of the high-degree polynomial from low-degree sharings is that of [Das et al., 2023](https://eprint.iacr.org/2022/1389), and letting keys fix some points and public offsets the rest originates with [Damgård, Larsen and Yakoubov, 2021](https://eprint.iacr.org/2020/618) (section 4.3). The check value $`r + \Delta x`$ is the check vector of [Rabin and Ben-Or](https://www.cs.umd.edu/~gasarch/TOPICS/secretsharing/rabinVSS.pdf) with the roles of value and mask interchanged. Its Hankel product is the Toeplitz form of Mansour, Nisan and Tiwari with the rows in reverse order; [Krawczyk, 1994](https://link.springer.com/content/pdf/10.1007/3-540-48658-5_15.pdf) recalls that form in section 3.2.

In steps 2 to 4 the dealing is verifiable secret sharing whose check is a hashed, masked combination ([Atapoor et al., 2023](https://eprint.iacr.org/2023/992); [Baghery, 2023](https://eprint.iacr.org/2023/1669)), batched in the manner of [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536). Here the check values handle checking one combined share of high degree by hashes, a step that section 5.3 of [GoSSamer](https://eprint.iacr.org/2025/1516) leaves unresolved. [Cheng et al., 2024](https://eprint.iacr.org/2024/1761) use hashes to check the high-degree shares of one dealer, and [Xing et al., CCS 2026](https://eprint.iacr.org/2026/2909) report lifting hash-based sharings to a high threshold for discrete-log keys. The helpers have their origin in high-threshold AVSS ([Kokoris-Kogias, Malkhi and Spiegelman, 2020](https://eprint.iacr.org/2019/1015)), and [Das et al., 2025](https://eprint.iacr.org/2023/1196) encrypt only toward parties that gave no answer.

[Groth and Shoup, 2022](https://eprint.iacr.org/2022/506) also make the chain the log: atomic broadcast drives the signer's operations there, and the chain matches the $`i`$-th request with the $`i`$-th presignature (section 2.4, Appendix A.5). A related form appears in [DFINITY Team, 2022](https://eprint.iacr.org/2022/087): blocks carry dealings, and consensus agrees on which of them count (sections 3.5 and 8.1).

### Other forms

[Ten other forms](seed-forms.md) bind shares differently; the lower bounds on sizes given there approach ours. With the [split seed](seeds-from-one-key.md), every view gets shorter votes, though ring-LWE and a proof come with it. When our pads are dealt window by window, on keys held by pairs of parties, the votes are short and wait for an agreement. In that variant the records of any $`f + 1`$ parties open a window not yet closed (all sets at $`N = 4`$, 7 and 10), and those of $`f`$ parties open none; a late party's records, though, are usable only after the held-back dealings have reached it, something the network can bring about. Any window in which a party outside the base has rows is opened by $`f + 1`$ listed ML-KEM keys (all sets at $`N = 4`$, 7 and 10), and every window by $`f + 2`$; if $`f`$ parties are silent, no $`f + 1`$ keys open one ([runs](../../code/calc/variants/larger_seeds_inputs.py)).

## Files

- [The specification](../../specs/varve.md) and [its proofs](../../proofs/varve.md)
- [Lean](../../lean/Seed/), [the code](../../code/varve/) and [its refinement proof](../../lean/ties/Refine/Seed/Main.lean)
- [The adapter](../../commonware/prepared) and [the costs](../../benchmarks/designs/varve.md)
