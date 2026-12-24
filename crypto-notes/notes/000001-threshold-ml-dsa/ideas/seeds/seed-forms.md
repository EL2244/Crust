# Seed preparation for Varve: who binds a share, and when

We compare eleven ways to prepare the per-view seeds of [Varve](varve.md), testing each against an honest party that misses the set-up, and we derive lower bounds for linear sharing with hash checks that come close to Varve's sizes. The reader is expected to know [Varve](varve.md).

## Setting

Varve attaches to each view of the chain a random seed, which is prepared in advance and opens when a quorum votes. Among $`N`$ parties, up to $`f`$ are corrupt, and $`N - f`$ votes form a quorum. Each vote for a view carries the voter's share of that view's seed, and the seed is shared at degree $`N - f - 1`$ to match: any $`N - f`$ shares open it and no smaller set does. The vote at which the seed opens is its *release point*. In the best case it is the vote that completes the quorum, as with a threshold BLS signature.

Each share must be verifiable in isolation, at the moment its vote arrives. That is possible only if it has been *bound* in advance: fixed by a hash, so that its holder cannot later put forward a different value. Combining the values of many dealers, a share is at first known only to its holder, and a hash binds only values known to the party that computed it. The forms below are told apart by who computes the hash that binds a share, and at what time.

The test case is identical for each form: an honest party that is offline while the set-up runs. The set-up must run to completion in its absence, and afterwards the chain needs its vote.

The eleven forms run between two extremes. The [low-threshold seed](seeds.md#sources-of-a-views-value) sits at one and binds no share at all. Varve sits at the other: there each holder is the dealer of its pad. Between them lie nine forms, in three groups:

- binding by the holder, before a deadline: commit, check, and open the absent; escrowed pair keys; dealings opened one by one; dealers in turn;
- binding by the holder, at any time: late binding; a table of proved share hashes;
- binding by the dealer: publicly verifiable dealing; dealings that can be rerun; columns in the vote.

Table 1 sets out all eleven for comparison. Later sections derive the costs that no form checked purely by hashes can avoid, and show how a gap in that argument leads to Varve.

## Binding by the holder before a deadline

### Commit, check, and open the absent

The dealers share the view's polynomial $`P`$ and a mask polynomial $`R`$. Party $`i`$ publishes $`H(P(i), R(i))`$. A coin $`\Delta`$ is drawn afterwards, and $`R + \Delta P`$ is published. At most one coin is consistent with a false pair. This check is the one used by [Atapoor et al., 2023](https://eprint.iacr.org/2023/992) and [Baghery, 2023](https://eprint.iacr.org/2023/1669), made here by the holder; we label it the masked check. Varve's check value is of the same form.

The deadline is the problem. A party that misses the commitment deadline must be left out, or else *opened*: the others publish its point $`P(i)`$. Each honest party left out or opened brings the release point forward by one vote: if there are $`j`$ of them, the seed opens at $`9 - j`$ honest votes when $`N = 25`$.<sup>[computed](../../code/calc/security/attacks-seed-release-point.py)</sup>

Three variants do not escape this problem.

### Escrowed pair keys

A *pair key* is a key shared between a party and a single dealer. In this variant, the pair keys that a party holds with all the dealers are Shamir shares of one secret. This lets an absent party be opened cleanly and lets a dispute be settled by revealing one key. At the same time, $`f + 1`$ dealers that hold on to their states for too long can open every seed.

### Dealings opened one by one

Every party commits to *pads*, which are random values masking its share. A dealer passes its polynomial through a subset of these pads and posts *corrections*: the public differences that bring the pads of $`f`$ other parties onto that same polynomial. A *certificate* (the record of a quorum's votes for the view) opens $`f + 1`$ complete dealings and checks each one again against the commitments. The seed is unique, given collision resistance and a single final chain.

### Dealers in turn

In each view, dealing is limited to $`m`$ parties. Secrecy is consequently only probabilistic, because all of a view's dealers may turn out to be corrupt or excluded. A leader targeting the first view knows its seed in 4 of 4 runs at $`m = f`$.<sup>[measured](../../code/calc/variants/seed_forms_inputs.py)</sup>

We lack a proof that these forms become secure under timely links, that is, links that deliver every message within a known time.

## Binding by the holder at any time

### Late binding

Late binding does away with the deadline. For every view there is a bivariate polynomial of degree $`N - f - 1`$ in one variable and $`f`$ in the other; every party holds one of its columns. A party can ask at any time and decode its row from the columns of the other parties, following the method of [high-threshold asynchronous sharing](https://eprint.iacr.org/2019/1015). After that it deals its own mask and commits to its share with the masked check. A quorum signs one post whose check is consistent with their columns.

Votes keep their size of 32 bytes. The catch is that, before the quorum has signed, the party's vote cannot be accepted or rejected, which gives a check a third possible outcome, "not yet known". Votes must therefore wait in a layer below consensus. Because the columns also stay in use, $`f + 1`$ stolen disks open the epoch, as runs at $`f = 1`$ and 2 demonstrate.<sup>[measured](../../code/calc/security/attacks-seed-forms-reads.py)</sup>

### A table of proved share hashes

This is a further late-binding form, one that does without columns. Dealers prove their encrypted sharings correct; instead of the quorum's signatures, each holder proves its hashes in zero knowledge.

## Binding by the dealer

### Publicly verifiable dealing

No receiver has to do anything in publicly verifiable dealing; a party that was offline decrypts at a later time. A dealer runs a single encapsulation to each party's listed ML-KEM key and derives pads from these keys. It posts corrections that place the pads on a single polynomial and proves all of it in zero knowledge. The counted dealings are the first valid ones from $`f + 1`$ distinct parties, and a vote contains one value per counted dealing.

Regardless of message delays, this attains the release point of threshold BLS.<sup>[sketch](../../proofs/seed-forms.md#publicly-verifiable-dealing)</sup> The $`f + 1`$ counted dealers, on the other hand, jointly know the seeds until they erase. If coins are kept, a single late read combined with $`f`$ dealers recovers the seed, which it did in 8 of 8 runs.<sup>[measured](../../code/calc/variants/seed_forms_inputs.py)</sup> With stolen disks and nothing else, opening the epoch requires $`2f + 1`$ of them, versus $`f + 1`$ under late binding.<sup>[measured](../../code/calc/security/attacks-seed-forms-reads.py)</sup> The form needs a zero-knowledge proof over ML-KEM in each epoch, plus a hash used both inside a circuit and as an oracle. This corresponds to [rung 4b](../../map.md#costs-and-assumptions), an assumption for which no reduction is known.

Two forms dispense with the proof, in exchange for votes of several kilobytes; for the first of these, that is the case only when votes are padded to one size or carry help points against convicted dealers.

### Dealings that can be rerun

A dealer derives its dealing entirely from the secret and publishes a hash of every point. An opener interpolates the secret from the points whose hashes check out, reruns the dealing, and declares it empty if there is a mismatch. A latecomer either rebuilds its key or accuses the dealer.

### Columns in the vote

A dealer hashes all points of a bivariate polynomial under Merkle roots, and a vote includes one full column for each dealer. A late party rebuilds its column from $`f + 1`$ points under its root. If the column does not give the root, its vote shows these points instead, and the dealing counts as 0.

## Comparison

Form by form, Table 1 lists who binds a share, the fate of an honest party that was offline during the set-up, the size in bytes of a vote and of a certificate, and the chief drawback. The entry *release point falls* means that the seed opens before a full quorum has voted.<sup>[computed](../../code/calc/security/attacks-seed-release-point.py)</sup> Shared at degree $`f`$, the low-threshold seed opens at the first honest vote, as seen in runs at $`f = 1`$ and 2.<sup>[measured](../../code/calc/security/attacks-seed-forms-reads.py)</sup> A Varve party that wakes late reads ciphertexts that helpers left for it, and its vote swells to 304 bytes. The section on Varve's helpers, further down, says who they are.

| Form | Who binds a share | A late honest party | Vote, B | Certificate, B | Catch |
|-|-|-|-|-|-|
| low-threshold seed | nobody: decode at degree $`f`$ | is repaired | 26 | 442 | opens at the first honest vote |
| commit, check, and open the absent | holder, before a coin | is opened | 32 | 1,344 | release point falls |
| escrowed pair keys | the same, with disputes settled by one key | is opened | 32 | 1,344 | release point falls; $`f + 1`$ dealer states kept too long open all |
| dealings opened one by one | holder commits to pads | is left out | 32 | 544 | release point falls; 18 kB of log per view |
| dealers in turn | the same, $`m`$ dealers per view | is left out | 32 | 544 | some views are known early<sup>[measured](../../code/calc/variants/seed_forms_inputs.py)</sup> |
| table of proved share hashes | holder, by a proof | posts late | 32, with a table | 544, and 816 of digests | votes wait; a proof system |
| publicly verifiable dealing | dealer, by a proof over ML-KEM | decrypts later | 288 | 4,896 | a proof over ML-KEM in each epoch; rung 4b; at these sizes a corrupt dealer and voter [find two seeds](../../proofs/seed-forms.md#publicly-verifiable-dealing) in about $`2^{128}`$ hash calls, and sizes are half as large again at the level of 48-byte digests |
| late binding | holder, at any time | binds late | 32 | 544, and 816 of digests | votes wait; $`f + 1`$ disks open all, at $`f = 1`$ and 2<sup>[measured](../../code/calc/security/attacks-seed-forms-reads.py)</sup> |
| dealings that can be rerun | dealer hashes every point | rebuilds its key, or accuses the dealer | 290, padded 2,370 | 291 | long votes; a table of 29 kB per view; $`f + 1`$ disks open all, at $`f = 1`$ and 2<sup>[measured](../../code/calc/security/attacks-seed-forms-reads.py)</sup> |
| columns in the vote | dealer, by Merkle roots | rebuilds its column from $`f + 1`$ points, or shows them | 2,592 | 44,064 | long votes; $`f + 1`$ disks open all, at $`f = 1`$ and 2<sup>[measured](../../code/calc/security/attacks-seed-forms-reads.py)</sup> |
| **Varve** | holder deals its own pad | reads helpers' ciphertexts | 32, late 304 | 544 | a table; $`f + 1`$ memories in the session<sup>[measured](../../code/experiments/attacks-varve-freshet/tests/exposure_reads.rs)</sup>; progress needs a timely log |

**Table 1.** Seeds prepared ahead, at $`N = 25`$ with no faults. Sizes are [computed](../../code/calc/seeds/numbers.py), and [measured](../../benchmarks/seeds.md) for Varve.

For the nine forms between the first row and the last, the claims are [sketched](../../proofs/seed-forms.md#seeds-prepared-ahead) under static corruption. The sketches argue secrecy for two of them only, the table of proved share hashes and publicly verifiable dealing. [A separate table](../../proofs/seed-forms.md#what-dropped-rules-give-away) states what each form leaks when one of its rules is dropped.

## Lower bounds for linear sharing with hash checks

This section's bounds cover *linear sharing with hash checks*. Each secret is a linear function of uniform coins. A *commitment* is a hash of values that the party who computed it knows, as with the holder's commitment in the first form. A check takes a vote and the public record, recomputes committed values from them linearly, and compares hashes. Hashes are never evaluated inside a proof or an MPC.

The bounds on votes and certificates both follow from [one lemma](../../proofs/seed-forms.md#the-linear-model). It concerns a shift of the coins that preserves the public record and each commitment that a check compares. Anyone can add this shift to a vote, and no check catches it. Such a shift cannot alter a unique seed, one that comes out the same whichever quorum opens it. That puts such a seed in the span of the public record and the committed values.

### Votes of a late party

Votes from a late party cannot be shorter than $`f + 1`$ values. The bound assumes that a vote is judged as it arrives and independently of the others. With party $`j`$ offline during the set-up, other parties made the commitments that judge its vote. Applied to these commitments, the lemma says that $`j`$'s contribution to the seed is in their span. A vote of $`f`$ values or fewer means that $`f`$ commitments already span that contribution, and at most $`f`$ parties computed them. By corrupting those parties, an adversary learns $`j`$'s contribution, so it can do with one honest vote fewer, and the seed opens too soon.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Short.lean#L126 "LowerBounds.Seeds.ClaimLateVote, LowerBounds.Seeds.late_vote")</sup> To get around this bound, a design needs a longer vote, parties who vouch for $`j`$ when it wakes, a check that may wait for other votes, or a proof over encryption.

### Set-up data

The set-up holds $`f`$ values for each view. The bound supposes that no two parties share a key. It also supposes that the seed stays hidden from fewer than $`N - f`$ shares with no hard problem assumed, even when the public record and all shares of earlier views are also known. Any $`N - f`$ shares pin down the polynomial, and with it each of the other $`f`$ shares. Independently drawn secrets stand in no such relation. That relation can arise only from data that the set-up publishes or delivers, with one value needed for each of the $`f`$ shares.<sup>[Lean](../../lean/LowerBounds/Seeds/Statement/Setup.lean#L54 "LowerBounds.Seeds.ClaimSetup, LowerBounds.Seeds.setup_price")</sup> Varve reaches this count with its $`f`$ offsets in each view, and its check values come on top. For one dealer with pairwise keys, [Damgård, Larsen and Yakoubov, 2021](https://eprint.iacr.org/2020/618) give a similar count and prove it optimal (sections 1 and 4.3).

### Certificates

In the certificate model, the dealers are a committee separate from the holders, and up to $`f`$ dealers may be corrupt on top of $`f`$ corrupt holders. A holder commits only to values that follow linearly from the public record and the holder's vote, which keeps any holder from signing the seed. A check reads commitments from the certificate's signers and from dealers. Under these conditions a vote and a certificate hold $`2f + 2`$ values between them. If votes carry one value each, a certificate must carry the other $`2f + 1`$, which at $`N = 25`$ is 17 times 32, or 544 bytes.<sup>[proof](../../proofs/seed-forms.md#certificate-size)</sup> Varve matches this count even though the model does not describe it. Its holders double as its dealers, and a key that has been revealed is hashed into a pad.

### Memory exposure

A set-up may finish while $`f`$ parties are offline, those parties having published public keys only, with nothing proved about what is encrypted to them. In that event $`f + 1`$ of the online parties know every seed the set-up fixes, up to the moment they erase.<sup>[proof](../../proofs/seed-forms.md#session-memories)</sup> The attack has been [carried out on Varve](../../code/experiments/attacks-varve-freshet/tests/exposure_reads.rs). This premise does not cover parties that [encrypt pads to the dealers ahead](../chain/enrolled-pads.md), and [a variant of Varve](varve-enrolled-pads.md) works that way.

### Refills

Unless votes wait, no supply of prepared values can be refilled while an epoch is running: a voter cannot be sure that the others have seen the refill.<sup>[proof](../../proofs/seed-forms.md#no-refill)</sup> Where votes do wait, one idea is to use windows on pair keys and to refill them, after a side agreement, by late binding on Varve's pads.

## Varve's helpers and the late-vote bound

Short votes fall under the argument on late votes, and votes of $`f + 1`$ values do not: $`f + 1`$ commitments can come from $`f + 1`$ distinct committers, one more than the adversary can corrupt. It does not follow from the argument that a hash-checked seed must use proofs over encryption or let votes wait.

Varve's helpers exploit this gap. Each of $`2f + 1`$ parties commits to its own share of the late party's point, and the late party's vote opens $`f + 1`$ of those commitments, showing the shares under them. Two pieces of publicly verifiable dealing survive in Varve: the public corrections and, for a late party, the vote of $`f + 1`$ values. Where publicly verifiable dealing has a proof, Varve uses one coin, as in the masked check of the first form.

## Related work

Beacons from verifiable secret sharing in groups, from [SCRAPE](https://eprint.iacr.org/2017/216) (publicly verifiable) to [Rondo](https://eprint.iacr.org/2024/641) (batched and asynchronous), assume that discrete logarithms are hard. The beacon most like ours is [Silk](https://eprint.iacr.org/2026/2021), which deals batches under a hashed masked check (the check of our first form) and signs its outputs with ML-DSA-65. It shares at degree $`f`$, as the low-threshold seed does, and its secrecy lasts only until the first honest share (section II-B). Its shares therefore go out in separate messages, after a quorum has signed the previous output (section V-C).

The forms of Table 1 put together elements from several works.

- [HashRand](https://eprint.iacr.org/2023/1755) reruns dealings at degree $`f`$, in the manner of Dolev and Wang (2021). Two of our forms adopt that test, and with it the empty value it gives a dealing that fails.
- Keys rebuilt from hashed shares are due to [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536). Silk, too, uses the degree check of that paper.
- [HydRand](https://eprint.iacr.org/2018/319) is the source of the rotation of dealers, and [Das et al., 2023](https://eprint.iacr.org/2022/1389) of obtaining high degrees from low ones.
- [Cheng et al., 2024](https://eprint.iacr.org/2024/1761) share the secret of one dealer at degree $`2f`$ using hashes, and open it with whole columns.

Receivers may be absent when a dealing is made, as in publicly verifiable dealing. For such receivers, [Gentry, Halevi and Lyubashevsky, 2022](https://eprint.iacr.org/2021/1397) prove LWE encryptions correct with Bulletproofs, themselves built on discrete logarithms. [Kate et al., 2026](https://eprint.iacr.org/2026/813) sidestep such proofs with lattice IBE, but their check cannot run without the receiver's decryption state (on our reading of sections 3.1 and 4).

## Further material

- [Lower bounds](../../proofs/lower-bounds/seeds.md)
- [Further arguments](../../proofs/seed-forms.md)
- [Costs](../../benchmarks/seeds.md)
