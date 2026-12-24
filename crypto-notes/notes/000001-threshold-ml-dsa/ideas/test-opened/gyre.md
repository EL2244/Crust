# Majority Gyre: robust signing with an honest coordinator

Here we describe majority Gyre (*Gyre on a coordinator* when compared with asynchronous Gyre, which is [Gyre on an untrusted log](gyre-async.md)), a mechanism that runs the Gyre circuit of [the wrapped response](wrapped-response.md) among an honest majority, so that false shares cannot abort a signature. The circuit computes one ML-DSA signature from shared values, with a public rejection test. The mechanism is responsible for the preprocessing, the robust openings and the identification of cheaters. Its ingredients are ML-KEM, ML-DSA and SHA-3.

A threshold signer that aborts on the first false share gives every corrupt party a veto over signing. After the message has arrived, no party in majority Gyre holds this veto, on two conditions: the coordinator is honest, and $`T`$ honest parties take part. Safety holds without either. The adversary may corrupt $`f`$ parties or fewer, with $`T \ge 2f + 1`$. A 17-of-25 group has $`f = 8`$.

Robustness is possible thanks to two properties of the circuit. After the message the circuit does no multiplication, and the values it opens are all shared at degree $`f`$. Error correction can filter out false shares whenever $`2f + 1`$ honest parties hold such shares. The remaining step is to prepare the shares for each attempt, an attempt being one nonce used with one challenge. The key never enters this preparation, so a failed preparation can be opened to the coordinator, replayed, and repeated without the cheater. The name majority Gyre sets this mechanism apart from others that run the same circuit.

Together, the parties that hold one sharing of the key are a committee. A resharing moves the key to a new one.

| | Gyre |
|-|-|
| Setting | $`T`$ of $`N \le 128`$ with $`T \ge 2f + 1`$ and $`f`$ corruptions, static or adaptive; the coordinator is trusted for progress only |
| Verifier and key | stock ML-DSA-65 (the unmodified FIPS 204 verifier), one long-term key |
| Core assumptions | unforgeability of ML-DSA-65 with $`\mathbf{t}`$ public, and MLWE on the masks once per attempt, read on the key's own instance (ML-DSA-65's lattice problems) or at the masks' width; with [band opening](band-opening.md), whose masks are opened only at coefficients near the tests' bounds, no MLWE term (the standards); a premise on the matrix; the hash is not programmed |
| Machinery | ML-KEM, ML-DSA identity keys, and cSHAKE as a random oracle apart from the signature's hash (the standards) |
| Price | a member sends 3.4 MB per signature at 17 of 25, 60 kB of it after the message, and receives 4.5 MB, 0.39 MB of it after the message<sup>[measured](../../benchmarks/designs/gyre.md)</sup>; 21 rounds for a batch before the message, then, with a spare batch ready, 13.1 after it on average |
| After a lie | online, false shares are dropped; offline, a lie can cost its batch, and an honest coordinator then names or drops a faulty party<sup>[proof](../../proofs/gyre-progress.md#2-results)</sup> |
| State | on disk, a key share, two seeds and the committee's record of its keys; batches in memory only; no log of signing, and a boot counter only as a guard against a random source that repeats |

Majority Gyre exists in two forms. The default form draws [short masks](wrapped-response.md), one subtracted from the nonce and one added to $`\mathbf{w}`$ before rounding, and they make the reduction to ML-DSA-65's lattice problems lossy. The form with [band opening](band-opening.md) avoids that loss. Its proof has no MLWE term and reduces to the standards, under premises on SHAKE, and it sends about a tenth more bytes.

Two kinds of channel appear in the proofs. An ideal link is a secret, authenticated channel that the proofs assume to exist. A real link is built from ML-KEM and the identity keys. For ideal links, Lean proves the reduction to a stock signer in two separate settings, with resharing and with adaptive corruption of one committee.<sup>[Lean](../../lean/Gyre/Reshare/Statement.lean#L307 "Gyre.Reshare.Unforgeable"), [Lean](../../lean/Gyre/Adaptive/Statement.lean#L223 "Gyre.Adaptive.Unforgeable")</sup> For real links, Lean also proves the reduction with resharing, under extra premises.<sup>[Lean](../../lean/Gyre/Records/Statement/Reader.lean#L208 "Gyre.Records.Typed.Unforgeable")</sup> A refinement proof shows that the [code](../../code/gyre/README.md) refines the Lean model and takes the classical bound down to the internal functions of FIPS 204.<sup>[Lean](../../lean/ties/Refine/Gyre/Main.lean)</sup>

In the games behind these theorems, the challenge sampler draws on 256 bytes of its stream, and if those are used up it keeps a lighter challenge ([sampler](../../lean/BOUNDS.md#s3)). The step down to FIPS 204 arrives at a verifier that has the same limit, and it includes a term covering a search for such an input ([on bytes](../../lean/BOUNDS.md#s4)). In the game on the code, a delivery, message or purpose is accepted only if it is shorter than $`2^{62}`$ bytes ([inputs](../../lean/BOUNDS.md#s6), [deliveries](../../lean/BOUNDS.md#s96)). The code's bounds assume that cSHAKE256 under each label is a random function. The claim that the crate's hashes are cSHAKE256 depends on one assumption: for every input, the stream under each of the four labels that draw values contains $`2^{25}`$ values below $`q`$ ([streams](../../lean/BOUNDS.md#s20), [hash loop](../../lean/BOUNDS.md#s53)).<sup>[Lean](../../lean/ties/Refine/Gyre/Main.lean#L58 "Refine.Gyre.Main.hashes")</sup>

For everything else there are [paper proofs](../../proofs/gyre.md). [A second paper proof](../../proofs/gyre-progress.md) proves that signing makes progress when cheaters are present, and says which parties get named. Part of the proof for the rules on old shares is in Lean, and the rest is [on paper](../../proofs/gyre-erasure-hosts.md), for hosts that keep the specification's rules on parts that fail, accompanied by [an exhaustive search on small committees](../../code/calc/security/erasure-gyre.py).

## Robust opening

A party accepts a polynomial of degree $`f`$ as the opening of a shared value only if it passes through $`2f + 1`$ authenticated shares. A polynomial accepted in this way is the correct one, because at least $`f + 1`$ of the shares it passes through are honest and $`f + 1`$ points determine a polynomial of degree $`f`$. When no fewer than $`2f + 1`$ honest parties take part, acceptance needs no share from a corrupt party. These two facts leave the $`f`$ corrupt parties unable either to alter an opening or to block it. Figure 1 illustrates the case $`N = 7`$, $`T = 5`$ and $`f = 2`$, where a shared value is a parabola and three honest points define it.

[Majority Moulin](../test-hidden/moulin-majority.md) makes use of the first of these facts but not the second. It runs with as few as $`2f + 1`$ signers and requires all their shares to be consistent, so a false share is detected but cannot be corrected. Majority Gyre admits $`f`$ more parties as holders of shares and corrects false shares. It corrects them with the online error correction of Ben-Or, Canetti and Goldreich ([as recounted here](https://eprint.iacr.org/2012/517), appendix A.1).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-robust-dark.svg">
  <img src="../../figures/gyre-robust.svg" width="640" alt="Seven parties open a value shared at degree two, and two of them are corrupt. Five honest points lie on one parabola. A second parabola through the two false points can meet at most two honest points, which makes four, and five are needed.">
</picture>

Figure 1. Robust opening at 5 of 7, with two of the parties corrupt.

## Requirements on the mechanism

The proof of the circuit is carried out over an ideal functionality that hides values, draws fresh ones and opens them correctly. A real mechanism substituted for it must meet [these duties](../../specs/gyre.md#a8-duties-of-an-engine). They number eleven, each motivated by an attack. Here are four:

- Fresh values are single-use. Reusing one would attach two challenges to one nonce.<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup>
- The message is fixed before $`\mathbf{w}_1`$ is opened. If it were not, one nonce would face two challenges from two messages.<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup>
- No honest party accepts a false opening: it takes the true value or none. A false opening of $`\psi`$, one of the circuit's two responses, can let a rejected attempt pass.<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup>
- A party runs the rejection test itself before it releases its share of the mask. Which coefficients wrapped can be read from the mask of a rejected attempt, and [such wraps give the key](../../proofs/leaks-to-keys.md#2-shown-wraps).<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup>

The parties must meet these requirements even against the coordinator, which relays every message and may lie in any of them.

## Preprocessing

A batch prepares 16 to 32 attempts in one go. The parties that prepare a batch are its members. Each member refuses a list with more than $`T + f`$ members, and the end of this section explains why. The members deal random values and multiply them via the coordinator, and at the end they check all the products.

### Dealing

At 17 of 25, a batch has each member deal 130,000 to 260,000 random polynomials of degree $`f`$. A dealer and a receiver share a pseudorandom stream under a new key. Every pair has one long-term ML-KEM encapsulation, and the new key is sent under it.

Of the members, $`f + 1`$ use the stream directly as their share. Those $`f + 1`$ shares fix each polynomial, and for this reason they are never sent. The other members are sent corrections, the differences between their shares and their streams.

A dishonest dealer could send shares that lie on no polynomial of degree $`f`$. The protocol rules this out with a check. Each dealer reveals a masked random linear combination of all its polynomials, with a hash choosing the coefficients. Each receiver tests all its shares against that combination at once, and joins no multiplication and sends no echo until the test has passed.

The values a dealer dealt are known to that dealer, and so the members combine the dealings. With, say, 25 dealers, a Vandermonde matrix maps one value from each to $`25 - f`$ values that no $`f`$ parties know; the construction follows [Damgård and Nielsen](../../references.md#dn07). The step depends on two things: at least that many dealers are honest, and the matrix is invertible on their columns.

### Multiplication

Two shares multiply to a share on a polynomial of degree $`2f`$. A group of $`2f + 1`$ members therefore determines it. The group opens the difference between the product and a fresh random mask:

1. Each member of the group takes its share of the product, subtracts its share of the mask, and scales the difference by its Lagrange coefficient.
2. It masks this value with pads derived from pairwise keys and sends it to the coordinator. In the sum the pads cancel.
3. The coordinator sums the values and sends the total back to all members.
4. Each member adds back its share of the mask and ends up holding a share of the product at degree $`f`$.

### Checking

As with [majority Moulin's preprocessing](../test-hidden/moulin-majority-preprocessing.md), no check is made during the circuit's ten rounds of multiplications. The most a cheater can do is add an error. The two to four million values opened in a batch go through one check, at the end. That check combines them into one random inner product, divides the length of that product by sixteen each round in sumcheck fashion, and opens three masked values.

A dishonest coordinator can send different sums to different parties. The defence lies in the pads: each party derives them from a hash of everything it has seen. Where the honest members of a group saw different sums, their pads do not cancel, and the group opens noise, nothing more.

### The limit on members

The maximum number of members is set by one limitation of the hashed pads. If there are more than $`T + f`$ members, the coordinator can return the true sums to one set of honest members and false sums to a second set, and form groups drawn wholly from the second set.

Among $`T + f + 1`$ members, $`T + 1`$ are honest. The coordinator shows the true sums to $`T - f`$ of these and false sums to the $`f + 1`$ others, while the corrupt members take part in both sets. The first set and the $`f`$ corrupt members form the $`T`$ members that can use the batch (see the next section). The same corrupt members join the second set in a group of $`2f + 1`$ that opens products. Under the same masks, this group opens different values. From the differences one reads off a mask or the high bits of the nonce, and the key follows from the next opening. For $`T = 5`$, $`f = 2`$ and eight members, there are three honest members in each set.

A script runs this attack once at each of seven sizes, from $`T = 3`$ and $`f = 1`$ to $`T = 17`$ and $`f = 8`$, with dealing and the check modelled as ideal. It finds the key and a forgery at all seven sizes when there are $`T + f + 1`$ members, among them the case of eight members at $`T = 5`$ and $`f = 2`$. With one member fewer, $`T + f`$, it finds no key.<sup>[measured](../../code/calc/security/adaptive-gyre-split-view.py)</sup> The runs show the attack at $`T + f + 1`$ members, and [the proof of the engine](../../proofs/gyre.md#8-engine) covers $`T + f`$, so the limit is exact at these sizes.

## Ending a batch and signing

There are two possible endings for a batch. When the check passes, a member commits, meaning that it erases the seeds of the batch, never reveals them and never votes. When the check fails, members vote to disclose, and a member that has voted never commits. A member reveals its seed only once it holds $`T`$ valid votes, its own among them. Any member whose seed is missing or false is named by the coordinator. If every seed is valid, the coordinator replays each member from its seed and names any member whose messages differ from the replay.<sup>[proof](../../proofs/gyre-progress.md#4-no-timely-member-is-named "Lemma 3")</sup>

Were a batch to end both ways, it would sign with nonces it had already revealed. Quorums rule this out. Before a batch may be used, $`T`$ committed members have to echo, i.e. confirm to one another that they hold the same transcript. Among $`T + f`$ members, any two sets of size $`T`$ have $`T - f \gt f`$ members in common. Since at least one of these is honest and follows only one of the two paths, no batch can be both used and disclosed. The same commit point appears in [majority Moulin](../test-hidden/moulin-majority.md), which waits for all signers before reaching it; here a quorum is enough.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/gyre-batch-dark.svg">
  <img src="../../figures/gyre-batch.svg" width="640" alt="The life of a batch. Parties greet, deal, multiply and check, with no key. Then each party either commits or votes to disclose, and never both. A committed batch is used: one echo of the message and three robust openings give a signature. A disclosed batch shows its seeds to the coordinator, which names a cheater by a missing or false seed, or else by a replay, and starts again without it.">
</picture>

Figure 2. A batch from start to finish; the dashed arrow marks a rejected attempt.

Once the message arrives, the members echo it and run Gyre's three openings in the following order:

1. the digits $`\mathbf{E}`$, from which $`\mathbf{w}_1`$ is obtained;
2. the circuit's two responses, $`\psi`$ and $`\psi'`$;
3. the mask, provided the attempt passes.

After every honest member has approved the message, no cheater can cause any of these steps to fail. A rejected attempt leads on to the next attempt, and a message that outlasts its batch resumes in another batch.

A batch lives only in the memory of one process of each member, and these processes draw a new name for it. A process joins one batch, and only one whose name covers its own fresh bytes. Because of this, a copy started from disk holds no prepared attempt, and no attempt counter is needed. If a process's fresh bytes never repeat, the name is new, and callers make sure of that with [a boot number and a call number](../../specs/gyre.md#copies-and-repeated-draws).

Key generation is run as a batch with a different circuit, and a resharing as a batch without multiplications. The resharing draws, in shared form, the random coefficients of a new polynomial through the key. A newcomer's share is a single value of that polynomial, and every old member sends the newcomer the share of this value that it holds.

## Security and cost

Until a batch is used, the adversary sees correct openings, the shares it holds, and noise. Should it see anything beyond that, the batch is abandoned and nothing in it is ever used. This lets the reduction carry out all preparation honestly and substitute ideal values only when a message arrives. The reduction to the lattice problems of ML-DSA-65 and the one with band opening both treat $`\mathbf{t}`$ as public and depend on a premise about the matrix.

A message is regarded as signed as soon as $`T`$ members, corrupt ones among them, have echoed it in a single batch. At 17 of 25, echoes from eight corrupt members and nine honest ones are enough. By contrast, the Lean bounds for real links and for the code count approvals in any batch.

With ideal links, the mechanism contributes two terms to the bound:

- a term for each hash query, covering the probability that a false dealing or a false product passes its check: at 17 of 25, $`2^{-328}`$ with batches of 16 and short masks, and $`2^{-325}`$ for the batches of up to 64 that the code allows;<sup>[Lean](../../lean/Gyre/Engine/Statement/Quantum.lean#L55 "Gyre.Engine.SmallAt25"), [up to 64](../../lean/Gyre/Reshare/Witness/Fifty.lean#L58 "Gyre.Reshare.Witness.engine_at25")</sup>
- a factor reflecting how many key generations opened the seed of a matrix, because the reduction guesses which of them produced the forgery's key.<sup>[Lean](../../lean/Gyre/Engine/Statement/Game.lean#L289 "Gyre.Engine.Unforgeable")</sup>

The first term increases with committee size, and with more than roughly 100 members it is larger than the hash terms of real links. At $`2^{128}`$ classical queries, all hash terms together, this one included, amount to $`2^{-99}`$ at 86 of 128 and to $`2^{-89}`$ at 127 of 128.<sup>[computed](../../proofs/gyre-links.md#4-what-the-terms-come-to)</sup>

A key generation runs after it is approved, and an approved key generation may be rerun any number of times. Callers should accordingly attach a budget to each approval. Under such a budget, [the reduction](gyre-reduction.md) leads to a stock signer. It queries that signer at most once in an attempt, and does so with probability [0.68](../../code/calc/gyre/circuit.py). Over the 5.4 attempts of a signature, that comes to about 3.7 queries. The bound counts one query for each attempt, so $`2^{64}`$ signatures by the group demand unforgeability against as many as $`2^{66.4}`$ signing queries, while the customary $`2^{64}`$ queries cover about $`2^{62}`$ signatures.

Real links add the usual terms for ML-KEM, signatures and hashes, resharings included, and across resharings the Lean proof leans on [more premises](../../proofs/gyre-links.md#6-what-lean-covers).<sup>[Lean](../../lean/Gyre/Records/Statement/Reader.lean#L208 "Gyre.Records.Typed.Unforgeable")</sup> In the resharing setting, the refinement proof goes from the Rust code, translated into Lean, to the internal signer of FIPS 204, which is the function the stock signer calls. The reduction asks that signer for $`2^{38}`$ more signatures in order to learn $`\mathbf{t}_0`$, the low bits that ML-DSA drops from its public key.<sup>[Lean](../../lean/ties/Refine/Gyre/Main.lean)</sup> The bound holds too when cSHAKE256 is one random function on bytes, read under the code's strings and through the code's sampler.<sup>[Lean](../../lean/ties/Refine/Gyre/MainRaw.lean "Refine.Gyre.Raw.Main.standard")</sup> The analysis does not count the running time of the reductions on real links.

The assumptions of this chain of proofs are:

- a fixed corrupt set, classical queries and ordinary forgery;
- fewer than $`2^{64}`$ deliveries to each process,<sup>[Lean](../../lean/ties/Refine/Gyre/MainEach.lean "Refine.Gyre.Each.Main.standard")</sup> at most $`2^{40}`$ link seeds and $`2^{20}`$ parties (honest identity keys together with slots for corrupt ones);
- randomly drawn link seeds (the code hashes them), fresh bytes that are uniform and secret, a single form of masks, premises about SHAKE, and ML-KEM as a parameter with rare failures and rare equal or guessed keys;
- that no newcomer receives a share from an unfit committee (one with more than $`f`$ keys that are not honest), something no party is able to test;
- [three rules for callers](../../proofs/gyre-joins.md#14-the-three-rules-as-duties) that the specification does not ask for.

A paper proof trades the three rules and the randomly drawn link seeds for one additional forgery term per identity key, together with terms close to $`2^{-128}`$ at $`2^{128}`$ calls. The test on newcomers and the uniform fresh bytes stay, and the game gives out no signature that opens a link. With these, the chain holds for callers who follow the specification, subject to three further conditions:

- a valid old record, supplied by a trustworthy source, is available whenever a link seed is drawn for a resharing;
- there are no more than 128 members;
- $`f`$ does not exceed 63.

These last two bounds may be lowered only if every caller shares the lower values.<sup>[proof](../../proofs/gyre-joins.md#12-the-theorem)</sup>

None of the terms above grows with the number of batches, other than through the hash calls, tags and processes that batches entail. That property comes from one design choice. With fresh ML-KEM keys per batch, the coordinator's replay after a disclosure would be simple, but the proof would then incur a term for every ciphertext ever sent. Rather, each pair of members keeps a single long-term link through which the batch keys are sent.

Because no disclosure reveals the long-term secret, a replay has no way to check it. For that reason, each dealer signs a hash of every batch key it sends. If a receiver's key fails to match its hash, the receiver signs an objection, and that pair falls back on a fresh encapsulation, which a replay can check. A pair in this situation contains a corrupt member, which is why it needs no secrecy.

For quantum queries to the mechanism's hash, the bound holds as well, subject to the usual quadratic losses.<sup>[proof](../../proofs/gyre-links.md#3-quantum-queries)</sup> This form is formalized in Lean for one record of a committee's keys, right down to a party that reads and writes bytes.<sup>[Lean](../../lean/Gyre/Party/Quantum/Main.lean)</sup> Lean additionally covers the case with resharing, under the extra premises of real links and with larger terms.<sup>[Lean](../../lean/Gyre/Party/Many/Quantum/Main.lean#L13 "Gyre.Party.Many.Lifted.Main.againstQuantum")</sup> Each of the two proofs assumes randomly drawn link seeds and fewer than $`2^{64}`$ party steps in all (about $`2^{55}`$ signatures at 17 of 25), and neither accounts for the running time of its reductions or for their memory reads in superposition. Their figures are for $`2^{55}`$ steps (about $`2^{46}`$ signatures) and $`2^{96}`$ queries. At the cap on steps, Lean's count of the reductions' calls leaves [no bound](../../proofs/gyre-links.md#6-what-lean-covers) at one key generation for one record, and none from a few on for many records among $`2^{10}`$ parties.

### Cost

Traffic runs to megabytes per signature. An attempt needs [137,077 random values](../../specs/gyre.md#a5-preparing-an-attempt) and as many products. At the sizes of Table 1, a member spends between a third of a field element and one field element on each value and each product. A signature requires 5.4 attempts. The bytes that a member sends for a signature grow slowly with the group. The remainder falls on the coordinator, roughly 112 MB per signature at 17 of 25.<sup>[measured](../../benchmarks/designs/gyre.md)</sup> Majority Moulin sends about two fifths of these bytes, yet its proof programs the hash and it aborts on a false share.

Once the message is known, and with a spare batch ready, a signature needs 13.1 rounds on average. Running four attempts in parallel brings this down to 5.8, in exchange for a third more bytes. With band opening the two figures are 17.8 and 7.4.<sup>[computed](../../code/calc/gyre/engine.py)</sup> Table 1 lists costs for four group sizes.

| For one member, no fault | 3 of 4 | 7 of 10 | 17 of 25 | 67 of 100 |
|-|-|-|-|-|
| an attempt, kB | 431 | 562 | 621 | 662 |
| a signature, MB | 2.4 | 3.1 | 3.4 | 3.7 |
| of which after the message, kB | 52 | 54 | 60 | 89 |
| a signature with band opening, MB | 2.6 | 3.4 | 3.7 | 4.0 |
| processor time per signature, s | 0.21 | 0.24 | 0.32 | 0.69 |
| the coordinator's, on one thread, s | 0.12 | 0.21 | 0.45 | 2.0 |
| key generation, kB | 85 | 126 | 171 | 326 |
| resharing, kB | 58 | 113 | 255 | 975 |

Table 1. Attempts, key generation and resharing are measured in batches of 32 attempts (16 at 67 of 100). Figures per signature are the figures per attempt divided by the exact pass rate of 0.185 (0.193 with band opening), plus the bytes after the message, since short runs pass more or less often by chance. Times are for the busiest member and add the part after the message to the rows per attempt. The benchmark's summary instead averages over members using the rows per signature; it differs from these figures by less than 5%. The first signature bears the cost of an entire batch, 20 MB at 17 of 25.<sup>[measured](../../benchmarks/designs/gyre.md), [measured](../../benchmarks/designs/gyre-band.md)</sup> The row with band opening is computed from attempts of 489 to 750 kB, measured in [a separate benchmark](../../benchmarks/designs/gyre-band.md). [A script](../../code/calc/gyre/engine.py) reproduces these byte counts from the message sizes to within 3%.

Almost all of this work is precomputed. After the message arrives, a member computes for 7.6 ms at 17 of 25, scaled to the exact pass rate and with an unsigned approval of the message.<sup>[measured](../../benchmarks/designs/gyre.md#cpu-party-online-t17-n25-f8-batch32-at-once1)</sup> The rest of this section also refers to 17 of 25.

Faults add bytes and time. If eight members fall silent, the batch whose member list includes them needs almost half as many bytes again (29 MB against 20). Once they are excluded, each attempt is a seventh more expensive (707 kB against 621).<sup>[measured](../../benchmarks/designs/gyre.md#t17-n25-f8-batch32-faults-f-silent-signatures20-at-once1)</sup> For every batch spoiled by a lie, the coordinator spends roughly 40 s replaying on one thread (325 s for eight).<sup>[measured](../../benchmarks/designs/gyre.md#cpu-coordinator-fault-t17-n25-f8-batch32-faults-f-spoil-a-batch-each-signatures20-at-once1)</sup>

A member's storage is 233 kB, almost entirely the committee's public keys and signatures. In memory it keeps a prepared batch of 0.92 MB. After a resharing it also retains the proof it relies on to erase an old share. By count that proof is 172 kB, or 616 kB including both records. In one run, peak memory while a batch of 32 attempts was being prepared reached 0.2 GB for a member and 0.8 GB for the coordinator.<sup>[measured](../../benchmarks/designs/gyre.md), [measured](../../code/gyre/README.md#limits)</sup>

## Limits

### Key exposure

Together, any $`f + 1`$ parties hold the key. In a 17-of-25 setting, the key can be rebuilt from the memories of nine members of one batch. Nine stored shares of one sharing do the same, and this applies to an old sharing until it is erased. A later read of a disk opens its owner's part of past batches,<sup>[measured](../../code/experiments/attacks-gyre/tests/seeds.rs)</sup> so reading a disk is classed as a corruption from the start, as is the theft of an identity key. A place is also corrupt when its identity key is left blank, because anyone can sign under a key of bytes 0 or 255. Callers refuse such keys. In runs without that test, one blank place plus $`f`$ corrupt parties led to a forgery at 3 of 4 and at 5 of 7.<sup>[measured](../../code/experiments/attacks-gyre/tests/blank.rs)</sup>

### Identity keys

Each committee needs identity keys of its own. Callers refuse a new record that lists a key of the old one, and each host (the machine or program that runs a party) must erase the keys together with the shares, since [keys that are kept](../../specs/gyre.md#hosts-that-keep-one-master-seed) still count against the old committee. If no copy or backup lasts beyond that erasure, reading a machine uncovers no earlier draw and fixes no later one, and new keys with their labels, approvals, old records and the words to erase or to give up arrive over authentic channels that rest on no secret read earlier, then a machine corrupted after the erasure no longer counts against the committee.<sup>[proof](../../proofs/adaptive-mobile.md#5-secrecy)</sup> For a resharing to recover from a theft, the new keys and approvals must be sent over a channel that rests on no secret the thief has read, an old identity key included, also [between a host and its own caller](../../specs/gyre.md#the-proof-of-a-move).

A move is a resharing to a new committee. A host starts a holder in a move only on its caller's word to join, given for this share and task, and never on a word to take or to erase. If hosts keep that rule, callers keep [their duties](../../specs/gyre.md#b1-setting), approvals name the batch or the record and name of the sharing, and a word to sign an approval also names the key, then committees under the adversary's control that never received the key contribute only the work and keys of their honest parties to the counts in the bound.<sup>[proof](../../proofs/second-committees.md#6-majority-gyre)</sup>

### Faults

Several kinds of fault can lead to recovery of the key or to a forgery:

- One wrong challenge at one honest party lets $`f`$ corrupt parties recover the key. The attack succeeded against a copy of the crate at 3 of 4 and 5 of 7.<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup>
- If one running process is copied, $`f`$ corrupt parties can forge under the tags of the specification. This forgery was carried out at 3 of 3 and 5 of 7.<sup>[measured](../../code/experiments/attacks-gyre/tests/copies.rs)</sup>
- A random source that repeats one draw after a restart also leads to a forgery, as shown at 3 of 3, 3 of 4 and 5 of 7.<sup>[measured](../../code/experiments/attacks-gyre/tests/products.rs)</sup>
- Two implementations that interpret a rule differently act like one of these faults. One case is a build that reads the two indices of the matrix in reverse order.<sup>[measured](../../code/experiments/attacks-gyre/tests/openings.rs)</sup>

[A variant](../../proofs/resets-gyre.md) with tags under link keys and larger quorums is safe against some copies.

### Progress

Here, robustness does not imply liveness. Progress has a proof only for runs in which:

- all queries are classical;
- the coordinator is honest and acts as the code does;
- links are authentic, and the only deliveries that members accept come from the coordinator;
- at most $`f`$ parties are faulty;
- $`T`$ honest holders answer in time;
- each message that the coordinator asks for comes with $`T`$ signed approvals, or passes a public predicate and has the caller's approval at each of these holders when the request reaches it;
- for the purpose of the coordinator's key generation or resharing, no honest host starts a process for another coordinator or takes gifts from one;
- hosts obey the rules in Table 1 of [the model of progress](../../proofs/gyre-progress.md#1-model).<sup>[proof](../../proofs/gyre-progress.md#1-model)</sup>

The rate of signing depends as well on a premise about SHAKE and, for short masks, on terms of MLWE. A dishonest coordinator can stall signing and can keep honest newcomers from receiving shares.

On orderly links, an honest coordinator never marks an honest party as a liar within a batch if signatures, links, digests and the check on dealings hold.<sup>[Lean](../../lean/Gyre/Party/Main.lean)</sup> Its accusations carry no weight with anyone else, however. ([The premises on order](../../proofs/gyre.md#9-lean-coverage) include a single coordinator whose host drops old traffic.)

### Erasure

Erasure guards the key, but it can be blocked. Because a party erases an old share only once it has acknowledgements from all newcomers, any one newcomer can keep old shares alive.<sup>[measured](../../code/gyre/tests/cheaters.rs)</sup> Callers store the labels they have used and, after a resharing, the proof they base an erasure on.

What survives is proved in Lean for runs with five properties. Committees keep within their bounds until their keys are erased, and hosts keep their disks: a share is stored before its acknowledgement leaves, and it is removed only by the rules of erasure. Key generation and gifts produce correct shares. No signature is forged, and no two digests collide. In such runs, every share of the key that an honest party stored is still present, or else all honest parties of some committee hold correct shares of the key. There may be fewer than $`T`$ of them, in which case they need other parties to sign. The claim is stated over histories of stores, gifts and erasures, and Lean does not prove that the parties' runs produce such histories.<sup>[Lean](../../lean/Gyre/Erasure/Statement.lean#L163 "Gyre.Erasure.Keeps")</sup>

### Moves

Where a move made the sharing, callers approve the next move only on the proof of that move, whose last honest copy can be lost. Newcomers must get the old committee's record from a source they trust. If the record is false, the move and the newcomers' places are lost, but no share of the key is erased.<sup>[proof](../../proofs/gyre-erasure-hosts.md#3-what-callers-give)</sup>

Besides committees within their bounds and hosts that keep their disks, the [proof](../../proofs/gyre-erasure.md) for real links assumes four things: correct shares from key generation, correct gifts (the shares that honest old members pass on), sound signatures and binding digests. The probability that these premises fail is bounded in a paper proof that covers adaptive and mobile corruption and quantum queries. Lean has no such bound.<sup>[proof](../../proofs/gyre-erasure-bounds.md#2-the-bound)</sup>

The erasure claim also covers hosts that crash and fail to load, with all further rules around an erasure, for hosts that keep [the rules on parts that fail](../../specs/gyre.md#parts-that-fail). Table 3 of [that proof](../../proofs/gyre-erasure-hosts.md) sorts the old places into those that the proof of a move ends and those that survive. The proof of a move ends three of the eight.

Two gaps are still open. Even when no party is corrupt, the coordinator can leave behind a second complete sharing that no rule erases. Once the old hosts that erased have departed, been taken over or dropped the proof, the coordinator can, with the network's help, leave a new sharing that signs and never moves. Two added rules permit the missing erasure but do not force it: callers must keep the proofs back to the fork and pass them to the hosts of each target that was ever approved. A third rule preserves the proof that the next move needs. These rules are [an option of the specification](../../specs/gyre.md#kept-proofs-and-chains), and neither the code nor Lean has them.<sup>[proof](../../proofs/gyre-erasure-hosts.md)</sup>

### Echoes

An echo reserves the attempts of a batch. Once a member has echoed a message, it echoes nothing else in that batch until some attempt passes. In this way a message that too few honest members approve can block a batch.<sup>[measured](../../code/gyre/tests/attacks.rs)</sup> Transferable approval, like $`T`$ signatures or a public certificate, prevents this. Collecting signatures involves one more round, one ML-DSA-87 signature (4.6 kB) from each approver and $`T`$ signature verifications at each member. The figures above omit this cost.

### Short masks

Every attempt adds a term for the short masks. A reduction to the MLWE instance of the key loses 66 bits over $`2^{64}`$ signatures. The same masks may also be read at the width they actually have, uniform on 576 and 18 values, and that is MLWE at a different distribution. Every term is unchanged there, so every classical bound also ends at this instance.<sup>[Lean](../../lean/Gyre/Own/Main.lean "Gyre.Own.Main.terms")</sup> Judged by its estimated cost, the masks lose nothing when an attack's advantage is linear in its work. They are 49 bits short when that advantage grows like the square root of its work. Band opening has no such term.<sup>[estimated](../../security/margins.md)</sup>

### Adaptive corruption

The main proof takes the corrupt set as fixed from the start. A second proof allows $`f`$ parties to be corrupted at any time, and each such party surrenders its entire history. Its guarantee is ordinary unforgeability, and it gives none for progress or naming. Erasure is unnecessary and nothing is lost: a share has no public image, and the signature's hash $`H`$ goes unaltered.<sup>[Lean](../../lean/Gyre/Adaptive/Statement.lean#L223 "Gyre.Adaptive.Unforgeable")</sup> The Lean formalisation treats one committee on ideal links, for short masks and for [band opening](../../lean/Gyre/Adaptive/Statement/Band.lean#L23 "Gyre.Adaptive.Band.Unforgeable"). Paper proofs handle the other cases. For the case formalised in Lean, the reduction solves linear systems in at most roughly $`2^{122}`$ steps at 17 of 25 and $`2^{64}`$ attempts, on [the largest batch](../../proofs/adaptive-gyre.md#2-gyre-with-a-coordinator) the check allows. It also spends up to approximately $`2^{46}`$ steps on a read of a pad with a corrupted end, with no cap on such reads.<sup>[estimated](../../code/calc/security/adaptive-gyre-elimination.py)</sup>

Real links raise the cost of adaptive corruption. In that setting the [proof](../../proofs/adaptive-gyre.md#2-gyre-with-a-coordinator) programs the hash the mechanism uses, in the same way as the static proof. It further takes into account all parties' links and identity keys, and each link costs it one search for a 32-byte key. [It continues to hold](../../proofs/adaptive-late-committees.md) if committees are named during the run, in a game slightly weaker than [our definitions](../../specs/definitions.md). It [survives quantum queries](../../proofs/adaptive-quantum-gyre.md) as well, at 7 to 9 bits on ML-KEM for queries in $`2^{40}`$ to $`2^{64}`$ layers (more in [adaptive corruption](../across/adaptive.md)). As with the proof on ideal links, these proofs bound ordinary forgery only and make no claim on progress or naming. For classical queries and a coordinator that is never corrupted, [a corollary of the proof of progress](../../proofs/gyre-progress.md#6-the-rate-of-signing) covers both under adaptive corruption.

## Related work

Majority Gyre borrows from a good deal of earlier work:

- [ROAST](../../references.md#roast) makes FROST robust by retrying with named cheaters left out. In majority Gyre, retries happen only during preprocessing.
- The dealing step takes shares from pairwise streams, a familiar saving ([ATLAS](../../references.md#atlas), section 2.4).
- The dealt shares are checked with the hashed, masked combination of [Atapoor et al.](../../references.md#pw-hash-vss).
- Multiplication through one party is done the way [Damgård and Nielsen](../../references.md#dn07) do it.
- The folded check that ends a batch is built as in [Goyal and Song](../../references.md#goyal-song).
- Both [quorum commit](https://escholarship.org/content/qt77s6s354/qt77s6s354.pdf) and finalize or skip in [Simplex](https://eprint.iacr.org/2023/463) use the rule that two quorums must intersect.
- Holding one-time secrets only in memory is familiar advice from [hash-based signatures](https://eprint.iacr.org/2016/357).
- [ROTE](https://eprint.iacr.org/2017/048) (sections 4.5 and 5.2) has a relative of a batch's fresh name. In ROTE, copies of the same process are told apart by fresh session keys that do not survive a restart.

Run on a dishonest-majority mechanism, the same circuit becomes [unaided Gyre](../test-hidden/moulin-steps.md), which aborts when a share is false. [Robust Graupel](../test-hidden/graupel-robust.md) uses the same online error correction to decode its openings. The same holds for [Pelican](../../references.md#pelican), a published lattice threshold signature that needs its own verifier and an honest two thirds of the parties. [Gyre on an untrusted log](gyre-async.md) does away with the honest coordinator and the timeouts. In exchange it adds repair, proofs and commitments that rely on lattice problems at other parameters. A related signer, [Quorus 2.0](https://eprint.iacr.org/2026/3044), reaches the exact distribution by means of secret tests.

Other mechanisms also run the circuit:

- With $`2T - 1`$ parties preparing, [Helped Gyre](gyre-helped.md) resists $`T - 1`$ corrupt signers, with abort.
- [Packed shares](../test-hidden/robust-packed.md) send fewer bytes when nearly all parties respond (sketch).
- [A pipeline of one-round tasks](../across/robust-no-clock.md) does without timeouts (sketch).
- [Small committees](stateless.md) can sign while remembering nothing (proved on paper, for this circuit).
- [Nunatak](nunatak.md), for three parties, trades the bits for one addition, with abort.
- [Encrypted Gyre](gyre-encrypted.md) prepares attempts under fully homomorphic encryption, with abort, despite $`T - 1`$ cheaters. It depends on a dealt key, on circular security (an assumption for which no reduction is known) and on the assumption that evaluation is correct.

Other signers also finish when cheaters are present, under an honest coordinator on timely links, and while all parties answer they send far fewer bytes. [Robust Frazil](../test-hidden/frazil-robust.md) programs the hash, and sends 23 kB as measured (22 kB when counted) among 25 parties if all of them prepare. [Robust Yedoma](../test-hidden/exact-robust.md) leaves the hash unprogrammed, like majority Gyre. [Robust Pingo](../test-hidden/pingo-robust.md) bases its core on lattice problems at other parameters. [Frazil's robust form for large groups](../across/large-robust.md) lets any 67 of 100 holders sign, and it is cheapest while all of them respond.

Two other designs, [Glaze on samples with names](../test-hidden/glaze-lasting-forced.md) and [Rime with forced draws](../test-split/rime-forced.md), keep ML-DSA-87's verifier but narrow the key. The narrower key looks like category 5 but, by estimate, lies near ML-DSA-65's level. Both are meant to be unforgeable against sixteen static cheaters at 17 of 25, Rime with forced draws only for $`2^{44}`$ attempts by each party.

If an honest coordinator and a board are available, the two designs also name the sender of every lie that fails a session. Cheaters who are never named may still cause some failures. If a set contains more than eight cheaters, Glaze on samples with names gives no bound on these failures, and then a lie can fail its session while no one is named.

## Files

[Specification](../../specs/gyre.md) · [proofs](../../proofs/gyre.md) · [Lean](../../lean/Gyre/Engine/Statement/Game.lean) · [code](../../code/gyre/README.md) · [benchmarks](../../benchmarks/README.md)
