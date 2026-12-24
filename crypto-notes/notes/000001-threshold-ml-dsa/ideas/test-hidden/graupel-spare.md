# Identifying cheaters in Graupel using spare parties

In Graupel, any one cheater can spoil any attempt (one nonce combined with one challenge), and the protocol as such gives no sign of who did it. [An extension](graupel-cheaters.md) settles disputes with zero-knowledge proofs that identify a cheater, but only to an honest coordinator's satisfaction. Typically a group has more members than a signature needs. This page offers two ways of enlisting those spare parties to identify cheaters without a proof system, while secrecy continues to hold against $`T - 1`$ corruptions. It takes [Graupel](graupel.md) and [naming cheaters in Graupel](graupel-cheaters.md) as read.

- In co-held Graupel, every message is computed from seeds, and several parties share each seed. Any holder of a seed can recompute the matching message, so a false message is detected.
- Graupel with masked points spreads signing over more parties, each adding less noise, and uses the redundant Shamir shares to test that noise.

Forgery is possible only with $`T`$ corrupt parties, as in Graupel. Identification is bounded separately, by $`f_a`$: as many as $`f_a`$ cheaters are identified. Spare parties are a precondition for this. Co-held Graupel needs $`N \ge T + f_a`$, and Graupel with masked points $`N \ge T + 2f_a`$.

## Why cheaters are hard to identify in Graupel

All signers evaluate the same homomorphic circuit, a block in Graupel's terms, which performs seven attempts. Its outputs are ciphertexts, and each signer holds a share of the opening key under which they decrypt. A signer forms its message by adding two terms to its decryption share.

- Private Gaussian noise. It smooths the released response $`\mathbf{z}`$, so it must remain private. This noise is wide on the nonce, and its wide part, termed the dither, makes it possible to open all of $`\mathbf{w}`$.
- A pad. Masks shared by each pair of signers cancel when all messages are summed, so the signers' noise is visible only as a sum.

An attempt that fails the rejection test must not have its response released. Accordingly, each signer sends its share of $`\mathbf{z}`$ encrypted under an unlock string. The lock is an LWE mask that vanishes only for an attempt that passed. Once it has vanished, the unlock strings become available to the coordinator, which then reads $`\mathbf{z}`$.

Graupel adds a second lock for disputes, and it opens when the rejection was genuine. An attempt is a miss if it gives no valid signature and the second lock stays shut. A spoiled attempt shows as a miss, whether or not its first lock opened.

The cause of a miss resists identification for three reasons.

1. The noise smooths a released response and so cannot be opened.
2. Noise moves the shares off any polynomial, so decoding them as Shamir shares is impossible.
3. Noise that cheaters add can be indistinguishable from honest noise.

Co-held Graupel does away with the private noise. Graupel with masked points leaves the noise in and tests how large it is.

## Co-held Graupel

In co-held Graupel every message is computed from seeds, and each seed is co-held, in the sense that several parties know it. It follows that the sender of a message derived from a seed has no choice over its content, and the seed's remaining holders can check it.

In the 2-of-3 setting, each pair of parties is assigned one seed (Figure 1). Every seed plays the role of a virtual signer, termed a piece, the same device used in [seeded Graupel](graupel-seeded.md). Everything a piece needs is expanded from its seed: its share of the opening key and of $`\mathbf{s}_1`$, its noise and its unlock string. The labels used to expand the noise and the unlock string carry their purpose, the attempt, the view of the session and a digest of the ciphertexts that the piece reads. If these labels were left out, a coordinator could unmask a response that failed the rejection test. Any two parties between them hold all three seeds, and any one party is a seed short.

A public rule assigns each seed a runner, chosen among those of its holders that sign, and the runner sends the piece's message. Each signer tests that the signer set lists distinct parties and holds every seed, and applies the rule itself. No other holder takes over from a silent runner, since two holders of one seed would then answer one nonce under two challenges. The holder that does not run it can compute the same message. A runner sends the sum of the messages of its pieces and, piece by piece, signs a hash of the piece's message together with a digest of the block's ciphertexts.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/graupel-spare-seeds-dark.svg">
  <img src="../../figures/graupel-spare-seeds.svg" width="640" alt="Three parties stand at the corners of a triangle, and each side carries the seed of that pair. Parties 1 and 2 sign. A solid line joins each seed to the signer that runs it, and a dashed line to the holder that recomputes it. Party 2 signs a false hash for the seed that it shares with party 3, so party 3 publishes that seed, and a judge repeats the computation.">
</picture>

**Figure 1.** At 2 of 3, each seed's runner signs, and another holder of the seed can recompute the piece's message.

A miss triggers an audit, which the coordinator runs in one round. Each signed hash is shown to the other holders of its seed, and a holder whose computed hash differs publishes the seed. A runner that signs a false hash is corrupt and held the seed already, so the adversary gains nothing from its publication. This needs the runner's signature to cover the key, the signer set, the batch, the views of the session, the attempt, the challenge and the reported value, under a signing key that serves only this protocol. Before it answers, a holder tests the signature under the key listed for the runner, and tests that the runner holds the seed and lists exactly the pieces that the rule gives it. It recomputes the piece from the signed fields, never from a session of its own. Runner and holder each compute a piece twice and send nothing if the results differ. Without these tests an audit can make an honest holder publish a seed that the adversary lacks.

The published seed, the block's ciphertexts and the runner's signed hash constitute a certificate. Any outside party acting as a judge can check it unaided, testing the seed against its public hash and redoing the computation, and the accused need not respond. Further, a runner signs a hash of its sums. The coordinator tests those sums against the pieces' messages that holders send, and the digest against its independent evaluation of the block. A false sum or a false digest results in a certificate without a seed. Each miss therefore has one of three outcomes:

- a certificate against a specific party;
- a party that owes a message (it was silent, for example, or sent no signature);
- correct messages from every party.

This means that under an honest coordinator every abort is either proved against a party or traced to a silent one, a property that goes by the name [provable abort up to silence](../across/certificates.md#accountability-model).

A larger example is 17 of 25 with $`f_a = 1`$. The parties form eight groups of three or four, and a seed goes to each pair inside a group. A set that holds every seed must include a member of every pair. From each group it can then omit one party at most, and it has at least 17 members. Any 16 parties, i.e. any $`T - 1`$, are missing some seed.

In its general form, co-held Graupel splits the parties into $`g`$ groups, with $`N - gf_a \ge T`$, and each set of $`f_a + 1`$ parties inside a group receives a seed. The dealer and each party test that every $`N - T + 1`$ parties include all holders of some seed, since otherwise some $`T - 1`$ parties hold every seed, and with them the key. Denote the number of seeds by $`K`$. At 2 of 3, $`K = 3`$, and in the example with 17 of 25 it is 27. Three properties follow.

- A signer set can do without $`f_a`$ parties of each group.
- Even if a group contains $`f_a`$ cheaters, each seed has an honest holder.
- Any $`T - 1`$ parties are missing a seed. That seed's piece adds full noise, which hides the rest, and so co-held Graupel has no need of pads.

One group does the job at 2 of 3, 3 of 5 and 4 of 7. Any $`T`$ parties can sign and $`N - T`$ cheaters are tolerated, the same guarantees that FROST and ROAST give, though ROAST needs no deadlines.

The cost is noise. Each piece adds a dither, and so $`K`$ assumes the role of Graupel's number of signers, which Graupel's parameters limit to 128. Within that limit, [the bound on seeded noise](graupel-seeded.md#dependence-on-the-number-of-pieces) restricts $`f_a`$ to at most 3 for large $`N`$ and $`T = 2N/3`$.

A sketched variant, with thin pieces, approaches this bound. If any $`T - 1`$ parties always lack at least $`K_h`$ seeds, each piece can add as little as $`1/K_h`$ of a dither's variance, and the hidden pieces still sum to one full dither. The variant has three disadvantages: pads are needed again, the argument is limited to static corruption, and a dispute convicts a cheater only if it responds.

## Limits on testing the noise

Graupel with masked points keeps Shamir shares and private noise. We first bound how well any judge can test that noise, and describe the design after that.

In this section, a cheater's deviation is an addition to its noise. The dither has standard deviation $`\sigma`$. The verifier bounds each coefficient of $`\mathbf{z}`$ by $`\gamma_1 - \beta \approx 66\sigma`$; a spike of that size [spoils half](../../proofs/graupel-masked.md#2-what-a-judge-of-noise-can-see) of the accepted attempts. Cheaters can divide the spike among themselves, each contributing a part that passes for noise.

No test may uncover all of any signer's dither, or the dither would no longer hide the response. Say a normal component of variance $`\sigma^2/n_h`$ stays hidden, with $`n_h`$ the number of honest signers among whom the hiding is shared. The hidden component also hides a deviation. For a signer that adds $`a`$ to its dither, detecting the shift is no easier than telling apart two unit-variance normals at distance

```math
a\sqrt{\frac{n_h}{4\sigma^2} + \frac{1}{\sigma_x^2}} ,
```

in which $`\sigma_x \approx 11\sigma`$ denotes the deviation of a normal nonce independent of the dither and of the view. Any test detects less as this distance shrinks.

When exactly $`T`$ parties sign, only one of them need be honest, giving $`n_h = 1`$ and a distance of about $`a/2\sigma`$. Then 3 to 11 cheaters can split the spike and go undetected by [each of four kinds of test](../../proofs/graupel-masked.md#2-what-a-judge-of-noise-can-see), and seven pass range proofs. "Undetected" here leaves room for a test to hit a cheater with probability as high as 1/2.

## Graupel with masked points

Thin noise, which comes from having more parties sign, gets round this limit. Among $`V \gt T`$ signing parties, at least $`n_h = V - T + 1`$ are honest: nine when all 25 sign at $`T = 17`$. A signer's variance need only be $`\sigma^2/n_h`$, because the pads reveal only the sum of the messages.

Any test must let honest noise through, and in doing so it grants each signer a tolerance: a deviation that the test accepts and inside which a false value can hide. Thin noise shrinks the tolerance by a factor $`\sqrt{n_h}`$.

The conditions under which Graupel with masked points works are $`T + 2f_a \le N \le 128`$ with $`N \lt 3T`$, static corruption, and $`N - f_a`$ or more signing parties. Here $`f_a \ge 1`$, so that $`N \ge T + 2`$. Each signer tests these sizes against the group key, and derives $`n_h`$ and the widths of its noise from the signer set itself. A smaller set can reveal the key, and a dictated $`n_h`$ makes the noise too thin. Only the $`T`$ signers with the lowest numbers have unlock strings, and the same signers deal the mask in a dispute. Each signer forms this set itself: if a request could name fewer, all of them could be corrupt, and a rejected response would open.

### The dispute

Following a miss, a dispute examines a projection. This is a signed sum of coordinates, picked at the place where the miss appears wrong (the largest coefficient of $`\mathbf{z}`$, for example). In a given attempt a signer joins one dispute, no coordinate is used in two projections, and projections never share a mask, because looking repeatedly strips away a signer's noise. The signer tests that every weight of a projection is 0 or $`\pm 1`$ and that its coin is a sign or a bit. It forms the modulus of a projection and the width of its blind itself, since dictated values can remove the blind and reveal the key. If the lock carries a signer's unlock string, the dispute inspects at most one coordinate of that string, which the signer itself draws uniformly among those where the coordinator's reading differs. Inspecting any other coordinate would show another symbol of an unreleased string. A dispute is either on the lock or on the response, and its kind fixes the projections. A signer whose string the lock carries joins a dispute on the response only if the coordinator's reading equals its string in every symbol, and it answers on its string once per attempt. Otherwise the dispute looks at a rejected response. Signer $`i`$'s exact decryption share is denoted $`\mathsf{ph}(i)`$. Along a projection, the noise of signer $`i`$ is its message minus its pads and minus $`\mathsf{ph}(i)`$. It follows that a dispute has to compute the share and the pads before checking that the remainder is short.

The exact shares are points of a polynomial whose degree is below $`T`$. Any signers beyond $`T`$ contribute redundant points on it, which can check the rest. The catch: each share, being a linear function of the key, may be opened only under a mask. The mask is settled first and a random coin is opened later, to stop a cheater from hiding a deviation in the mask. The dispute proceeds as follows:

1. $`T`$ signers deal the mask, a uniform polynomial $`\mathsf{mk}`$ of the same degree. Before step 4, each signer tests its points against a random sum of the dealt polynomials, opened under yet more masks, so that no dealer can place an honest point off the polynomial without being seen.
2. Signer $`i`$ sends one sum: its point $`\mathsf{mk}(i)`$, weighted and scaled as its share is, plus a short fresh blind (a little Gaussian noise that will cover the signer's noise), plus the masks of step 4 with the signs of its pads. No term leaves alone, since $`\mathsf{mk}(i)`$ next to the masked point of step 4 shows the exact share.
3. After all replies to step 2, the coordinator opens a fresh coin $`\varsigma`$ that it committed to in its first request. Each signer tests the opening against that commitment and runs step 4 once.
4. Signer $`i`$ signs the masked point $`\varsigma\mathsf{ph}(i) + \mathsf{mk}(i)`$, and each of its pads multiplied by $`\varsigma`$ and hidden under a further mask derived from the seed that the pad's two partners share.

A message is then tested component by component.

- The share. Masked points, being exact, can be decoded, and $`T + f_a`$ of them convict one that is wrong.
- The pads. A pad's two partners compare their masked pads and open their seed on a signed mismatch. The signature must be on this dispute and the differing entry must be the opener's own, or a seed of two honest parties can be opened.
- The noise. The remainder, $`\varsigma`$ times the noise plus the blind, is public and must be short.

The coin can be a sign or a bit. The deviation and the blind were fixed before the coin was opened: a deviation beyond the tolerance passes for one value of the coin at most, with one exception. For a sign, say, a blind that cancels the deviation at $`\varsigma = 1`$ doubles it at $`\varsigma = -1`$. The exception: a sign misses a deviation near half the modulus. A bit detects that deviation but allows twice the tolerance; a dispute opts for the bit on a coordinate when one look at it shows a large value. No commitment is needed, since decoding fixes the point that carries the blind.

Two more details finish the design. Signers draw noise with twice the variance, because a projection reveals half of the noise's variance. Each signer tests its own remainder before step 4 and declines to sign if it is too long, since its signature would otherwise convict it. A cheater, seeing its result first, can decline in the same way, in which case it is dropped as a silent party is.

## Security

Under one key, both designs produce signatures that an unchanged ML-DSA-65 verifier accepts. They inherit the assumptions Graupel makes: either key-only forgery with $`\mathbf{t}`$ given (rung 1) or the MLWE and SelfTargetMSIS instances of ML-DSA-65 (rung 2), and, for the mechanism, LWE and module-LWE at the sizes Graupel uses (rung 3), ring-LWE (rung 4a), circular security (rung 4b), SHA-3, and the correct-evaluation assumption (the homomorphic circuit is computed correctly). Each design also relies on signatures on messages (rung 1). We give sketches of the arguments. They begin by removing the new steps and then mirror Graupel's games.

The argument for co-held Graupel guesses a seed that is kept from the adversary throughout. With its runner signing correct hashes, audits show nothing new. Everything else is Graupel's proof, with the piece of this seed as the only honest signer. Adaptive corruption is handled by the same guess, making the step that Graupel adds against it unnecessary. The guess loses a factor $`K`$, amounting to 1.6 bits at 2 of 3 and 4.8 bits at 17 of 25. A message is treated as signed once all the hidden seeds have answered on it, in one attempt or spread over several.

In Graupel with masked points, the dispute drops out of the argument on the strength of the three facts below.

- The masked points are uniformly distributed conditional on those of the corrupt parties.
- A signer's noise shows through a projection only under a Gaussian blind, which keeps the width $`\sigma/\sqrt{n_h}`$ hidden.
- Seeds that two honest parties share are never opened.

With these, Graupel's bound for static corruption applies, apart from one open step: the table sampler must be shown close enough to a Gaussian at each of the thinner widths.

The bound in each design has a term for the signatures on messages, and under ML-DSA-65 this term takes away $`\log_2 N`$ bits, $`N`$ being the number of parties. Neither design introduces a new lattice instance. On [a chain of keys](graupel-seed.md#assumptions-closer-to-ml-dsa), a variant of Graupel in which the keys encrypt one another along a chain and not a cycle, both designs would assume ring-LWE where they now assume circular security.

In both designs the hashes of the seeds and the parties' signing keys stand in one public file, which every signed statement names through the key's identifier. At each load a party tests that its own signing key stands at its number, that no key stands twice, and that its seeds meet their hashes, and the dealer erases the seeds. A false key at an honest party's place lets the adversary sign for it and so open a hidden seed. An honest party is never implicated by a certificate, because the judge repeats a computation on inputs signed by the accused. This takes a judge that holds the true file and computes these steps to the same bits as the parties. With masked points, the claim relies on there being at most $`f_a`$ cheaters. Progress has further conditions: an honest coordinator, private links, deadlines, agreement among honest parties on the messages they approve, and, in co-held Graupel, room under the cap on simultaneously open batches (room that any party can use up). Honest parties must also get equal bytes from the evaluation, and a batch takes requests only from the coordinator that opened it. Under these conditions, and with $`f \lt T`$ faulty parties fixed from the beginning, at most $`f_a`$ of them in each group (in all, for masked points), a message passes through at most $`f + 1`$ signer sets, not counting refused blocks, because a set is abandoned only when a faulty party has been dropped from it, and a dropped party is not asked again on this message. When points are masked, the bound holds provided that no honest party declines a dispute.

## Costs

In one round, co-held Graupel convinces any third party, and it tolerates adaptive corruption. Its costs are a signed hash for each piece and noise that limits $`f_a`$. During an audit the coordinator evaluates the block, while each holder outside the signer set retrieves the block's ciphertexts, the same volume of data as a certificate on a piece.

Graupel with masked points convinces the coordinator, and any third party if the false value has been signed. Its noise is kept small by letting more parties sign: at 17 of 25, all 25 evaluate, and in Graupel, 17 do. A cheater who deviates by more than the tolerance is excluded with probability 1/2 in each dispute, frequently without a certificate.

It also offers a weaker guarantee. Nothing stops a party from deviating within the tolerance. Acting through $`\mathbf{z}`$, such deviations spoil a small fraction of the accepted attempts, and we lack a bound on their effect through the hints of the signature. An honest party, too, declines a dispute on rare occasions.

## Limitations

The limitations below run from most to least severe.

Co-held Graupel:

- A certificate on a piece makes its seed public. Until all seeds are replaced and the old ones erased, each convicted party reduces by up to one the number of corruptions that secrecy tolerates. With a threshold of 2 the key should be retired: secrecy then tolerates only one corruption.
- A seed can be opened by a fault, or by two holders whose builds compute a piece's message differently, because one of the two then publishes it. Such a fault counts as a corruption.
- Nothing certifies silence: a runner can withhold its signature.

Graupel with masked points:

- Silence again leaves no certificate. Declining could be taken as guilt only under a bound wide enough that an honest party almost never declines, and in large groups no such bound holds.
- A fault can open a seed that two honest parties share, so it counts as a corruption here too.

Both designs:

- Identification gives out at $`f_a`$ faults, counting crashes. Past that point, spoiled attempts escape detection, the key cannot outlive a seed that all its holders lose or withhold, and a certificate on a masked point can frame an honest party.
- Cloning or resetting a signer discloses the key, and does so sooner than in Graupel, in which one uncloned honest signer protects the batch. If one runner is cloned, resumes a batch after a restart, or draws the fresh string of a batch a second time, the holders of the other seeds learn the key. With masked points, a cloned dealer of masks answers several lists, and a few such answers, each on weights that the coordinator picks, disclose its mask and, if the other dealers cheat, exact equations on the key.
- The arguments presuppose a dealer. Key generation and resharing are open for co-held Graupel, although a certificate on a piece makes new seeds necessary. An audit opens a seed, so in [a plain resharing](../../code/calc/security/attacks-graupel-coheld-road.py) a test that a holder leaves out can give the key. With masked points, resharing and key generation are open, though for key generation there is [a sketch](#graupel-with-helpers-sketch) for $`N \ge 2T - 1`$. Quantum queries are open in both cases.

## Protocol rules

Five rules protect the key, and each is needed: without it, the key is lost or an honest party can be framed.

- A holder of a seed answers only on ciphertexts under the signed digest. Without this rule, queries on other ciphertexts disclose a hidden seed. If an audit's other tests and the digests in labels are dropped too, the same queries disclose all coefficients of the opening key.
- A co-held batch serves one signer set. Otherwise, $`\mathbf{s}_1`$ follows from two challenges on one nonce.
- After a certificate, all seeds are replaced. If they were kept, two parties could assemble the opening key.
- The $`T`$ signers who deal the mask $`\mathsf{mk}`$ answer the test of step 1 once in a dispute, for one list of the dealt points, whose hash fixes the weights of the random sum. A signer adds exactly one point from each dealer. It runs the test of step 1 and sends its masked point only after every other dealer has tagged that same list, under a tag that names dealer and receiver. Repeated disputes would otherwise reveal $`\mathbf{s}_1`$.
- Signatures are computed over the lists and the bounds. Without that, a certificate against an honest party can be built.

## Graupel with helpers (sketch)

When $`N \ge 2T - 1`$, most of the key-share holders are honest. A design in outline, Graupel with helpers, uses this majority to simplify key generation, keep the noise thin and identify cheaters.

The lock stays in place while only $`T`$ parties are online, because replacing it would take fresh shared material or more rounds per attempt. A lock used only once needs fresh shared scalars for each signer and each attempt, and each scalar is multiplied by every part of the decryption that the challenge, which comes later, may read. MAC keys on the opening key are another replacement, and under them the opened test value and the accept bit must each pass a check before the next step, which adds rounds. When all $`2T - 1`$ parties are online, they decode the accept bit themselves and the lock is unnecessary. Each point then travels under a MAC and under flooding noise that serves one value, and a party takes a value only if all $`2T - 1`$ points lie on one polynomial of degree below $`T`$. A party that acts on fewer points can release rejected responses, which reveal $`\mathbf{s}_1`$. The drawback is that any deviation leads to an abort.

## Related work

Both party counts originate in MPC. The count $`N \ge T + f_a`$, for secrecy together with identification of $`f_a`$ cheaters, is taken from [Ishai et al.](../../references.md#ikklp11) (section 4.1), and $`N \ge T + 2f_a`$ from [Hirt et al.](../../references.md#hlmr11) (section 2).

An analogue of the counts, for a message transmitted over several wires, appears in [Dolev et al., 1993](https://doi.org/10.1145/138027.138036). That paper treats secrecy against $`l`$ corrupted wires and delivery despite $`d`$, in the interactive setting and for one-way transmission. [Dowden, 2015](https://arxiv.org/abs/1512.04393) restates these results as Theorems 13 and 12.

Each component builds on earlier work.

- Seeds held by sets of parties, whose outputs add up as pieces, originate with [Micali and Sidney](../../references.md#ms95) (section 3). [Cramer, Damgård and Ishai](../../references.md#pw-prss) convert such seeds into Shamir shares. [Arctic](../../references.md#arctic) fixes its nonces with them.
- Checking by holders appears in [SWIFT](../../references.md#swift) and [Fantastic Four](../../references.md#fantastic-four), where two parties holding the same value vouch for a message, and in [PeerReview](../../references.md#peerreview), where witnesses replay a node. [CSAR](https://www.mpi-sws.org/tr/2008-002.pdf) (section 1), a related work, notes that replay from a seed has a cost, since it reveals the node's secrets. It avoids that cost with proofs about the generator's outputs.
- Certificates for a judge were introduced by [Asharov and Orlandi](../../references.md#ao12). [Hong et al., 2019](../../references.md#hkklw19) use an opened seed alongside a signed transcript as the certificate. [Opened MAC keys](../across/certificates.md) also publish a secret that does no harm.
- [Dwork et al., 2006](../../references.md#dkmmn06) (section 3) size noise for the honest fraction, and [Shi et al., 2011](https://www.ndss-symposium.org/ndss2011/privacy-preserving-aggregation-of-time-series-data/) do so under masks that cancel.
- For testing the noise, the trade-off function of [Dong, Roth and Su, 2019](https://arxiv.org/abs/1905.02383) sets the limit on what a judge can detect in the noise. It quantifies how well any test distinguishes two distributions. The step of examining a projection under a Gaussian blind, without rejection, is borrowed from [Pelican](../../references.md#pelican), which in turn follows [Gentry, Halevi and Lyubashevsky](../../references.md#ghl22).

Several other schemes identify cheaters. [Hermine](../../references.md#hermine) and [Unmasking TRaccoon](../../references.md#unmasking-traccoon) use custom verifiers for this purpose. Unmasking TRaccoon publishes a hash of every pairwise seed and opens a pair's seed when that pair's masks differ. Working with the standard verifier, [TALUS](../../references.md#talus) (section 7.4) identifies faults in preprocessing at $`N \ge 2T - 1`$ and postpones identification for false responses.

Cheaters can also be identified without homomorphic encryption. A public coin toss can force the noise, and a failure is followed by proofs. [Rime with forced draws](../test-split/rime-forced.md) and [Glaze on samples with names](glaze-lasting-forced.md) take this approach. Both are built for ML-DSA-87's verifier with a narrower key (core on rung 3), and both require a public board and an honest coordinator. The former is limited to $`2^{44}`$ attempts.

[Designs against cheaters](../across/cheaters.md) compares every design that handles cheaters.
