# Obstacles in preprocessing and under encryption

The ideas gathered here aim to make a jointly secret nonce, or a hidden test, cheaper or more robust, first through preprocessing and then under fully homomorphic encryption. Assumptions are sorted by the note's [rungs](../ground/assumptions.md).

## Preprocessing between MPC and FHE

### Intermediate preprocessing mechanisms

If every party but one is corrupt, [unaided Moulin](moulin-unaided.md) sends 3.4 MB per signature at a threshold of 17 of 25, and [Graupel](graupel.md) sends about 20 kB. The two are distinguished by [the mechanism](preprocessing-ladder.md) preparing each nonce. Unaided Moulin assembles the nonce out of secret signs, each produced by squaring an encrypted value and opening it. Graupel expands the nonce from one encrypted seed, and a large table is required.

A mechanism between these two would keep communication comfortably under a megabyte for small batches and involve no table. The table lists seven approaches. In all of them the obstacle can be traced to the cost of random bits that are jointly secret.

| Approach | Obstacle |
|-|-|
| Signs shared among the attempts of a batch | long batches for one signer set and a count of opened blocks, as in [Moulin in blocks](block-sessions.md) |
| Thin layers of signs between public orthogonal mixing matrices | closeness to a Gaussian at high degree is a conjecture |
| A private sign on each output of one orthogonal map | the same conjecture for its own map, a generator assumption and very large batches |
| Pseudorandom correlation generators, as in [Li and Song, 2026](https://eprint.iacr.org/2026/283) and [Boyle et al., 2026](https://eprint.iacr.org/2026/257) | computation grows with the number of pairs, and communication drops only in long batches ([silent squares](silent-squares.md)) |
| Succinct garbling of [the single-scalar test](one-scalar-test.md) | each input wire costs a ring element |
| A long-term encryption key with fresh uploads | large keys, as in Graupel, with far more communication |
| A hypothetical nonce at no cost | the rest of an attempt (links to the key, MACs, checks, the coin and the fixed part of a batch) already takes most of the target budget |

Garbling is a case in point. Recent schemes spend as little as one to five bits per gate ([Zhang et al., 2025](https://eprint.iacr.org/2025/1810); [Li, Lin and Lu, 2026](https://eprint.iacr.org/2026/3052)), but input wires cost a ring element apiece, an expense justified only when gates greatly outnumber inputs. [Triptych](https://eprint.iacr.org/2026/3084) garbles in advance the tests that come after the challenge, and those tests have about one gate per input.

An eighth approach, a generator of degree two, seems to leak. With such a generator, each coordinate of the nonce would be a quadratic form in a short seed of signs. Because the products around a cycle of signs multiply to 1, the distribution, averaged over random public signs on the terms, carries mass in moments of order 4 or 6, of which a Gaussian has none.<sup>[proof](../../proofs/lower-bounds/squares.md#7-generators-of-degree-two)</sup> Our conjecture is that this mass leaks the shift at its second-order rate. To keep the loss to at most one nat across $`2^{59}`$ passes while also beating [the estimate of 0.2 MB for Moulin's test on opened squares](../walls/opened-squares.md), a seed would then need to produce upwards of $`2^{35}`$ coordinates.<sup>[estimated](../../code/calc/bounds/squares-quadratic.py)</sup>

It is equally unhelpful to derive bits, nonces or test noise from an encrypted seed and pass them into MPC. Graupel owes its low cost to a conversion to shares that is noisy and local. An exact conversion requires flooding, and the table does not go away.

### Computing the carry against a dishonest majority

When the response is wrapped, the *carry* is the one step performed in secret. It computes the top bits of a sum of $`T`$ private numbers and keeps everything else hidden. The task is a case of arithmetic-to-Boolean share conversion ([Demmler, Schneider and Zohner, 2015](https://www.ndss-symposium.org/wp-content/uploads/2017/09/08_2_1.pdf); [Algesheimer, Camenisch and Shoup, 2002](https://eprint.iacr.org/2002/029); [Coron et al., 2023](https://eprint.iacr.org/2023/896)).

This conversion costs less than a general one, for two reasons. Any error leaves the opened top bits as secret as before, because the honest party's top bits, uniform and independent of all that the computation reads, pad them. Any other opened value, such as a masked sum, needs a pad of its own. A correct carry is still required in every case the public test accepts, since there a wrong carry gives an inequality on $`c\mathbf{s}_1`$. The other reason is that a comparison confined to the top $`k`$ bits goes wrong only in the vicinity of a boundary, and in that region the public test rejects in any case; the mask under which the sum is opened must still be uniform modulo $`q`$ ([Nishide and Ohta, 2007](https://iacr.org/archive/pkc2007/44500343/44500343.pdf); [Ghodsi et al., 2021](https://arxiv.org/abs/2106.08475)).

One approach truncates under a summed integer mask with the method of [Catrina and Saxena, 2010](https://ifca.ai/pub/fc10/31_47.pdf) and, like [TALUS](https://arxiv.org/abs/2603.22109v5) under an honest majority (section 5), also sums the mask's low part. In that case a carry needs one multiplication per random bit of the mask and one per compared bit, a few dozen altogether at passive security. Nothing there ties a party's input to its piece. A cheater that shifts its input changes carries in cases that the public test accepts, and the signatures that then fail reveal the key, so active security takes a range check for each party and coefficient. Since each attempt rounds the 1,536 coefficients of its commitment, a signature amounts to thousands of carries, over a larger prime, whereas the single-scalar test compares one number.

Other approaches do not work either. edaBits-style binary adders ([Escudero et al., 2020](https://eprint.iacr.org/2020/338)) have a cost attached to every pair of parties. Truncation without a comparison leaves the low part triangular, and rejecting until it is uniform again accepts at a rate of one in $`2^{1280}`$. If ties are flagged in public, the flags give bounds on $`c\mathbf{s}_1`$. Shifted and reused masks leak $`16(c - c')\mathbf{s}_2`$.

A generator that delivered masks along with their top bits would change this conclusion. Generating masks with their top bits is [the problem Graupel solves under encryption](graupel-seed.md).

### Packed sharing and robustness

Packed sharing puts $`\kappa`$ values on one polynomial of degree $`f + \kappa - 1`$, and squares are opened at double that degree. An opening has $`N`$ points to work with if a false answer is allowed to abort the run, $`N - f`$ if the run must complete while $`f`$ parties stay silent, and $`N - 2f`$ if it must correct $`f`$ false points. Where the factors are packed in this way, the square is read linearly from the parties' own products, and no MAC or proof accompanies an answer, the bounds for abort, silence and correction are, in that order,

```math
\kappa \le \frac{N - 2f + 1}{2}, \qquad \kappa \le \frac{N - 3f + 1}{2}, \qquad \kappa \le \frac{N - 4f + 1}{2} .
```

The three bounds are proved in Lean,<sup>[Lean](../../lean/Obstacles/Lemmas/Main.lean#L13 "Obstacles.Lemmas.packing")</sup> where a masked square is taken to be an arbitrary polynomial of twice the degree and no protocol is modelled. At 17 of 25 we have $`f = 8`$, and the bounds admit 5 values, 1 value and none. The first bound constrains [Packed Moulin](moulin-packed.md). [Packing the messages alone](../across/seed-engine.md#packing-with-spare-parties) leaves the factors at degree $`f`$ and opens a polynomial of degree $`2f + \kappa - 1`$, so its degree allows $`N - 2f`$, $`N - 3f`$ and $`N - 4f`$ values: 9, 1 and none at 17 of 25. A rule of that engine also caps $`\kappa`$ at $`f + 1`$. Steps that multiply an opened value by a point, as Beaver's triples do, are [outside the bounds](../../proofs/lower-bounds/robust.md#5-silence-limits-packing) too.

A packed signer derived from SPRINT ([Benhamouda et al., 2023](https://eprint.iacr.org/2023/427)) and kept within the third bound has, by a sketch, no need for a check of products. When the hash that sets the test of a dealing leaves out the sharings of zero, one corrupt dealer learns the test's weights and adds offsets in their kernel. These offsets exist as soon as the dealer deals more sharings than the test has equations. In this way the dealer can stall a batch or shift its packed values and escape identification.<sup>[measured](../../code/calc/security/attacks-packed-robust-zeros.py) at 100 parties</sup> The complete signer's security is an open question. The threshold suffers as well: where a chain tolerates a third of its parties being corrupt, its key would tolerate only a fifth.

[Robust packed signing](robust-packed.md) is free of the bounds but loses a batch with every cheater it identifies. In short, robust packing sacrifices either threshold or batches.

### Batch signing as a baseline

When messages can be delayed, the group can sign the root of a hash tree over $`B`$ messages. Each message gets a random blinding leaf beside it, so that a path leaks nothing about the other messages. Every message is sent along with the signature and its path. For 48-byte nodes the overhead is $`48(\lceil \log_2 B \rceil + 1) + 8`$ bytes per message, which comes to 536 bytes at $`B = 1024`$. The group has to sign $`B`$ alongside the root, and the verifier accepts only a path of the length that $`B`$ fixes. Otherwise a corrupt coordinator, which supplies the blinding values, could conceal a subtree behind one of them.<sup>sketch</sup>

Batch signing has precedents in TLS ([Benjamin, 2020](https://datatracker.ietf.org/doc/draft-ietf-tls-batch-signing/)) and in Merkle tree ladders ([Fregly et al., 2022](https://eprint.iacr.org/2022/1730)), and a refined variant is proved secure by [Aguilar-Melchor et al., 2024](https://eprint.iacr.org/2023/492). It adds latency, and it needs a path check that the standard verifier does not perform.

When amortized over a few hundred messages, unaided Moulin comes to kilobytes per message, under one key, with no cap on the number of signatures and no new assumption. Hence batching is a baseline for comparison; short-lived keys are justified for single messages that cannot wait.

### Matching both thresholds of BLS

With a dealt key and static corruption, proofs of threshold BLS allow $`2f`$ of its $`3f + 1`$ parties to be corrupt, and the scheme finishes even if $`f`$ parties are silent. The lower bounds on [preprocessed nonces](../walls/two-thresholds.md) and on [resharing](../walls/handover.md) stand in the way of reaching both thresholds, and for each we conjecture a workaround.

*Depth-one encrypted preprocessing.* The only part of Gyre's circuit needed before the message is the squares. The key of a module-BFV scheme can be shared at degree $`T - 1`$. Every party uploads its contribution encrypted under a vector obtained by hashing a label, the uploads can be summed publicly with Lagrange weights, and any $`T`$ parties can square the sum and open it using partial decryptions that come with proofs.

Labels must be handled with care, because two sums under the same label leak their difference, and the two opened squares then give both values. In addition, the proofs and downloads come to many times Gyre's traffic. This is no more than an idea. A security proof, a proof system and key generation for it are open problems.

*Encrypting new shares to their recipients.* If every new member holds a long-term ML-KEM key, the old committee can reshare non-interactively, provided the ciphertexts are publicly verifiable. [Benhamouda et al., 2020](https://eprint.iacr.org/2020/464) take this approach, and Golden ([Bünz, Choi and Komlo, 2025](https://eprint.iacr.org/2025/1924)) takes it over elliptic curves. A cut-and-choose in the style of [Takahashi and Zaverucha, 2021](https://eprint.iacr.org/2021/1704) encodes a share into 160 encapsulations, of which 134 are opened. According to a sketch, a single run against a classical cheater has soundness error $`\binom{141}{7}/\binom{160}{26} = 2^{-61.4}`$, on condition that the old committee checks masked sums of the code against the true share. Small terms for this check and for decapsulation failures come on top.

Our conjecture is that, done this way, the key retains its threshold from one committee to the next. There are drawbacks: any one cheater can abort a run, no bound on progress is known, an adversary who later obtains $`N - f`$ decryption keys of one committee recovers the key from the public record, and signed statements must never be rolled back. This approach is developed in [Enrolled pads](../chain/enrolled-pads.md).

### A common matrix across key generation runs

Any party can abort key generation and force it to be rerun. For a reduction that guesses which of the $`Q_{\mathrm{kg}}`$ runs completes, the loss is $`\log_2 Q_{\mathrm{kg}}`$ bits.

If all runs share one matrix $`\mathbf{A}`$, the reduction can embed a target in every run under fresh shifts and [incur the SelfTargetMSIS term once across all runs](../../proofs/many-keys.md#2-one-selftargetmsis-target-serves-all-keys).<sup>proof</sup> This echoes [Kiltz, Masny and Pan, 2016](https://eprint.iacr.org/2016/191), [Alkeilani Alkadri et al., 2020](https://eprint.iacr.org/2020/1149) and [Fukumitsu and Hasegawa, 2024](https://eprint.iacr.org/2024/1432).

The improvement is minor. The MLWE term is incurred in every run regardless, and it soon comes to dominate. The embedding has further conditions: an aborted run leaks nothing of its secret, caps on attempts count over all keys, and no secret test depends on the key. Moulin puts its key through a secret test. So small a gain does not warrant departing from FIPS 204, which samples a matrix key by key. [Kyber's designers](https://pq-crystals.org/kyber/data/kyber-specification-round3-20210804.pdf) (section 4.5.3) and NewHope ([Alkim et al., 2016](https://eprint.iacr.org/2015/1092), Section 3) argue for the same choice.

### Glaze in two stages

The hints restrict the width of the noise on $`\mathbf{w}`$ only in the vicinity of the boundaries of the verifier's rounding cells. One option is to open the commitment with wide noise and let the signers refine it at the positions that are close to a boundary.

In [Glaze](glaze.md), a signer's score (its local value of the test statistic) is derived from a small part of the nonce, the *latent*. Although the latent is fixed at the outset, the positions to refine emerge only from the first opening; a second latent and a second coin toss overcome this. With refinements left unbound when the top bits of the commitment open, $`T - 1`$ cheaters [choose among many challenges and forge](../../proofs/local-levers.md#3-a-commitment-that-opens-in-stages). Because no worst-case bound on the shift's length lies close to its mean, a signer with a long shift must scale its score down in secret, and a security argument would require a premise about tails that a norm test does not establish. [A centred parameter set](glaze-centred.md) lowers the weight of the same part of the nonce without an extra premise or a longer proof.

Writing a narrow Gaussian in terms of a wide one and fresh noise appears under the name gradual release ([Koufogiannis, Han and Pappas, 2017](https://arxiv.org/abs/1504.00429); [Whitehouse et al., 2022](https://arxiv.org/abs/2206.07234); [Andersson et al., 2025](https://arxiv.org/abs/2505.22449)), and coding theory calls it successive refinement (Equitz and Cover, 1991). The scaling step goes by the name clipping ([Abadi et al., 2016](https://arxiv.org/abs/1607.00133)).

### Duplicated computation against faults

If a fault skips an addition of the nonce, a share leaks through the response. One generic countermeasure runs every step twice on the same randomness and compares the two results before anything is sent.

It doubles the work, and any lasting fault in code or constants that is already there at the first run [hits both runs of the program](../../code/calc/security/attacks-nilas-run-twice.py). Checks on the output, for instance testing the response against the party's own commitment and key image, are much lighter. Neither countermeasure is a basis for claiming fault resistance.

### Variants of Moulin and Gyre

- *Products from verified square pairs,* with the extraction of [Choudhury, Hirt and Patra, 2012](https://eprint.iacr.org/2012/517). If there are eight cheaters, 25 dealt pairs yield only five, and the same number of dealt random values yield 17. [Gyre on a log](../test-opened/gyre-async.md) takes the better course: it runs the cheap path, checks once and reserves the proved path for failures.
- *Encryption keys for preprocessing kept across batches with no further test.* A failed run [lays bare the secret key of the encryption](../../code/calc/security/attacks-moulin-unaided-kept-engine-key.py); old masks follow, and after them the signing key. [Glaze on a lasting engine key](glaze-lasting-pool.md) begins by testing the noise.
- *Reclaiming a spare nonce on the coordinator's word.* This [opens one nonce twice](../../code/calc/security/attacks-moulin-unaided-reclaimed-nonce.py). The key then follows directly if the dither is kept, and after about $`2^{22}`$ such pairs if it is fresh.
- *Key generation without restarts.* For each of [three simple rules against restarts](../../code/calc/moulin/majority-restart-search.py), a cheater can leave a key unfinished, and under one of them it can also see two keys. Picking the run that counts is an agreement problem, and any rule against rerolls is in all but name a consensus protocol.
- <a id="an-issuer-between-root-and-keys"></a>*An issuer between the [root](../test-skipped/nilas-root.md) and the working keys.* A second, short-lived key certifies the working keys, and for as long as this issuer lives a new working key can be issued without a run of the root. The issuer is gone once any of its own holders crashes, and replacing it means a run of the root. The problem has been moved up one level, nothing more.

## Signing under FHE

The [generic approach](../walls/generic.md), in the style of [Boneh et al., 2018](https://eprint.iacr.org/2017/956), evaluates every step of the signer on ciphertexts. Each of the four designs that follow pulls some steps out of the encrypted evaluation and also chases a goal that proves too expensive. None comes with a forgery bound, and all four would place the computation on rung 4b.

### A stateless signer in three stages

One way to have no state at all is to encrypt a standard key and a seed, derive the nonce from the seed and the message, and evaluate on ciphertexts all of signing except the hash. A first stage opens a commitment masked by noise (as in [Quorus](https://eprint.iacr.org/2025/1163)). A second opens the commitment's carry, which records where adding the noise back crosses a rounding boundary, and a third opens the response.

Misreporting the first two openings would produce a second challenge for the same nonce. Nonetheless, the parties need not agree on what was opened. The input to the last stage is a public claim $`\mathbf{o}'`$ about the true openings $`\mathbf{o}`$, and its output is

```math
\mathbf{z} + \mathbf{r} \ast \Psi(\mathbf{o} - \mathbf{o}') + \mathbf{r}' F ,
```

where $`\Psi`$ is a set of hashed linear forms, $`F`$ is the number of failed range tests, and the pseudorandom masks $`\mathbf{r}, \mathbf{r}'`$ are keyed by the claim and by the input from which the nonce is derived. Sixteen attempts run side by side, so each coordinate of $`\mathbf{z}`$ holds sixteen values, read as one element of the field $`\mathbb{F}_{q^{16}}`$. The nine values of $`\Psi`$, padded with zeros, make one more element, and $`\ast`$ is the product in this field. The term $`\mathbf{r}'F`$ is taken attempt by attempt. Both mask terms vanish when the claim is true and no range test fails. A false claim leaves some form nonzero except with negligible probability, and in a field one nonzero form makes its term uniform under a uniform mask,<sup>[Lean](../../lean/Obstacles/Lemmas/Main.lean#L6 "Obstacles.Lemmas.valve_hides")</sup> so in every other case the output is pseudorandom. The middle stage must be masked the same way, and the forms must be hashed from the claim. If either is missing, [false claims leak the key](../../code/calc/security/attacks-whole-signer-masks.py). The case for security is a sketch, and dealerless key generation is unsolved.

The construction pairs conditional disclosure of secrets ([Aiello, Ishai and Reingold, 2001](https://iacr.org/archive/eurocrypt2001/20450118.pdf)) with masks keyed on each party's view ([Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033)).

Deriving the nonce from the message leaves nothing to preprocess, and a circuit of depth about thirty runs after the message arrives. THED ([Park, Passelègue and Stehlé, 2026](https://eprint.iacr.org/2026/638)) offers passive security at ML-DSA-44 and is cheaper by a wide margin. Its authors report 1.3 s on a GPU and 23.6 kB per party for a run of eight attempts, which produces a signature with probability 0.87. [Graupel](graupel-lock.md) and [Moulin](cover.md) reuse the masking technique in their conditional release.

### Verglas

FROST's first message depends neither on the message to be signed nor on the signer set, and a failed run in FROST identifies a cheater. *Verglas* seeks both properties. It computes its nonce under encryption, as a PRF of the list of first messages.

This makes a party's contribution to $`\mathbf{w}`$ linear in its decryption key share, with public coefficients that become known later. By the relinearization technique of [Brakerski and Vaikuntanathan, 2011](https://eprint.iacr.org/2011/344), its first message includes images of noisy multiples of its key share by the powers of a small base; a coefficient's digits select among these images. After the message, $`\mathbf{w}`$ opens under fresh noise, followed by one masked scalar for the rejection test, with MAC tags that key garbled tables. A sketch argues that a table outputs a party's share of $`\mathbf{z}`$ only for the true scalar and a pass.

The encrypted nonce is light on communication, but the two added goals are costly. The images form a large matrix, and if the first message is not to depend on the signer set, every first message needs a fresh one: each use leaks a hint on its noise, and a restored backup breaks a variant that reuses a matrix under a durable count. Identifiable abort finds a cheater by opening seeds, which makes the design vulnerable to [the leak through identity keys](../across/key-leaks.md#a-leak-through-later-compromise-of-identity-keys). [Graupel](graupel.md) has the same encrypted nonce and fixes the signer set first.

### Rules for threshold decryption

Two rules bind every design in this family. One governs decryption. A decryption share is linear in the key share, which means that a party answering for a ciphertext of someone else's choosing acts as [a decryption oracle](../../proofs/under-encryption.md#1-a-chosen-ciphertext-reads-the-key) for the shared key, and an altered public record suffices to bring this about. To guard against this, a party must decrypt only ciphertexts that it computed from [the record that its share was made with](../../code/calc/security/attacks-verglas-record.py), add fresh noise that it generates, and pad its share with a mask bound to the ciphertext and the decrypting set. A party that rounds its noisy share must [reduce it first](../../proofs/under-encryption.md#2-where-the-noise-must-come-from), since the other order can show the sign of the share. Noise that arises within the evaluation [does not protect](../../code/calc/security/attacks-decryption-noise.py), and noise from a dealer cancels out across a fork.

The other governs the proof. The error in an evaluation depends on the FHE key, but the nonce is pseudorandom only from the standpoint of someone who does not know that key. A proof that leans on the nonce to hide the error is circular on that account. The simplest fix, used by [Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634), is exact arithmetic with a public error bound that holds for all but a negligible fraction of keys, plus local noise analysed in Rényi divergence.

### Outsourced evaluation

The homomorphic evaluation is public and does not depend on the message, so one untrusted party can run it and prove the result to everyone else. The witness is made up of all the digits and remainders in the evaluation, and range checks ensure that the outputs are unique. [Peshawaria et al., 2025](https://eprint.iacr.org/2025/2285) report on proofs along these lines.

In this arrangement signers store only small keys, but the ciphertexts must be sent to them, which throws away the communication savings of encryption. The key is only as safe as the proof system is sound, and a hole in the proof or in the lighter code path [creates a decryption oracle](../../proofs/under-encryption.md#3-a-share-that-is-cut-short). What the proof needs to establish is discussed on the page about [an outside evaluator](outside-evaluator.md).

### One round with a hidden hash suffix

A non-black-box approach can sidestep the [lower bound on one online round](../walls/rounds.md), which treats SHAKE as a black box. The last $`\nu`$ bits of $`\mathbf{w}_1`$ stay under a jointly secret mask when the rest is opened in advance, so no party can compute the hash input early. The rejection test and the release of $`\mathbf{z}`$ also run in secret. According to a sketch, a simulator can then answer without a key, failing with probability only about $`Q_h 2^{-\nu}`$. For this to work, the opened part must differ from attempt to attempt, malicious coordinator or not. Where many attempts can share it, the probability grows by a factor of their number.

The expensive part is evaluating the hash. The last block holds 128 bits of the input, fewer than the 192 hidden bits that category 3 needs. The hidden suffix therefore reaches beyond the last block, and three Keccak permutations must be evaluated sequentially in secret. Under FHE, that work comes after the message. [Cheon et al., 2026](https://eprint.iacr.org/2026/2360) amortize work of this sort over parallel hashes, but one signature has no parallel hashes to offer. Alternatively, each signer garbles the permutations in advance and sends the tables in its first message. This variant has no rejection test, so it can produce only a bounded number of signatures.

Like the proof of Boneh et al. (Appendix F.1), the sketch has two steps, but one step treats SHAKE as a circuit and the other treats it as a random oracle. No one model supports both treatments, so the combination goes on rung 4b. Under an honest majority, the idea is pushed further [with a garbled circuit](garbled-hash.md) and [on seeds](one-round-on-seeds.md).

### Two variants of Graupel

- *A two-stage generator* uses a local generator of depth three to expand a few encrypted bits, under an additional assumption. Ciphertext packing makes its wiring structured instead of random. Its outputs [are distinguishable from uniform](../../code/calc/security/attacks-two-stage-generator.py) when four output ciphertexts get their XOR inputs from one rotation of each of the same three seed ciphertexts.
- *Chained attempts* add a second conditional release, which needs [noise of its own](graupel-cheaters.md): one noise under both gives a cheater the secret of the release. It opens if an attempt is rejected and reveals the statistic of the next attempt in the same round. An opened follow-up attempt that is used again for a later message [opens a route to forgery](../../code/calc/security/attacks-graupel-late-part.py), unless two things hold: a fresh coin shifts $`\mathbf{w}`$ after the message, and the follow-up attempt becomes reusable only on a true accept. Parallel attempts save rounds in a simpler way.
