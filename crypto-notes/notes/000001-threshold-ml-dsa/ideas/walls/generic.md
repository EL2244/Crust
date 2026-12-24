# The generic signer under threshold FHE

Run under threshold fully homomorphic encryption, the entire ML-DSA signer becomes a threshold signer whose output is a standard signature: the unmodified FIPS 204 verifier of ML-DSA-65 accepts it under one long-term key. Each party evaluates all parts of the signer on an encrypted signing key, among them the nonce, the commitment, SHAKE256 and the rejection tests. Decryption is the only step that is shared. All of the following hold for the result:

- no preprocessing, and one round after the message;
- any $`T`$ of $`N`$ signers, where any $`T - 1`$ parties, chosen in advance, may be corrupt, and the coordinator may be corrupt too;
- dealerless key generation, and resharing of the key to a new committee;
- stateless signing.

Each [lower bound in this note](walls.md) marks out a class of threshold signers by a few hypotheses, for instance "each party holds a piece of the nonce", and establishes that the signers in that class all forgo a property one would want. None of the classes that rule out one of the properties above includes the generic signer. It does, however, lie within the class of [the bound on a signer's bytes](signer-bytes.md), which means that under $`T - 1`$ corruptions one signer must send at least 3,159 B.<sup>[proof](../../proofs/lower-bounds/signer-bytes-inside.md#3-two-plain-reductions)</sup> A [packed answer](#statelessness-corruption-thresholds-and-resharing) for a named set among 25 parties is 3.41 kB excluding proofs, with a single decrypted value able to hold 256 bits of signature.<sup>[computed](../../code/calc/atlas/generic-answers.py)</sup> Taken together, the lower bounds exclude particular approaches to the goal rather than the goal itself, and the cost of reaching it is an open question.

The expense of the generic signer is computational. By our estimate, each party spends around 65 core-hours on the hashing for one signature, counting nothing else. Even that number presupposes a fast encryption scheme in which each key encrypts its own secret, an assumption not backed by any known reduction.

## Two baselines

The first baseline departs from the standard verifier. Its verifier holds $`N`$ standard public keys and accepts a list of $`T`$ ordinary signatures made by different parties. For $`f \lt T`$ corrupt parties, fixed in advance, one of the $`T`$ signers must be honest. A reduction guesses which one and answers for it through a standard signing oracle. The gain to a forger is at most a factor $`N - f`$. This baseline runs in one round, with no shared state and no protocol, and sacrifices the single key and the single 3,309-byte signature.

The second baseline leaves the standard verifier in place, at the expense of speed. It puts the whole signer under threshold FHE, as the next section describes.

## Construction

Fully homomorphic encryption allows anyone to evaluate a circuit on ciphertexts without holding any key. [Boneh et al., 2018](https://eprint.iacr.org/2017/956) build from it a threshold version of any signature scheme as follows:

- an encryption of the signing key is published;
- the decryption key $`\mathbf{k}`$, and nothing else, is Shamir-shared modulo a prime $`P`$.

To sign a message, each party evaluates the whole signer on the ciphertext independently. An attempt pairs one nonce with one challenge. Before its tests pass, a plain signer makes about five attempts. A circuit cannot stop early. Instead it contains all 814 attempts that FIPS 204 requires a bounded loop to allow (821 in [NIST's list of potential updates](../../references.md#fips204-updates)). All parties arrive at the same encrypted signature, and a party decrypts nothing that it did not compute itself.

### Decryption shares

Each party answers with its decryption share. Decryption is linear in $`\mathbf{k}`$, so party $`i`$ sends, for each output ciphertext $`\mathsf{ct}`$,

```math
p_i = \langle \mathsf{ct}, \mathbf{k}^{(i)} \rangle + M_i + N! \cdot e_i \bmod P ,
```

along with a proof of correct computation. Interpolating any $`T`$ answers gives the bits of the signature.

In the first term, $`\langle \mathsf{ct}, \mathbf{k}^{(i)} \rangle`$, the party's key share is applied to the ciphertext, and these products, interpolated over $`T`$ parties, give the decryption.

$`M_i`$, the second term, is a mask. It is zero in the unmasked form, the simplest version of the design. Two kinds of mask assist the proof against corrupt parties. A mask built from shares of zero cancels out over any $`T`$ answers. A pairwise mask cancels only if all members of a named signer set have answered. We return to both [below](#statelessness-corruption-thresholds-and-resharing).

The third term is flooding noise, $`e_i`$. If it were left out, an unmasked answer would be an exact linear equation in the share, and [the key can be recovered on a small example](../../code/calc/variants/generic_inputs_toy.py). The flooding is made much wider than the noise already in the ciphertext, so that it also hides that noise.

The factor $`N!`$ is there because of interpolation. Interpolation scales each answer, and with it $`e_i`$, by a Lagrange coefficient. Such coefficients are fractions, and fractions are large modulo $`P`$. For parties 1 and 3 they are $`3/2`$ and $`-1/2`$, and one half is $`(P + 1)/2`$. A factor of $`N!`$ clears all denominators and leaves each product a bounded integer. The noise in the ciphertext also needs a factor of this kind. The reason is that, in the proof, the simulator shifts an answer by a Lagrange coefficient times the ciphertext's noise, and the flooding must hide that shift.

Boneh et al. use $`(N!)^2`$ for both noises. [Cho, Kim and Lee, 2024](https://eprint.iacr.org/2024/1858) (section 1.1) report a gap in that proof, along with a heuristic attack for some $`T`$, $`N`$ and noise bounds, and increase the ciphertext's factor to $`(N!)^4`$. It suffices for the ciphertext's factor to be larger than the flooding's by one factor $`N!`$. With that in mind, we take $`N!`$ for the flooding and $`(N!)^2`$ for the ciphertext. These two factors are the ones chosen in the revised version of [Kim et al., 2026](https://eprint.iacr.org/2026/973) (section 3.5). Applying $`(N!)^2`$ to the product with the share at decryption, Kim et al. need no special form of the ciphertext's noise.

### Answer length

Noise fills the low bits of an answer, and a party rounds those bits off before sending. The circuit has 26,473 output bits, those of the signature plus a failure flag, and they are decrypted individually. When there are 25 parties, rounding cuts an answer to 148 bits, which puts a party's traffic at 0.49 MB per signature.<sup>[proof; computed](../../proofs/generic-short-answers.md#3-the-theorem)</sup> A proof that identifies a cheater is sent on top of this and is bigger; unforgeability holds without it.

## Relation to the lower bounds

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/bounds-generic-walls-dark.svg">
  <img src="../../figures/bounds-generic-walls.svg" width="640" alt="The five steps of signing run inside one encrypted box that each party evaluates alone. Beside each step stands a lower bound and the hypothesis that fails: no party holds a nonce piece, nothing is prepared, nobody queries the hash, nobody refuses, and no rejected response opens. One decryption share leaves the box, and any T shares give a standard signature.">
</picture>

**Figure 1.** Five lower bounds beside the steps of signing that they concern. The bounds all assume that their step happens in the clear, which is never so in the generic signer.

The five lower bounds in Figure 1 each speak to signers in which one of the following occurs in the clear:

- a party holds a piece of the nonce;
- some preparation precedes the message;
- the hash is queried by some party;
- a party declines to answer;
- a response that was rejected is opened.

None of them occurs in the generic signer: nothing is prepared, no honest party refuses, and the nonce, the hash and the tests run under encryption. Decryption shares are all that leave the ciphertext, and any $`T`$ of them combine into a standard signature.

One case is the bound on [one-round signing](rounds.md). Its proof either swaps in a new value for the hash of another message, at a point that no signer hashes, or writes down the points that a corrupt signer hashes. Both routes limit the bound to signers that query the hash as an oracle. No party in the generic signer queries it. There the hash is a circuit evaluated on ciphertexts.

## Security

ML-DSA is a black box to the proof. A simulator computes the honest parties' answers by interpolating backwards from the finished signature. In this way that signature can be taken from a standard signing oracle, and the simulator never calls SHAKE256. The running time of each reduction, to ML-DSA, LWE or a PRF, grows by one evaluation of the circuit for every signing query. Since for the scheme as proved the hash alone takes about $`2^{127}`$ operations, each of these terms can lose about 130 bits against an adversary that is not charged for them, and the dimension of LWE [must make room for the loss](../../proofs/generic.md#10-the-price).<sup>[estimated](../../code/calc/bounds/feasible.py)</sup>

The [assumptions](../ground/assumptions.md) get two separate classifications, one for the signature distribution and one for the mechanism that computes it. For the generic signer:

- the signature distribution rests on the unforgeability of ML-DSA-65 under the standard public key, which is to say the standards themselves;
- the mechanism is backed by LWE at a very wide modulus, a lattice problem at other parameters, as well as by PRFs, a collision-resistant hash, and ML-DSA-87, used to identify cheaters and to generate or reshare a key without a dealer.

One of the two masks brings in a random oracle; the details come below.

This argument also goes through for flat Moraine, the [aggregate](../aggregate/aggregate.md) in which one succinct proof certifies that many standard signatures pass the verifier. The hash in it is, again, only a circuit.

## Statelessness, corruption thresholds and resharing

### Statelessness

In many threshold designs each answer leaks a small amount about the key, and a signer guards against this by tallying its answers and stopping at a limit. Restored from a backup, such a signer becomes a clone with a fresh count, and [cloned signers pool their leakage](leaks-and-counts.md).

This difficulty does not arise for the generic signer. Each party runs a PRF ([Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634)) on the request to get its randomness, and the nonce is computed under encryption from the key and the message. In this way an answer is a function of the keys and the request and of nothing else, and a party that is restored or cloned and asked again repeats the values it sent before. This property needs the request to state everything that determines an answer (the key, the committee, the circuit and the format). As the [page on state](../across/state.md) explains, the nonce is derived from all the inputs on which its challenge depends, so no clone ever uses one nonce for two challenges. The PRF key for the noise must be drawn from fresh and secret coins, since the share can be computed from a known key of this kind. Faults in an evaluation or in a live share lie beyond the model, and such faults [can disclose the key](../../proofs/generic.md#5-no-cap-on-signatures).

A counter is equally unnecessary for new requests. Leakage does not build up, because the flooding is $`2^{192}`$ times wider than all the shifts that the simulator must hide. This width inflates the modulus. For 25 parties the modulus must exceed the noise of the ciphertext by [about 500 bits](../../proofs/generic.md#5-no-cap-on-signatures), and the flooding accounts for 192 of them. More messages lengthen [the time of the reductions](#security) instead.

### Any number of corrupt parties below $`T`$

When $`f`$ parties are corrupt, a [definition of forgery](../ground/definitions.md) must state at what point a message counts as signed. The natural choice puts that point after $`T - f`$ honest parties have answered, and no earlier. For $`T = 17`$ and eight corrupt parties, this comes to nine honest answers.

It is hard for the unmasked form to satisfy this. Honest answers all depend on the signature, which forces the simulator to have the signature as early as the first honest answer. That comes too soon. Under plain unforgeability, a reduction cannot use a forgery on a message for which it has already queried its signing oracle. At 17 of 25, guessing a set of $`T - 1`$ parties that holds the corrupt ones and those that answer on the forged message loses up to 21 bits ([Bellare, Tessaro and Zhu, 2022](https://eprint.iacr.org/2022/833)).

A mask made from shares of zero overcomes this problem ([Ebrahimi and Yadav, 2024](https://eprint.iacr.org/2024/2078); for Shamir shares, [Kim, Lee et al., 2026](https://eprint.iacr.org/2026/973), section 4). The mask $`M_i`$ of party $`i`$ is the inner product of a hash of the request with its Shamir share of the zero vector. The same form appears in Agrawal, Stehlé and Yadav (section 5.1), there for partly adaptive corruption. As evaluations of a polynomial that vanishes at zero, the masks cancel among any $`T`$ answers. Under LWE the first $`T - 1 - f`$ honest answers appear uniform, and the simulator does not need the signature until the next one. In the argument this hash, which does not belong to ML-DSA, is modelled as a random oracle.

Pairwise masks go further ([del Pino et al., 2024](https://eprint.iacr.org/2024/184); for decryption shares, [Colin de Verdière et al., 2026](https://eprint.iacr.org/2026/031)). Any two parties share a key, and one of the two adds what the other subtracts. The masks cancel only after all members of a named signer set have answered, and this allows the simulator to hold off until the last honest party of the set.

Under static corruption the unmasked form is secure against quantum attackers, as are both masked forms.<sup>[proof](../../proofs/generic-quantum.md#2-the-theorem)</sup>

Answers in the pairwise form are also shorter. Knowing the signer set, a party applies its Lagrange coefficient before sending, which leaves no fractions to clear and no need for factorials. After the noise is rounded away, an answer is left with 7 bits for each signature bit, or 23 kB per party<sup>[proof; computed](../../proofs/generic-short-answers.md#3-the-theorem)</sup>, when the setup is made for this format of answer. Of those seven bits, one carries the signature bit and the other six exist only to leave room for noise. That room can be pooled. Decryption can put a bit at any chosen scale, and then one decrypted value can carry 256 bits of signature ([Brakerski et al., 2019](https://eprint.iacr.org/2019/720), after Micciancio), which shortens answers further.<sup>[proof; computed](../../proofs/generic-short-answers.md#4-lengths)</sup>

### Key generation and resharing

The secret being shared is a decryption key modulo a prime, and no bound applies to the size of its shares. That allows generic secure computation, equipped with a common reference string or with more rounds, to generate such a key with no dealer. The same computation can reshare the key to a new committee any number of times, as proactive resharing does for [Schnorr and BLS keys](../ground/yardsticks.md#key-generation-robustness-and-resharing). Noise does not accumulate, and the public key stays fixed throughout. Any cheater can abort a run unaided, and the security bound gets larger with the number of key generations. There are proofs of security against static corruption for signing, key generation and resharing. For the last two, the proof takes secure protocols as given, and for resharing a protocol that stays secure over many runs under the same reference string.<sup>[proof](../../proofs/generic-resharing.md#2-the-theorem)</sup> For the unmasked form, leaving the encryption abstract, the Lean development establishes decoding and unforgeability, against classical forgers, for a dealt key that is never reshared, with a message counted as signed at the first honest answer.<sup>[Lean](../../lean/LowerBounds/Generic/Main.lean "LowerBounds.Generic.at_standard, signs_valid")</sup> The model gives each answer fresh noise and attaches no proofs to answers, and we offer no instantiation of its encryption that both hides and decodes. Its signer and verifier follow FIPS 204, with each loop bounded. The theorems hold for any choice of these bounds, with the forgery term taken at those same bounds ([bounds in Lean](../../lean/BOUNDS.md#s4)).

Resharing comes with three conditions:

- No committee exceeds the $`N`$ fixed at setup, and the modulus depends on that $`N`$.
- The old parties approve the new committee and its threshold, and sign the pair together with the material they deal.
- Once a fully signed output is recorded in a log all parties agree on, they erase all of their keys, including backups.

Signing is stateless, unlike key generation and resharing. No test detects lost or rolled-back storage, so a party that suffers it comes back under a new identity. Which members of a committee are corrupt is decided before any honest party draws keys for it, and, for a generated key, before the reference string is drawn. A party corrupt at any point during a run is deemed corrupt both before and after it.<sup>[proof](../../proofs/generic-resharing.md#1-the-model)</sup>

### Comparison with threshold BLS and FROST

In the form whose mask comes from shares of zero, the generic signer has these properties of threshold BLS:

- one round, with any $`T`$ of $`N`$ signing;
- an output once any $`T`$ honest answers arrive;
- a false answer names its sender;
- unlimited signatures, stateless signing, and resharing.<sup>[proof](../../proofs/generic-resharing.md#2-the-theorem)</sup>

[FROST](../ground/yardsticks.md) offers fewer of them. It holds nonces from its first round to its second, and with cheaters present it can finish only with ROAST. If ML-DSA-65 is strongly unforgeable, then under a dealt key a forger cannot produce a second signature on an already signed message either.

Two properties are not attained. First, a message has many valid ML-DSA signatures, and without preprocessing, a public test that lets only one of them through per request would call for [unique signatures](../../proofs/aggregate-limits.md#2-strong-unforgeability-needs-unique-signatures), like those of BLS. FROST prepares its nonces and [has such a test](../../proofs/generic.md#6-the-stronger-notions).

Second, [adaptive corruption](../across/adaptive.md), where the adversary corrupts parties as the game runs, costs more. In what follows, the key is dealt and queries are classical.

- The form masked by shares of zero tolerates $`T - 1`$ parties corrupted adaptively, if the standard signer may be called once for each message at which the mask's hash is read. Its loss grows with the number of messages, and on the proofs, the commitments and the PRF that derives randomness from the request, it is multiplied by $`2\binom{N}{T-1}`$.
- For the unmasked form, the reduction keeps the key and runs the forger once, and it must guess the corrupt set.

Key generation and resharing under adaptive corruption call for adaptively secure protocols, and the binomial factor is paid once for each epoch.<sup>[sketch](../../proofs/adaptive-other-forms.md#3-the-whole-signer-under-fhe)</sup>

## Cost

Each party runs 814 attempts, while a non-threshold signer runs five or so. Those attempts amount to 27,678 Keccak permutations under encryption, sixteen of them sequential ([the count](../../proofs/generic.md#10-the-price)). Table 1 estimates the cost of the hash only, from published rates for homomorphic SHA3.

**Table 1.** Cost of the hash alone, for one party and one signature.<sup>[estimated](../../code/calc/bounds/feasible.py)</sup>

| Published rate | Our estimate |
|-|-|
| 8.5 s per permutation on one CPU thread, the amortized time measured by [Seuré and Suvanto, 2026](https://fhe.org/conferences/conference-2026/resources/posters/%5B21%5D%20-%20Faster%20Homomorphic%20Evaluation%20of%20SHA3.pdf) | 235,000 core-seconds, or about 65 core-hours |
| 68 s, the latency of that work | 18 minutes for the sixteen in sequence |
| 3.4 ms per hash amortized over a batch, as reported by [Cheon et al., 2026](https://eprint.iacr.org/2026/2360) on their hardware | 94 s, with one hash taken as one permutation |

The three rates were all measured on ring-based schemes that refresh ciphertexts by bootstrapping, and such a scheme's keys encrypt its own secret. Security for such keys goes by the name of circular security. No reduction for it is known. The threshold FHE in the security argument is built on LWE with a very wide modulus. It has no need for circular keys because it does not bootstrap. The same lack of bootstrapping drives its modulus and dimension to sizes nowhere near practical.

Verifying an answer is as expensive as computing it. Each answer comes with a proof about one ciphertext, and a checker must repeat the evaluation of the circuit to learn what that ciphertext is.

A server without secrets can [carry out the evaluation for all parties](../test-hidden/outside-evaluator.md), an arrangement Graupel also allows, and each signer is then left only to decrypt what it receives. As a signer did not compute the ciphertexts it decrypts, the server must sign them together with the key's data and the message representative. A dishonest server can nevertheless learn the key unless it is made to prove its evaluation: it hands out ciphertexts whose plaintexts are the key's bits, and the signers decrypt them. At 17 of 25 with ideal evaluations, [one request discloses <b>s</b><sub>1</sub> and a forgery is accepted](../../code/calc/variants/outside_eval_barrier.py).

### Cheaper designs

Cheaper designs carry out some steps outside the ciphertexts, and each step so moved comes under the matching lower bound.

- THED ([Park, Passelègue and Stehlé, 2026](https://eprint.iacr.org/2026/638)) hashes in the clear while keeping the nonce encrypted. It is thereby subject to the bound on one-round signing and needs a second round.
- [Graupel](../test-hidden/graupel.md) is built around THED's good idea of an encrypted nonce. From the point the message is known, Graupel evaluates no deep circuit on ciphertexts. To get there it needs more rounds and a proof that programs the hash. Its circular keys can be swapped for [a chain of 39 keys](../test-hidden/graupel-seed.md#assumptions-closer-to-ml-dsa) free of cycles, as Graupel does not bootstrap. That form is a sketch with a larger table, measured by [a replay on dealt keys](../../code/prototypes/graupel-acyclic/README.md).

The space between the generic signer and THED and Graupel holds [four more designs](../test-hidden/obstacles.md#signing-under-fhe). In settings with a majority or with helpers, [a dispersed form](generic-dispersed.md) of the generic signer cuts what each signer sends to about a seventh of a signature among 25 parties (468 B if 17 answer with eight corrupt), without changing the computation. Signing in two and in three rounds without FHE is examined in [a companion page](../test-split/corner-rounds.md).

Whether a design can combine all these properties for kilobytes and milliseconds, as FROST does, [is an open question](../across/open.md).

## Credits

The generic signer is the threshold FHE of Boneh et al., using the noise factors of Cho, Kim and Lee and those of Kim et al. We owe the derivation of randomness from the request to Agrawal, Stehlé and Yadav. The mask built from shares of zero is credited to Ebrahimi and Yadav and to Kim, Lee et al.; the pairwise mask, to del Pino et al. and Colin de Verdière et al. Packing many bits into one decrypted value is the work of Brakerski et al., with Micciancio as a precedent. Our resharing of the key to a new committee, with the old shares erased, follows [proactive resharing](../../references.md#proactive-resharing).
