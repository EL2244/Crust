# One-round threshold ML-DSA by garbling the end of the challenge hash

We present a threshold signer for ML-DSA that lets a large group sign in one round after the message. The signer has one long-term key and does not use homomorphic encryption. The challenge hash is computed in the clear except for its last steps, which run in garbled circuits. The design builds on [the bound on rounds](../walls/rounds.md) and [Moulin in two rounds](moulin-two-rounds.md).

ML-DSA derives the challenge $`c`$ by hashing the message $`\mu`$ and $`\mathbf{w}_1`$, the high bits of the commitment. A threshold signer sets up the commitment before the message arrives. Unless the request binds about 155 more bits, one round after the message fails as soon as one corrupt signer in league with a corrupt coordinator can compute $`c`$ by itself once $`\mu`$ is known. That signer could enumerate challenges, hunting for one that suits it, and according to [the bound on rounds](../walls/rounds.md) the protocol then breaks. The bound speaks only to signers that access the hash as an oracle. Homomorphic encryption sidesteps it, with [core-days of work](../walls/generic.md) as the cost.

The garbled tail escapes the bound by other means: garbled circuits and hashes. $`\mathbf{w}_1`$ has its last 224 bits hidden. The hash does not touch these bits before its final steps, which are the only ones computed in garbled circuits. The circuits are prepared before any message is known, and the coordinator evaluates them once the message has arrived. Until the honest signers have answered, 224 of the input bits behind $`c`$ are known to no corrupt party.

The threshold is $`T`$ of $`N`$ signers, and $`N`$ does not exceed 100. Corruption is static and affects $`f`$ of them. Attempts are preprocessed by a set of parties with an honest majority. This restricts $`f`$ to two cases: $`f \lt T/2`$, or $`f = T-1`$ when $`2T-1`$ parties prepare. No trust is placed in the coordinator. A lying party makes signing abort, and the abort is not attributable to anyone. For security there is only a sketch, and one of the theorems it relies on is unproved.

## The garbled part of the hash

The hash input $`\mu \Vert \mathbf{w}_1`$ is 832 bytes long. SHAKE256 absorbs input 136 bytes at a time and applies one Keccak permutation to its 1,600-bit state after every block; here that makes seven permutations. SampleInBall then hashes this output again and distributes 49 signs over 256 positions to obtain $`c`$.

In preprocessing the parties open all of the commitment $`\mathbf{w}`$ but its last 56 coefficients. Those are covered by a shared mask, the tail mask. Their high bits, four per coefficient, constitute the hidden tail, the 224 bits that end the hash input.

When $`\mu`$ is known, the input to the first five permutations is entirely public, and each signer computes them in the clear. Just two permutations involve the tail. SampleInBall contributes a third, bringing the number of garbled permutations to three (Figure 1).

These three permutations are garbled during preprocessing by $`f+1`$ parties, the garblers. Each circuit is the work of one garbler, so none is built jointly. Because there are $`f+1`$ of them, at least one garbler is honest. A circuit releases the part of the signature that belongs to its garbler, and the coordinator adds these parts together.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/garbled-tail-dark.svg">
  <img src="../../figures/garbled-tail.svg" width="640" alt="The input of the challenge hash in seven blocks. Five run in the clear. The last two hold the hidden tail and run in a garbled circuit with SampleInBall, whose output wires release the test value, its labels and the response.">
</picture>

**Figure 1.** The coordinator does not learn $`c`$ before the tail opens, and by that point every honest garbler has answered, none of them for more than one message.

Privacy of the wire values is not required of the circuits, because $`\mathbf{w}_1`$ and $`c`$ become public after every honest signer has answered. The one guarantee needed is that the coordinator, which holds one label per wire, obtains the labels of the true values and none for the false ones. Privacy-free garbling provides this at one ciphertext per AND gate ([Frederiksen, Nielsen and Orlandi, 2015](https://eprint.iacr.org/2014/598); [half gates](https://eprint.iacr.org/2014/756)).

Two further reductions apply. First, Keccak's nonlinear step $`\chi`$ operates on rows of five bits, each costing five AND gates. Because the evaluator is allowed to know its wire values, a row can be converted with four ciphertexts into a one-hot vector of 32 wires. Exactly one of its wires, the one for the row's value, carries a 1, and every function of the vector is then free ([Heath, 2024](https://eprint.iacr.org/2024/139), §4.1, at half the cost of [Heath and Kolesnikov, 2021](https://eprint.iacr.org/2022/798)). Second, SampleInBall keeps track of its 49 positions with equality tests.

With these savings the three permutations take 90,432 ciphertexts instead of 115,200, which is three permutations of 24 rounds at 1,600 per round. The circuit of the [seed-based variant](one-round-on-seeds.md) adds 8,072 ciphertexts for SampleInBall, 112 for an adder on its hidden input and 438 for one-hot vectors on blocks of $`c`$, for 99,054 in all. At 25 bytes per ciphertext this is 2.5 MB ([count](../../code/calc/variants/one_round_tail_toy.py)). Run in the clear, this circuit agrees with FIPS 204 on 5,998 of 6,000 tails, and on the other two it runs out of bytes ([output](../../code/calc/variants/one_round_tail_toy.out)). A step that finds no byte falls back on a default place, because each one-hot vector must have [exactly one wire at 1 on every input](one-round-on-seeds.md#rules-that-guard-the-offsets-and-the-key). Otherwise a ciphertext reveals the offset between a garbler's labels, and with it a key share.

## Releasing the final message from the circuit

A garbler garbles before $`c`$ is known to anyone, so its final message, which it would otherwise send after seeing $`c`$, must come from the output wires of its circuit. The message has the same contents as in [Moulin in two rounds](moulin-two-rounds.md):

- shares of $`v`$, the test value on which the rejection test decides;
- labels on $`v`$, which small tables map to the verdict;
- a share of the response $`\mathbf{z}`$.

Everything here is affine in the coefficients of $`c`$ with the exception of one term. Each part has the form of a constant plus a sum over output wires, and in that sum every wire's bit multiplies a secret.

Here is how a sum of this kind can be released. For a wire with bit $`x`$ and labels $`L_0, L_1`$, whose bit multiplies the secret $`\beta'`$, the garbler publishes $`\beta' - H'(L_1) + H'(L_0)`$, where $`H'`$ is a hash. The evaluator, which holds $`L_x`$, hashes that label and adds the published value if $`x = 1`$. For both values of $`x`$ it obtains $`H'(L_0) + x\beta'`$, while $`\beta'`$ is hidden by the hash of the label it does not have. A constant accompanying these values cancels the masks $`H'(L_0)`$ of all wires in the sum.

Releasing the product $`c\mathbf{s}_1`$ needs a vector for every one-hot block of output wires, with a block encoding the signs of $`c`$ at a few positions. In the seed-based variant the circuit has 37 of these blocks. On its block, each vector is an outer product ([Heath and Kolesnikov, 2021](https://eprint.iacr.org/2022/798)).

A consequence is that a coordinator holding both labels of one wire would learn the wire's secret and, with that, a key share.

### Flattening the key's spectrum

The non-affine term is contributed by the rejection test. The test in Moulin depends on a single number, the log-ratio $`\theta`$. The shared nonce is about $`2g`$ times the signature's nonce, with the scales $`g`$ public. The shift that the key causes in the shared nonce is correspondingly $`\pmb{\nu} = 2gc\mathbf{s}`$, and the squared length of that shift appears in $`\theta`$. Once $`c`$ is moved across the inner product, $`\lVert\pmb{\nu}\rVert^2 = 4\langle cc^\ast, \Gamma\rangle`$, where $`\Gamma = \sum_i g^2s_is_i^\ast`$. The challenge does not appear in $`\Gamma`$, which is determined by the key. Being quadratic in $`c`$, the expression cannot be produced by any sum of wire bits.

The design forces this term to be constant. Evaluating $`\Gamma`$ at the roots $`\zeta`$ of $`X^{256}+1`$ assigns each root a weight $`\Gamma(\zeta)`$. A public $`C`$ is chosen to exceed every one of these weights. The key is then extended by a hidden polynomial $`s_a`$ satisfying $`\Gamma(\zeta) + \lvert s_a(\zeta)\rvert^2 = C`$ at every root, after which all roots carry the same weight. The number of nonzero coefficients in a challenge is $`\tau = 49`$. Parseval's identity then shows that the shift and the extra part $`2cs_a`$ jointly have the same length for every challenge:

```math
\lVert\pmb{\nu}\rVert^2 + \lVert 2cs_a\rVert^2 = \frac{4}{256}\sum_\zeta \lvert c(\zeta)\rvert^2\, C = 4\tau C .
```

A pad of 256 hidden coordinates is appended to the nonce; $`2cs_a`$ shifts them, and they are never revealed. The test is applied to the extended vector. With the pad, its statistic is a constant plus a linear function of $`c`$, which is a form the circuits can release. A small $`C`$ means a short shift, and key generation resamples until every weight is less than $`C`$. With $`C`$ above the mean weight, the padded shift is longer than the unpadded one. A longer shift lets fewer attempts pass, and the pad itself must be prepared.

The [rejection theorem](nonce-from-signs.md#a-rényi-divergence-bound-for-the-approximate-nonce) behind the test is formulated for a nonce that has no pad. This design's open step is to restate that theorem for the padded nonce. The [seed-based variant](one-round-on-seeds.md#rejection-test-with-a-padded-nonce) draws its nonce from tables a coordinate at a time, and for a nonce drawn that way the padded version of the theorem is [proved](../../proofs/one-round-on-seeds.md#2-the-padded-test). For the nonce used here, that version has not been proved.

## Protocol

Any attempt may fail the rejection test. Each message is therefore given a list of prepared attempts, and the coordinator tries them in order until one passes.

1. **Preprocessing.** An honest majority of the preparing parties generates the attempts. Working attempt by attempt, it:
   - checks that the shares of the tail mask are points on their polynomials;
   - opens all of $`\mathbf{w}`$ except the tail;
   - runs the checks of [Moulin in two rounds](moulin-two-rounds.md#protocol) on masks and openings, without which a corrupt shift can open a rejected attempt;
   - adds up the terms that tie labels to shares, including the published values and constants given above, under pads that cancel in the sum. The sum that holds the tail mask and its labels is also covered by a hash of every garbler's stream key (below), so that the tail does not show early. Each pad and each call of $`H'`$ names the batch, the attempt and its place.

   Each garbler then draws a fresh key (its stream key), encrypts its circuit, tables and masked shares under it, and uploads the ciphertexts.
2. **Signing message.** A garbler may release its inputs only when every honest signer is in the same session.
   - A signer answers only for a message approved for this key, and forms $`\mu`$ and the states after the public permutations itself. It checks that the batch is one that it prepared for this key, that the listed attempts belong to this batch, and that the signer set has $`T`$ or more distinct holders, among them itself and all garblers (with helpers, exactly the signers of the batch). A smaller set would sign with fewer than $`T`$ approvals.
   - It hashes its view of the session into a digest: the hash of the batch's transcript, the signer set, the list of attempts, $`\mu`$, these states and the public high bits of the masked tails.
   - It sends every garbler a tag, computed by hashing its own name, the garbler's name and that digest, in this order, under the key it shares with that garbler. Without the order of names, the tag that one garbler sends another would also serve as the tag in the opposite direction.
   - The request names the list. A garbler checks that its attempts are distinct and unused, and marks them as used in the same act in which it sends its tags and its ciphertext, so that no tag leaves before the marks. It feeds the circuits the labels of the 1,600 state bits left by the five public permutations.
   - The garbler derives, from the same keys, the tags addressed to it. It encrypts these labels and its stream key under all of those tags, then sends the ciphertext. Each attempt has separate labels and a separate stream key, and its ciphertext also needs, from every earlier attempt on the list, a seed that opens only on a rejection. Without this, a later attempt could open early, be freed in step 4 and answer a second message, which would reveal the key.

   Decryption succeeds only if every honest signer holds the same view as the garbler.
3. **Evaluation.** The coordinator evaluates each garbler's circuit, sums the garblers' shares of $`v`$ and their labels, and looks up the verdict in the tables. On a rejection the next attempt on the list is opened. On a pass, $`\mathbf{z}`$ is opened.
4. **Reclaiming attempts.** Each garbler holds an accept seed that is opened only on a pass. When a garbler sees its accept seed for a given attempt on a list, it frees for another message only the attempts that come after that one, since their tails are still hidden, and then forgets the list. Accepting a seed for an earlier position would free attempts that have already opened, and reusing them would reveal the key.

The single-use rules are there to protect the key. A repeated entry in a list, or a second reclaim, puts two labels on one wire. In both cases the coordinator learns a key share, as noted earlier. Cloning or resetting a garbler does the same, so a party that restarts drops its prepared attempts. A key of this form also serves no other signing protocol, in which a prepared nonce could answer a second challenge.

## Security

The sketch has two steps, and they do not compose into one bound. The setting is one key with at most $`2^{60}`$ attempts. For this argument, a message is signed once all honest signers of a session have answered.

In the first step $`H`$ may be any fixed function, so no model of the hash is needed. This step argues that the protocol is as secure as one signer acting in two stages:

- first it reveals all of $`\mathbf{w}`$ except the tail;
- after $`\mu`$ arrives, it reveals the tail, the test value and the response.

In the second step $`H`$ is modelled as a random oracle, and this signer is reduced to MLWE and SelfTargetMSIS. The tail remains uniform until the message is fixed, and this leaves room to program $`H`$ there. A hash query guesses the tail with chance $`2^{-224}`$, so the loss is of order $`Q_h2^{-224}`$ for $`Q_h`$ queries. The number of open attempts does not enter it, and no session has to be guessed.

SHAKE appears as a circuit in the first step and as an oracle in the second. Modelling SHAKE as an oracle is the heuristic already made in the proof of ML-DSA, applied here to another signer. With no single model spanning the two steps, the combination has no known reduction to a studied problem (rung 4b on [the ladder of assumptions](../ground/assumptions.md)).

SHA-3 instantiates the other random oracles as well, so the garbled permutation underlies them too. Handling them as separate oracles is a heuristic of the same sort. Each step is classical.

The assumption for the core is set by the choice of key. The design uses the [lopsided key](moulin-keys.md), whose MLWE instance is not the standard's. For the core this means MLWE at a non-standard distribution (rung 3). The standard key would tie the core to ML-DSA-65's lattice problems proper (rung 2). Against that, the standard key shifts the nonce further, so key generation keeps a smaller share of its key draws, and the reduction loses the logarithm of that share in bits.

## Other one-round designs

Three further designs share the property of signing in one round after the message.

### Garbled tail for any signer set

Every one of the $`N`$ parties garbles in this variant, with no sums formed in advance. Parties retain their Shamir points while the coordinator interpolates over whichever parties sign. Setting $`N = 3f+1`$ and $`T = 2f+1`$ ensures that any two signer sets share an honest party, which answers only once per attempt. Each party therefore checks that the set has $`T`$ or more distinct members. As a result, the prepared material depends neither on the message nor on the signer set, as with FROST. The penalty is bandwidth, since each of the $`N`$ parties transmits a complete circuit per attempt.

Because points leak more than sums do, the preprocessing check has to be broader. Under a mask shared at degree $`2f`$, each party releases the product of two of its points:

- its point of a bit of the tail mask;
- its point of the secret offset between a garbler's two labels.

If a corrupt party dealing the mask moves one honest party's point of one bit, the honest party's release misses the polynomial through the other releases by a multiple of its point of the offset. The offset then follows from the released points. The offset exposes both labels of every wire, and those labels expose the key, all within a single session. Consequently, the check that shares lie on their polynomials has to read the points of all $`N`$ parties, and its random coefficients are drawn only after all points, and the masks that hide the check, have been dealt.

### Garbling a whole attempt

Here two of three parties garble all eight permutations (the seven of the hash and the one of SampleInBall) and all of FIPS 204's tests from one seed ([Mohassel, Rosulek and Zhang, 2015](https://eprint.iacr.org/2015/931)), while the third evaluates. The hash is garbled without privacy and the tests with it. Each garbler sends half of the circuit and a hash of the other half, which the evaluator checks. A seed serves one attempt, and the rules on lists, reclaims and restarts hold as above. The argument is that for every fixed $`H`$ this reduces to the stock signer (unmodified FIPS 204) with one static corruption, which would put its core on the standards themselves (rung 1). Its requirements are:

- a dealt key;
- a batch of prepared values, with no protocol specified for them;
- hashes outside the SHA-3 family for garbling, channels and the batch.

Communication is heavy. Counting only the eight permutations, each garbler sends over 15 MB per signature (8 × 30,720 ciphertexts of 25 bytes, half from each garbler, over the stock signer's [5.1 attempts](../ground/mldsa.md#rejection-tests-rounding-and-hints)), before the tests are included.

### Gadget token on a joint nonce

Rather than escaping the bound on rounds, this design respects it, because its signers hash in the clear. The request moves the commitment instead, much as the binding factor does in FROST, so any challenge enumerated before the request is useless. Each of $`f+1`$ designated parties publishes a token of narrow commitments beforehand, as in [one round by tokens](../test-split/one-round.md). Each commits to its token by a hash before any token is opened, since a corrupt party could otherwise cancel the others. Digits of the request's hash select a combination of these commitments that moves $`\mathbf{w}`$. A token serves one list and is never freed, and the parties' terms of $`\mathbf{z}`$ carry pads that cancel only on one digest, so that the short terms from the tokens cannot be separated from $`\mathbf{z}`$. No proof has been written for this design, and the terms it would inherit from another signer are classical and guess a request. [Two nonces](two-nonces.md) make the token smaller but bring in a new assumption.

## Comparison with two-round signing

The obvious point of comparison is [majority Moulin in two rounds](moulin-two-rounds.md), whose core sits on rung 1 or 2. Relative to it, the garbled tail saves one round but has two drawbacks:

- For each attempt on the list, every garbler sends a garbled circuit. Even the three permutations amount to 2.26 MB in any form (90,432 ciphertexts of 25 bytes), and the seed-based variant's circuit is 2.5 MB.
- Its core sits on rung 3, and the join between its two proof steps is made on rung 4b.

If a list fails, as it can, another round is needed. This design is preferable only when a round is much more expensive than bytes.

The [seed-based variant](one-round-on-seeds.md) alters this comparison. In it, the garblers take turns and need not be signers, any 17 of 25 sign under the standard key, and the pad's theorem is proved. Were the variant described here, with pairwise keys, to take turns among 25, it would send a similar circuit, 0.89 MB per attempt for each party. That circuit comes to 76% of the seed-based variant's traffic per signature ([count](../../code/calc/variants/one_round_costs.py)).

## Limitations

- The rejection theorem is unproved for the padded nonce.
- Key generation builds the pad polynomial $`s_a`$ out of 128 checked square roots, which the sketch takes as dealt.
- Lacking a specified resharing, a key cannot be moved to another committee.
- A false garbled table from one garbler spoils each attempt, and the cheater is not identified.
- Storage at the coordinator runs past 20 MB per attempt with nine garblers, and that is for the permutations only: nine circuits, each of 90,432 ciphertexts of 25 bytes.
- The one-time pads on messages are derived from long-term pairwise keys. For this reason, security against adaptive corruption is not shown.
- Cheaper one-round circuits each have a flaw:
  - a circuit built from two permutations hides just 128 bits;
  - a single small prime for the test value leaves the test open to removal by a corrupt shift;
  - a public window test of Gyre's kind calls for tags on all 2,816 values.

## Related work

A circuit can be garbled before the online phase, which then only sends input labels to an evaluator. This is a general technique ([Wang, Ranellucci and Katz, 2017](https://eprint.iacr.org/2017/189)). On a public input like $`\mu`$, one round suffices. [Garg, Ishai and Srinivasan, 2018](https://eprint.iacr.org/2018/909) and [Ananth et al., 2018](https://eprint.iacr.org/2018/572) have each party garble its own last message, and the design here does the same. Dilithium's hash has a public prefix, which [Cozzo and Smart, 2019](https://eprint.iacr.org/2019/1060) (§3.1) absorb in the clear. [HAETAE](https://eprint.iacr.org/2023/624) decides which keys to reject from their weights at the roots of unity.

Some other designs sign in one round. The universal thresholdizer ([Boneh et al., 2018](https://eprint.iacr.org/2017/956)) achieves this with homomorphic encryption, while [ML-DSaaS](https://eprint.iacr.org/2026/814) uses a salt from an honest party. Like the design here, [Triptych](https://eprint.iacr.org/2026/3084) garbles in advance the computation after the challenge, a short comparison of each coefficient. It ties the release of the shares of $`\mathbf{z}`$ to the label for a pass. Triptych opens $`\mathbf{w}_1`$ and hashes in the clear. The garbled tail, by contrast, does not reveal the end of the hash.
