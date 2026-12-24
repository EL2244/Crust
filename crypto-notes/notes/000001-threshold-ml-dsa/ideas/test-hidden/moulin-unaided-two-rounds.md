# Unaided Moulin in two rounds

The sketch below shows how to sign in two rounds after the message when all signers but one may be corrupt and no helpers are present. It starts from [unaided Moulin](moulin-unaided.md) and [Moulin in two rounds](moulin-two-rounds.md).

## Setting

Moulin evaluates ML-DSA's rejection test on one number, the test value $`v`$, and its two-round forms run this test inside a garbled circuit. The preprocessing prepares the values of each attempt in advance and leaves them secret-shared among the signers. After the challenge $`c`$ is known, $`v`$ is a linear combination of those values with public weights given by $`c`$.

Each party that builds the circuit's tables is a *garbler* $`g`$. It holds a secret key $`\Delta_g`$, drawn afresh for each batch, and a mask $`K_g`$, drawn afresh for each attempt, and $`v`$ enters the circuit as the *label* $`K_g + \Delta_gv`$. Two labels under one mask differ by a known multiple of $`\Delta_g`$ and give that key away.

Unaided Moulin uses four rounds for each attempt and seven for a signature. [Moulin in two rounds](moulin-two-rounds.md), which assumes an honest majority, makes two improvements. It sends $`v`$ with the garblers' labels, which it forms after the challenge by multiplying shares. It also chains the attempts of a list, so that several attempts share one exchange.

When just one signer is honest, no multiplication is possible after the challenge. Every signer must garble, because any of them may be the honest one. That forces the products to exist before the challenge, as shares of each key $`\Delta_g`$ times each prepared value. Each such sharing is a *tag*. The same linear combination, taken over the tags, gives the label of $`v`$ after $`K_g`$ is added. Made one at a time, the tags would call for a product in each attempt for every combination of value, garbler and coordinate of that garbler's key. We avoid this by multiplying each key once per batch of attempts and getting all its tags from that one product.

## Tags from one product per key

The signers hold a joint ring-LWE secret $`\mathsf{ts}`$. In each attempt they publish a ciphertext $`\mathsf{b} = \mathsf{a}\cdot\mathsf{ts} + \mathsf{f}`$ modulo $`\mathsf{Q}`$ (a modulus for these ciphertexts), in which $`\mathsf{f}`$ consists of the attempt's prepared values, scaled up, plus small noise. Once per batch the signers also get additive shares of $`\Delta_g\cdot\mathsf{ts}`$, through a step shaped like [the preprocessing's own key step](preprocessing-engine.md#shares-and-products-from-ring-lwe). Then

```math
\Delta_g\mathsf{b} - \mathsf{a}\cdot(\Delta_g\mathsf{ts}) = \Delta_g\mathsf{f}
```

is a sum of local terms: the garbler, knowing $`\Delta_g`$, computes the first term, and each signer multiplies its share of $`\Delta_g\cdot\mathsf{ts}`$ by the public $`\mathsf{a}`$.

Any public linear form on ciphertexts preserves this, including the one that weights the values by $`c`$. In particular, the label of $`v`$ is a sum of local terms, which the coordinator adds up and rounds to remove the small noise. The expensive product comes once per batch instead of once per value. The technique is the homomorphic secret sharing of [Boyle, Kohl and Scholl, 2019](https://eprint.iacr.org/2019/129), in which two parties do the rounding themselves. Section 7.4 of [Boyle et al., 2019](https://eprint.iacr.org/2019/448) applies it to a MAC key.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-unaided-two-tags-dark.svg">
  <img src="../../figures/moulin-unaided-two-tags.svg" width="640" alt="Once per batch the signers get shares of a garbler's key times a joint secret. Each attempt publishes a ciphertext of its values. After the challenge each signer forms a local term, and the rounded sum is the label.">
</picture>

**Figure 1.** How a label is computed. Signer $`j`$ holds $`\mathsf{x}_j`$, its share of $`\Delta_g\cdot\mathsf{ts}`$. Applied to the $`\mathsf{a}`$ and $`\mathsf{b}`$ parts of the ciphertexts, the public form gives $`(\mathsf{A}, \mathsf{B})`$. Each signer forms its term from $`\mathsf{A}`$ and its share. The garbler contributes $`\Delta_g\mathsf{B}`$ and adds $`K_g`$ to it.

Many coordinates of a key can also share one ring product. A key $`\Delta_g`$ is a vector of small coordinates. At 17 signers the values take up only every sixteenth coefficient of a ring element. When 16 coordinates of the key form a polynomial of degree 15, a product with that polynomial spreads each value over its position and the 15 empty positions after it, one coordinate to a position, and so one product suffices for all 16.

## Consistency checks

Every party but one may lie about its ciphertexts, keys and products, and the closing check of the preprocessing grows to account for this. It already tests three lists of values for shortness, and this design adds nine more.

The main new lists tie each ciphertext to the record that the preprocessing keeps of the same values. The preprocessing shares those values as $`\hat V`$ modulo its prime $`P`$; the ciphertext carries them as $`\mathsf{f}`$ modulo $`\mathsf{Q}`$. The two records agree when $`\mathsf{f}/\mathsf{Q}`$ is close to $`\hat V/P`$ modulo 1, and this holds if and only if the difference $`P\mathsf{f} - \mathsf{Q}\hat V`$ is short modulo $`P\mathsf{Q}`$.

Gaussian rounding makes this check tight. Thanks to that, the modulus $`M`$ in which $`v`$ and its labels are computed stays small.

Two other lists protect the garblers' keys. One tests that the empty positions hold noise alone, since a value placed there mixes coordinates of an honest key in a label. The other tests that the values weighted by $`c`$ lie on the grid of multiples of $`\mathsf{Q}/M`$, since a value between two grid points makes a label show a fraction of each coordinate. Without either test the cheaters learn $`\Delta_g`$ and then the signing key. For the same reason each party expands the public ring elements and looks up the parameters itself: if the coordinator could set to zero the element under which $`\Delta_g`$ is encrypted, the ciphertext would show that key. Two more lists test that each garbler's key is short and has whole coordinates, since a long or fractional key of a cheater reads an honest share of $`\mathsf{ts}`$ and with it the prepared values.

### Secrecy of the garbling keys

A garbler computes its share of the key product modulo a prime and must make sure that this result did not wrap. Testing the range of the product directly would be a predicate on $`\Delta_g`$ that the corrupt parties choose, and they could restart batches until some unlikely outcome passes. [The bound of unaided Moulin](moulin-unaided.md#the-bound) allows $`2^{64}`$ runs, and at that cap they could learn 64 bits of $`\Delta_g`$.

The garbler avoids this by adding fresh noise before the test, drawn once, with a failure ending the batch, so that the outcome depends on $`\Delta_g`$ only through a linear map of it under a Gaussian mask. A masked linear map of the key like this is released at two other steps of the protocol, and each release costs the key some entropy. A larger prime for the key's coordinates makes up the loss.

### Chained attempts

In the circuit, the accept bit comes from comparing the top digits of $`v`$ with a threshold that the circuit hides. The comparison works through those digits in levels, lowest first. Each level feeds a masked carry bit into the next, and the final level outputs one seed if the attempt passes and a second one, the *reject seed*, if it is rejected.

Each signer encrypts its share of the response $`\mathbf{z}`$ under its own seed of the pass. Attempts come in lists. A reject seed attests that its attempt failed. Each message is encrypted under its sender's reject seeds from all earlier attempts in the list. With this layout the coordinator opens the messages in order and stops at the first pass. Messages later than that pass are never opened, and their attempts are the only ones that may be used again, under a fresh coin. A party frees those attempts when it is shown its own seed of the pass, and in that same step it forgets the list, since freeing them twice would put two challenges on one nonce. The passing attempt is spent, as are all earlier ones. The chaining of attempts is adopted from Moulin in two rounds, together with its *late shift* (a shift that is not fixed until $`\mathbf{w}`$ has been opened). This design alters two things. The coin is now a hash of committed seeds, and $`\mathbf{w}`$ is opened in advance without any commitment or MAC. A party that chooses its part after seeing the others' parts gains nothing, as the shift has not yet been fixed at that point.

## Chaining in other designs

[Graupel in two rounds](graupel-lock.md) can use the same chain. In Graupel an encrypted seed takes the place of Moulin's preprocessing, and Graupel's tables already emit different seeds for a pass and a rejection. With chaining, those tables take two rounds per request, compared with two per attempt in the unchained form. Graupel's dealer, its long-term MAC keys and its open bound on noise are not removed, and in the chained form its tables must be produced before the request.

A chain brings Rime and Nilas nothing: neither has evidence that a rejection actually occurred. A corrupt signer in Rime can always claim a local rejection, and Nilas has no rejection at all. In a setting with only one corrupt party, [Ogive's two pairs that each hold a piece of the nonce](ogive.md#two-pairs) rule out such a claim, which makes Rime's tests chainable.

## Limits

The design introduces a new secret. Unaided Moulin covers a rejected response with a mask that is derived from MACs and vanishes on an actual pass, and this mask adds no assumption. Here the rejected responses are protected by each garbler's key $`\Delta_g`$, a key of about 200 bits, and an attacker who learns one of these keys can compute the signing key. Generic quantum search locates such a key with about $`2^{100}`$ queries, while ML-DSA-65 is rated at 165 bits of quantum core-SVP. A bound against quantum queries is an open problem.

The assumptions are those of unaided Moulin, together with one more ring-LWE instance and SHA-3 modelled as a random oracle. The model is one of static corruption and classical adversaries, with an untrusted coordinator, no helpers, up to 128 signers and a key that signs only in this form. Adaptive corruption and weak random sources at honest signers are not treated. The target of $`2^{60}`$ attempts is counted in prepared attempts. This design inherits the single-use rules of unaided Moulin and those of [Moulin in two rounds](moulin-two-rounds.md#limits): a list names unspent attempts of its batch, each of them once, a coin serves one list, and a party answers a list once, after it has tested every opened seed against its commitment. If the one honest signer breaks these rules, or if its process is copied after a batch, the signing key is disclosed. A lying party forces the signers to abort, and the abort does not tell them who cheated. A batch adds two rounds, and keys, products and rows become larger as the number of signers $`T`$ rises.

The design is a sketch, and it has no worked security argument. Two steps are open: a layout of the values in the preprocessing's ciphertexts, and the preprocessing's constants for a closing check on twelve lists. Where seven rounds are acceptable, unaided Moulin dispenses with this kind of key.

## Related approaches

Local tests offer a second way to reach about two rounds without a chain, by [sending answers together with the accept bits](../test-split/corner-rounds.md#local-tests-with-eager-responses). This route achieves a weaker goal. The form is short-lived and sized for $`2^{44}`$ attempts by each party. Its core sits on rung 3 of [the scale of assumptions](../ground/assumptions.md), and verification uses ML-DSA-87's verifier on a narrower key.

THED ([Park, Passelègue and Stehlé, 2026](https://eprint.iacr.org/2026/638)) is the source of the encrypted nonce on which Graupel builds. It is another scheme that opens only the first passing attempt of a list in two rounds. Its selection is made under encryption, and the other attempts are thrown away. Triptych ([Li et al., 2026](https://eprint.iacr.org/2026/3084)) garbles its tests in advance. In its model all parties sign, with all but one corrupt, and each attempt goes through four online rounds. A garbling backend of this kind is implemented in a [public repository](../../references.md#slot-garbling-code). The repository describes two messages per attempt and uses a dealer in its demonstration. Arithmetic garbling under a key of each party, with all but one corrupt, is studied in [Makri and Wood, 2021](https://eprint.iacr.org/2019/1098).
