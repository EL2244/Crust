# The dealt wrap: Gyre's public test with a dealer

In the variant of Gyre on this page, the nonces are prepared by one offline dealer that holds no key. The signers' part of the work becomes linear, and, like Gyre's, the proof does not program the standard's hash. The construction draws on [the reduction of Gyre](gyre-reduction.md) and is a near relative of [sealed attempts](../test-hidden/sealed-attempts.md).

[Gyre](gyre.md) outputs one standard ML-DSA signature, which the unmodified FIPS 204 verifier accepts, and its rejection test is run in public. Most of its cost comes from two tasks that the signers carry out in secret, namely drawing a wide nonce $`\mathbf{y}`$ and rounding its commitment $`\mathbf{w}`$ to its high bits $`\mathbf{w}_1`$.

The dealt wrap moves both tasks to a dealer, whom the signers trust with the nonces. The dealer computes with values in the clear and has no key, and no message ever reaches it. Before signing starts, it sends a seed to each signer, over a private channel that names both ends, and publishes a *store*, which holds the encrypted values and public corrections that the signers use in each attempt. A named set of $`T`$ signers then does only linear work, and this work is secure when $`T - 1`$ of them, the coordinator and the store are corrupt.

The trade-off is trust. From one signature the dealer can learn the key, so it has to be trusted to the same degree as a dealer that holds the key.

## Gyre's public test

The word *attempt* means one nonce used with one challenge. The signer hashes $`\mathbf{w}_1`$ together with the message into a challenge $`c`$, then forms the response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$. The attempt survives only when three tests pass: $`\mathbf{z}`$ is short, the *low part* is short, and there are few hints. By the low part we mean the low bits of $`\mathbf{w} - c\mathbf{s}_2`$. Failure is the usual outcome.

In Gyre the tests run publicly on two values in which the secrets are hidden:

- the [wrapped response](wrapped-response.md) $`\psi`$, obtained by adding a short mask $`\mathbf{m}`$ to the response and taking the sum modulo ML-DSA's modulus $`q`$ with a factor 8, so that the value wraps around and is uniform;
- a second value $`\psi'`$, made the same way from the low part: 16 times the low bits, with a short mask $`\mathbf{m}'`$ and secret digits $`\mathbf{u}`$ in $`[0, 16)`$ added.

A test passes only if every coefficient lies in a *window*, a range over which the true value passes for any short mask that was added. After a pass, and not before, the mask is released for the coordinator to subtract. The digits are there so that $`\psi`$ and $`\psi'`$ cannot be compared. Taken as a pair, the two values would locate where $`\psi`$ wrapped, and that leaks information about the response.

A dealer that forms $`\mathbf{w}`$ in the clear frees the response from both $`q`$ and the factor 8. The response is instead taken modulo a new prime $`M`$ slightly below $`2^{20}`$, which leaves room for the mask:

```math
\psi = \xi + c\mathbf{s}_1 \bmod M .
```

In this equation $`\xi`$ is uniform modulo $`M`$ and represents the nonce and the mask in one. The response equals $`\psi`$ minus the released mask $`\mathbf{m}`$. Every coefficient of $`\psi`$ is 20 bits wide.

## The stored value

Gyre opens both $`\psi`$ and $`\psi'`$. The dealt wrap never opens $`\psi'`$. If $`\psi`$ did not wrap, the verification identity writes $`\psi'`$ in terms of public values and one vector that is purely a function of the masks:

```math
\psi' = 16(\mathbf{A}\psi - c\mathbf{t} + \text{constants}) + \mathbf{V}, \qquad \mathbf{V} = 16(\mathbf{m}' - \mathbf{A}\mathbf{m}) + \mathbf{u} \pmod q .
```

The vector $`\mathbf{V}`$ is the *stored value*. It involves neither the key nor the message, which is why the dealer computes it in advance. This leaves the signers holding shares of $`\xi`$ and of the key $`\mathbf{s}_1`$ but none of $`\mathbf{w}`$ or $`\mathbf{s}_2`$.

The stored value can safely be public. Inside it, $`\mathbf{m}' - \mathbf{A}\mathbf{m}`$ is an MLWE sample, padded by the digits. If the sample is replaced by a uniform vector, $`\mathbf{V}`$ becomes uniform. The digits keep $`\mathbf{w}_1`$ uniform given $`\mathbf{V}`$, and $`\psi`$ is the uniform $`\xi`$ shifted. Hence $`\mathbf{w}_1`$, $`\psi`$ and $`\mathbf{V}`$ may be shown in every attempt, so long as the true $`\psi'`$ is never opened with them. If $`\psi`$ did wrap, the formula and the true $`\psi'`$ differ by a vector from which the position of the wrap can be read.

### Signing

Each secret is obtained by adding one public correction, held in the store, to a sum of values expanded from the seeds. The nonce $`\xi`$ is defined to be that sum and needs no correction. Also in the store are $`\mathbf{w}_1`$ and the 19 most significant bits of $`\mathbf{V}`$, encrypted under a key $`k_w`$ that the parties hold in shares. The dealer expands the mask $`\mathbf{m}`$ from a release key $`\kappa`$, so knowledge of $`\kappa`$ means knowledge of the mask. An attempt has the following steps.

1. **High bits.** The request from the coordinator specifies the message, the attempt, and a digest of $`k_w`$ and the ciphertexts. Each party that approves the message checks that the number of the attempt lies above its mark for this set, stores the number as the new mark on persistent storage in the same act, keeps the rest of its record in memory only, and only then sends its share of $`k_w`$. Each then tests the key, the ciphertext of the high bits and the digest of the other ciphertext that it is shown against the digest in the request, once per attempt, decrypts $`\mathbf{w}_1`$ and computes $`c`$.
2. **Response.** The parties send their shares of $`\psi`$ modulo $`M`$, each under the $`c`$, set and attempt number of its own record, since two answers for one nonce under two challenges give the key. Using the formula above, the coordinator computes the low part from $`\psi`$ and $`\mathbf{V}`$ and runs the tests. After a failed test it moves on to the next attempt. The values opened so far reveal nothing, as shown below.
3. **Mask release.** Each party is shown $`\mathbf{V}`$, which it checks against the digest, along with a vector $`\psi^\ast`$ that the coordinator claims to be $`\psi`$. The party refuses $`\psi^\ast`$ unless each coefficient is an integer in $`[0, M)`$, and checks both windows and the hint count for itself, under the $`c`$ and $`\mathbf{w}_1`$ of its own record.

After a pass, each party sends a *release share*, which is its share of $`\kappa + \langle\Delta, \psi - \psi^\ast\rangle`$. In this expression, $`\Delta`$ is a MAC key that the dealer shares out, so no signer knows it. A correct claim makes the second term zero, and the release shares then sum to $`\kappa`$. From $`\kappa`$ the coordinator expands $`\mathbf{m}`$, subtracts it, computes the hint and outputs the signature only if the stock verifier accepts it. A false claim leaves a uniform sum that reveals nothing, as happens with [the verdict sum](../test-hidden/sealed-scalar.md#sealing-an-attempt). Two other terms in the release share play the same role for the rest of the attempt. They are zero only if the digest is the dealer's and all parties received the same request.

## Loading the key

The release share involves $`\psi = \xi + c\mathbf{s}_1`$, for which the parties must hold shares of $`\Delta`$ times $`\mathbf{s}_1`$, a MAC tag on the key. A dealer who does not know the key has no way to deal that tag. A second problem concerns the modulus: the parties begin with plain Shamir shares of $`\mathbf{s}_1`$ modulo $`q`$, but step 2 operates modulo $`M`$. Both problems are fixed by one step that each signing set runs once. This step, *loading* the key, outputs the *loaded key*: shares of $`\mathbf{s}_1`$ modulo $`M`$ together with their tag.

The dealer distributes a uniform mask $`\mathbf{r}`$, tagged and secret-shared under both moduli. Next the parties open $`\mathbf{D} = \mathbf{s}_1 + 4 + \mathbf{r}`$ modulo $`q`$, and each of them holds on to this *masked key*.

The coefficients of $`\mathbf{s}_1 + 4`$ are all 8 or less, so any sum that wraps comes out smaller than 8. If all coefficients of $`\mathbf{D}`$ are 8 or more, no sum wrapped; if even one is smaller, the parties drop the signing set. A party takes the vector that it is shown only if each coefficient is an integer in $`[8, q)`$. Absent a wrap, $`\mathbf{s}_1 = \mathbf{D} - 4 - \mathbf{r}`$ is an equation over the integers and so also one modulo $`M`$, and the parties compute shares and a tag of the key from those of the mask.

A cheating party could shift $`\mathbf{D}`$ and in this way get hold of the masks of failed attempts. To block this, the parties test that the loaded key is short and agrees with the public key $`\mathbf{t}`$. For this they use the polynomial with roots $`-4, \dots, 4`$: it has degree 9 and vanishes precisely on short coefficients. At an input equal to a public value minus a coefficient of the mask, its value is linear in the powers of that coefficient, and the parties can evaluate it on shares if the dealer deals those powers in addition to the mask. The parties run it on the loaded key and on two rows of $`\mathbf{t} - \mathbf{A}\mathbf{s}_1`$, and a party signs in a set only after this test has passed. Each party stores the masked key before it sends its share of the test, and accepts the opened result only if it fits a digest that came from the dealer with its seed. The proportion of matrices for which some second short key fits two rows of $`\mathbf{t}`$ is [under 2<sup>−3000</sup>](../../proofs/dealt-wrap.md#5-theorem-and-proof).

## Security

The argument tracks Gyre's reduction. The test lets through only responses that a standard signer would output under all masks: accepted attempts correspond to standard signatures with masks that [fit](gyre-reduction.md#simulating-an-accepted-attempt-from-a-signature). In the reduction, an attempt triggers at most one query to the signing oracle.

The other messages can all be simulated. Rejected attempts are one MLWE sample away from uniform. The same holds for an attempt in which the opened high bits did not come from the dealer, or in which the request is not the same for all honest parties. Thanks to the digest carried in the request, the simulator spots such an attempt before anything is opened. Any message not yet covered is uniform. The simulator programs three streams and one digest of $`G`$, a second hash that the protocol introduces for its own use.

A message is treated as signed once all honest parties of a set have approved it and carried out step 1 of an attempt on it. Under this definition, for an arbitrary function $`H`$, the following terms bound the probability of a forgery:<sup>[proof](../../proofs/dealt-wrap.md#5-theorem-and-proof), [Lean](../../lean/DealtWrap/Protocol/Main.lean "DealtWrap.Protocol.Main.unforgeable") for one key, ideal seeds and whole responses</sup>

- a forgery against the standard signer, one term per attempt for the MLWE problem of ML-DSA-65, and the statistical terms from Gyre;
- the PRG, the probability of a second short key, and $`2^{-206}`$ times the number of queries to $`G`$.

In sum, the assumptions are the lattice problems underlying ML-DSA-65, one rung beyond the standards in the ranking of assumptions used across the note. The proof programs $`G`$ but not the standard's hash $`H`$. As with Gyre, it additionally takes as given a [regular matrix](gyre-reduction.md#acceptance-probability-and-oracle-calls) and unforgeability of the standard signer when $`\mathbf{t}`$ is public. The masks and the margin come straight from Gyre.

## Reducing traffic

Every attempt opens its response in full, even though most attempts fail. The coordinator may ask for the top bits of $`\psi`$ first, because the parts of a value that reveals nothing reveal nothing themselves; this lets attempts that fail on $`\psi`$ be discarded early. Most attempts, though, fail on the low part, which the formula produces only from a complete $`\psi`$. The two variants below catch these failures sooner. They must not be used together in one set. The name of a set fixes one form for all its attempts, and a party of the basic form sends no bit of the low part, because an attempt that reveals both $`\mathbf{V}`$ and bits of $`\psi'`$ shows where $`\psi`$ wrapped.

**Early opening of the low part.** In addition, the dealer shares $`\mathbf{w}`$ and loading produces shares of $`\mathbf{s}_2`$, which lets the top bits of $`\psi'`$ be opened immediately. Each party sends the top bits of its share of $`\psi'`$. Since a sum of $`T`$ truncated shares has an error of roughly $`\sqrt{T/12}`$ units of the last bit, the coordinator asks for more bits, in stages, only where the sum falls close to the edge of the window. This forces $`\mathbf{V}`$ to be withheld, because $`\psi'`$ together with $`\mathbf{V}`$ reveals where $`\psi`$ wrapped. The release shares here open $`\mathbf{V}`$ after each party has checked the window on the true $`\psi`$, and the mask follows one round later, once each party has checked $`\mathbf{V}`$ against its digest and run the whole test. The mask is expanded from two keys, the one that opens $`\mathbf{V}`$ and the one sent in the last round, so that a false digest leaves it shut.<sup>[proof](../../proofs/dealt-wrap.md#6-the-low-part-first), [Lean](../../lean/DealtWrap/LowFirst/Main.lean) for one key, ideal seeds and whole shares</sup>

**A filter.** Because the dealer sees every coefficient in the clear, it knows the few that lie [near the edge](../test-hidden/sealed-attempts.md#coefficients-that-can-fail-a-test) of a window, where the test can fail. Under sealed attempts, the dealer puts such coefficients in secret slots with tables that evaluate the test, and each table entry is a key that releases the response. The dealt wrap does the same, except that the public test keeps control of the release and the tables merely tell the coordinator whether to ask for $`\psi`$.

Hence an entry can be a single value modulo 397 that equals zero when the test passes. A false claim yields a uniform answer, while a false zero merely wastes one opening. The filter needs two short rounds and does away with every opening of $`\psi`$ but one. This variant also gives $`\xi`$ a public correction. Gyre's public test stays in place behind the filter; because this variant tests in secret first, however, the map groups it with sealed attempts.

The filter is cheapest when the dealer holds the key. A dealer that lacks the key must additionally deal each slot a secret unit vector selecting that slot's coefficient. The filter also caps the lifetime of a key. If the coefficients near an edge outnumber the slots, the dealer samples again, and the bound picks up a factor that grows with the number of attempts. Consequently the dealer must count the attempts it deals across all sets of a key, in a count that never rolls back, and stop at a cap.<sup>[proof](../../proofs/dealt-wrap.md#7-a-filter-in-front)</sup>

## Limits

**Trust in the dealer.** Since the dealer knows every nonce and the key's mask, it can recover $`\mathbf{s}_1`$ from a single signature, from a single opened response with its challenge (passed or not), or from the masked key $`\mathbf{D}`$. All $`T`$ seeds of a set together give the key too. A dealer that holds no key is easier to operate, but it must be trusted no less. By way of comparison, an online server that holds the key and counts approvals needs only an authenticated approval from a signer. The main designs trust outside parties less. The helpers in [helped Gyre](gyre-helped.md) hold no key, and among 25 helpers set for eight corrupt, recovering it requires nine of them together with one signature. In [Frazil for outside signers](../test-hidden/outside-tables.md), whose proof programs $`H`$, any $`h + 1`$ of its $`M`$ helpers, where $`h \lt M/2`$, hold the key between them: two of three; of 25, nine at $`h = 8`$ and 13 at $`h = 12`$.

**Comparison with sealed attempts.** The dealt wrap's closest relatives are the variants of [sealed attempts](../test-hidden/sealed-attempts.md), and next to them it offers a small store combined with a proof that does not program $`H`$. Sealed attempts place the same trust in the dealer. [The single-scalar variant](../test-hidden/sealed-scalar.md), which runs Moulin's scalar test, beats the filter on bytes, rounds, store size and assumptions, yet its proof programs $`H`$. Because [the hint-gate variant](../test-hidden/sealed-gate.md) bounds the hint count before $`\mathbf{z}`$ is opened, it also leaves $`H`$ unprogrammed, and it relies on nothing beyond the standards. The dealt wrap, compared with the gate, has a smaller store but needs an assumption one rung further from the standards. The exception is the filter with a dealer that holds no key, which stores more than the gate on two digits (counts for [the wrap](../../code/calc/variants/dealt_wrap_costs.py) and [the gate](../../code/calc/variants/sealed_gate_costs.py)).

**Non-rollback state and one-time messages.** Every rule below blocks an attack.

- A party's records of used attempts never roll back, because one attempt under two challenges exposes the key.
- A release share goes out only once. Two release shares for one attempt reveal the MAC key $`\Delta`$ along one direction, which opens rejected attempts.
- The masked key never rolls back: a party that loses it and is shown another loads a false key. A party stores one masked key for a set, and the set ends if it is lost.
- Seeds come from the true dealer and from no other source; a seed from a false dealer takes a party's share of the key.
- The filter's second round gets a single answer, since repeated answers reveal the key itself.
- The dealer's records of dealt attempts never roll back, as two filter entries for one attempt reveal a polynomial of the key.
- A set lists $`T`$ distinct members of the group, which the dealer and each party check. From a dealer that holds the key, a set of cheaters alone would get the key.
- A party takes the name of a set only once in its life, since a name that starts again answers one nonce twice.
- A restart ends each open attempt, since a record that comes back opens the mask of a failing attempt.

[The duties](../../proofs/dealt-wrap.md#8-duties-and-what-breaks-without-them) list the rest.

**One store per signing set.** Every additional set requires a separate store and a separate loading, as with [sealed attempts](../test-hidden/sealed-attempts.md#limits). Any single party can halt a set without being identified.

**Idealized signer.** The proof ends in an idealized signer, [as Gyre's does](gyre-reduction.md#from-the-game-to-fips-204), and signatures can be distinguished from those of a single signer. Its scope is limited to classical queries to $`G`$, static corruption and externally generated keys.

## Related constructions

The stored value extends to committees. Two variants are sketched. In one, the value is opened before the message, and each attempt gains a second MLWE term. In the other, helpers without the key could open it in place of handing over the low part, so that a signer in helped Gyre would send less. [The stored value on helpers](stored-value.md) develops both.

[A dealt band](dealt-band.md) takes wide masks and drops the MLWE term. [The wrap on dealt MAC keys](../test-hidden/moulin-steps.md#step-1-wrapped-response-with-dealt-mac-keys), one step on the way to unaided Gyre, runs on dealt material too, and opens both $`\psi`$ and $`\psi'`$.

## Credits

This page inherits the credits of [the wrapped response](wrapped-response.md#related-work-and-signers-based-on-the-circuit) and of [sealed attempts](../test-hidden/sealed-attempts.md#related-work). The same identity that underlies the stored value makes the low part public once a signature passes ([Azouaoui et al., 2022](https://eprint.iacr.org/2022/1406), section 3.2). A server that prepares material and afterwards goes offline is [Beaver's commodity server](../../references.md#commodity-based).

**Loading.** A value is given a MAC by opening it under an authenticated mask, as [SPDZ](../../references.md#spdz) does in its input step, where one party knows the value. [Damgård and Thorbek, 2008](../../references.md#dt08) (section 3.2) move a bounded value to another field through one opening under a mask held in both fields, using a wide integer mask. Because our mask is uniform, the set is discarded if a wrap is possible. [daBits and edaBits](../../references.md#edabits) share masks in two rings, and [Damgård et al., 2026](../../references.md#dkop26) report changing moduli with few openings.

**Testing the loaded key.** Dealt powers of a mask are the tuples that [Reisert et al., 2024](https://eprint.iacr.org/2024/1435) (section 2) trace to Dahl. The key is tested under a secret multiple of a [vanishing polynomial](../test-hidden/moulin-steps.md#variants) on shared powers, in the manner of [Freedman et al. and Chen et al.](../../references.md#vanishing-psi).

**Release and staged opening.** [Garillot et al., 2021](../../references.md#gkmn21) release a mask under the MAC of a claimed value, with a technique they attribute to [Ganesh et al., 2018](https://eprint.iacr.org/2018/043). [Brassard, Devroye and Gravel](../../references.md#bdg16) open the top bits first and further bits only while a test is undecided, and [Nunatak's unsent bits](nunatak-unsent-bits.md) do the same.

**Dealt material for the test in published designs.** Several threshold ML-DSA designs prepare the rejection test ahead of time. The authors of [Beskar](../../references.md#beskar) report a masked table of bits for each checked coefficient, indexed modulo 397, and these tables gate the release. In [TALUS](../../references.md#talus) an enclave forms the nonce in the clear, rounds it and filters it in advance, as our dealer does. The enclave, however, stays online and caps the key (sections 6 and 8.3). [SUCRE](../../references.md#sucre) runs one device's test in the clear under a shuffle. [Trilithium](../../references.md#trilithium), for two signers and a provider, and [SHIELD](../../references.md#shield), with five servers on ML-DSA-65, both work from dealt randomness and run the test in secret.
