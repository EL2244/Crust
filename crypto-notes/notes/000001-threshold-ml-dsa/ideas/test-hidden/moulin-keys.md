# Key generation and resharing for Moulin

How Moulin's MPC generates a key without a dealer, holds it modulo two primes, and passes it on to a new committee is the topic of this page, which continues from [unaided Moulin](moulin-unaided.md).

The [preprocessing MPC](preprocessing-engine.md) prepares attempts. An attempt is one nonce used with one challenge. The MPC works modulo Moulin's 44-bit prime $`P`$, and that is where the rejection test runs. The response the verifier checks, on the other hand, is computed modulo ML-DSA's $`q`$, so the key must be held modulo both primes.

Shamir shares of an ML-DSA key are uniform modulo $`q`$. That is a problem for any design that needs each party's partial response to be short. Moulin never tests a share, since rejection is applied to the shared sum inside the MPC. For any $`T`$ of $`N`$, then, plain Shamir sharing works. Care is needed in three other steps:

- producing a short key with the distribution the standard specifies;
- opening the public $`\mathbf{t}`$ and little else about the key;
- converting shares modulo $`P`$ into shares modulo $`q`$.

Most of the work falls to one technique, used three times below: the parties open the secret minus a mask whose shares the receivers already hold.

## Key generation

Until its final check has passed, the MPC guarantees nothing, which rules out dealing any share of the key before that check. Moulin's key generation has the MPC sample the key as an additively shared value while each party deals Shamir shares of fresh random masks. The MPC opens the key minus the sum of the masks, and the final check then shows the opened value to be true. Only after that does a receiver add the opened difference to its shares of the masks, and the result is a Shamir share of the key. The step is an instance of [opening a secret minus a mask that the receivers share](../across/keys.md).

A cheater might deal inconsistent shares of its mask. To catch this, a coin toss after the dealing fixes six random linear combinations, which check that the dealt shares lie on polynomials of degree less than $`T`$. If the victims were chosen before the coin toss, three combinations would suffice. An attacker that chooses its victims after the toss, however, can pick among the $`\binom{N}{T}`$ sets of surviving honest parties. Six combinations keep its success probability below $`2^{-139}`$.<sup>[computed](../../code/calc/moulin/proof_bounds.py)</sup>

As FIPS 204 specifies, each coefficient of $`\mathbf{s}`$ is uniform on $`[-4, 4]`$. The MPC forms each coefficient from two secret trits, the first plus three times the second. Moulin gets a secret sign for the nonce by opening a square, and it gets a secret trit in the analogous way from an [opened cube](nonce-from-signs.md#key-generation-from-opened-cubes).<sup>[Lean](../../lean/Moulin/Gadgets/Main.lean#L8 "Moulin.gadgets")</sup> The seed $`\rho`$ of $`\mathbf{A}`$ stays unopened until $`\mathbf{s}`$ is fixed.

The MPC also computes $`\Gamma`$, the autocorrelation of $`\mathbf{s}`$, as an input to Moulin's [single-scalar rejection test](one-scalar-test.md). A key test checks in secret that $`\Gamma`$ meets a bound. About one key in a hundred fails it.<sup>[computed](../../code/calc/moulin/keys.py)</sup> The reduction loses nothing to the key test. The simulation aborts on a rejected key, and the last game removes that abort, a change that can only help the forger. As a result, keys in the last step of the proof have the standard's distribution.<sup>[proof](../../proofs/moulin-signing.md#4-the-key-and-the-conversions-games-1-and-2)</sup> The parties share a regular ML-DSA-65 key, one not derived from any seed.

Each party stores three things:

- a share of $`\mathbf{s}_1`$ modulo $`q`$;
- pairwise keys;
- a share modulo $`P`$ of one vector, made up of $`\mathbf{s}`$, $`\Gamma`$, a long-term MAC key and the MACs under that key.

Last comes the public key. For $`\mathbf{t}`$, the parties compute $`\mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ modulo $`P`$. Being far below $`P`$, the result equals the value over the integers. Opening it once without a mask would let the coordinator recover $`\mathbf{s}_1`$ [by least squares](../../code/calc/security/attacks-moulin-unaided-keys.py). To prevent this, the MPC masks it with a random multiple of $`q`$ whose quotients have 20 bits. The run starts over unless each coefficient lies in $`[0, 2^{20}q)`$. About three runs in a hundred restart, and ten do with the lopsided key described below.<sup>[computed](../../code/calc/moulin/keys.py)</sup> Every passing vector has probability no higher than it would have as $`\mathbf{t}`$ plus $`q`$ times a uniform 20-bit vector, so a simulator that knows only $`\mathbf{t}`$ can output a vector of that form. The bound is one-sided, and the side it gives is all that a forgery bound needs.<sup>[proof](../../proofs/moulin-signing.md#4-the-key-and-the-conversions-games-1-and-2)</sup>

## Share conversion from modulo $`P`$ to modulo $`q`$

The response $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ allows no error in $`\mathbf{s}_1`$ modulo $`q`$. A [local scaling with rounding](nonce-from-signs.md) converts the nonce from $`P`$ to $`q`$, and small errors remain. These errors are harmless in the nonce but not in the key. The key is converted in another way: it is opened under a mask, which this time is an integer mask.

A share conversion begins with each party sampling integer masks $`\mathbf{a}^{(i)}`$ of standard deviation about $`2^{36.9}`$. The masks enter the MPC modulo $`P`$ and are dealt modulo $`q`$. The sum of up to 128 of these masks, one from each party, stays below $`P/2`$, a bound near $`2^{43}`$. The exception occurs with probability below $`10^{-5}`$ and leads to a rerun.<sup>[computed](../../code/calc/moulin/params.py)</sup> Denote this sum of the masks by $`\mathbf{a}`$. The parties then open $`\mathbf{s}_1 - \mathbf{a}`$ as a vector of integers, and every receiver adds it modulo $`q`$ to its share of $`\mathbf{a}`$. [Damgård and Thorbek, 2008](https://eprint.iacr.org/2008/221) (section 3.2) is the source of opening under an integer mask.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-keys-dark.svg">
  <img src="../../figures/moulin-keys.svg" width="640" alt="Share conversion. Each party draws wide integer masks, uses them modulo P inside the MPC and deals them modulo q. The key less the sum of the masks opens as an integer vector. Adding it to the dealt shares gives shares of the key modulo q.">
</picture>

**Figure 1.** Share conversion: once opened, the integer vector $`\mathbf{s}_1 - \mathbf{a}`$ ties the sharing modulo $`q`$ to the sharing modulo $`P`$.

A cheater might put one mask into the MPC modulo $`P`$ and deal a different one modulo $`q`$. The protocol guards against this with 21 random linear combinations, whose weights are fixed after the opening and which check that the two sharings are consistent. If this test is left out, the stored key is wrong and [no attempt ends in a signature](../../code/calc/security/attacks-moulin-unaided-keys.py). The test by random linear combinations appears in [Rotaru et al., 2022](https://eprint.iacr.org/2019/1300) (Figure 8). The weights are eight bits wide, so each opened sum stays small in proportion to its mask. For the opening, the 21 sums are packed into elements of the MAC field, three to an element, for a total of seven elements.

Of the 256 values a weight can take, at most two let a wrong sharing pass one such test, because the sum modulo $`P`$ can either wrap or not. When the corrupt parties are fixed from the start and at least $`T`$ receivers are honest, the chance that a wrong sharing of any one share passes all 21 tests is at most $`128^{-21} = 2^{-147}`$.<sup>[proof](../../proofs/adaptive-moulin-unaided.md#7-key-files-are-whole)</sup>

An attacker that selects its victims later may, as in the dealing check of key generation, decide which parties survive. A finer count that allows for this choice arrives at $`2^{-80}`$ for each run at 67 of 100 and at $`2^{-43.8}`$ at 65 of 128. Errors in the shares modulo $`q`$ prevent valid signatures, but the key is not lost.<sup>[proof](../../proofs/adaptive-moulin-unaided.md#7-key-files-are-whole)</sup>

The conversion is not quite leak-free. A mask that is not allowed to wrap is not uniform modulo $`P`$, and an integer mask wide enough to hide the key statistically would be too wide for the 44-bit field of $`P`$. For a standard key, the Rényi divergence of each conversion stays under $`2^{-43.5}`$ times its order. A [Rényi argument](../ground/proof-recipe.md) takes in $`2^{22}`$ conversions of one standard key and loses 0.02 bit.<sup>[computed](../../code/calc/moulin/proof_bounds.py)</sup> For the [lopsided key](#lopsided-keys) of a later section, each conversion's divergence is less than $`2^{-39.9}`$ times its order. Graupel meets the same need through [local conversion](graupel-seed.md): under noise, each party converts a ciphertext into a share at any modulus.

The steps that move values from one modulus to another are the easiest places to break protocols like this, so the opening of $`\mathbf{s}_1 - \mathbf{a}`$ has only linear steps after it. One instance is [a resharing](../across/key-leaks.md) in which a receiver first strips its pads from a sum modulo $`P`$, next lifts the result to the centred range, and reduces it modulo $`q`$ only after that. A coordinator in league with one corrupt old party that dealt into the sum can deliver a sum near $`P/2`$ that still agrees modulo $`q`$. In that case the lift wraps exactly when an honest pad is small, so one bit of that pad can be read off from whether the check passes. When the check passes, the honest dealer publishes an offset, and that offset converts this bit into the parity of one key coefficient. Repeating this over the runs that a single approval of a resharing permits leaks bits of the key. In the share conversion described earlier, the integer that is opened is public and each step after it is linear.

## Lopsided keys

The verifier imposes [two noise budgets](../ground/mldsa.md), a wide one for $`\mathbf{z}`$ and a narrow one for the difference absorbed by the hints. A lopsided key moves variance onto the wide side. Its $`\mathbf{s}_1`$ ranges over $`[-15, 15]`$ and its $`\mathbf{s}_2`$ over $`[-3, 3]`$, and the MPC draws each as a sum of secret signs. Unequal widths are an idea of [Zhang et al., 2020](https://eprint.iacr.org/2019/510) (section 4.1), who make $`\mathbf{s}_1`$ narrower to reduce signature size. In unaided Moulin with 17 signers, the pass rate is 0.62 with a lopsided key and 0.57 without it, and a signature costs 3.1 MB rather than 3.4 MB.<sup>[computed](../../code/calc/moulin/costs.py)</sup>

The verifier needs no change to accept such a key, but FIPS 204 does not generate keys this way. The assumption behind its security is MLWE at the lopsided key's distribution. This is an instance of our choosing, one of the lattice problems at distributions or sizes other than ML-DSA's. No reduction from the ML-DSA instance to this one is known. Proofs that end in MLWE and SelfTargetMSIS adapt to it on paper, for [the signing layer](../../proofs/moulin-signing.md#7-remarks) and for [majority and helped Moulin](../../proofs/moulin-majority-lopsided.md). That is not so for the proof ending in key-only forgery, nor for the Lean proofs. The key Moulin uses is the standard one.

## Resharing

In a Moulin resharing, the old signers run the MPC, deal masks to the new committee at the new threshold identically to key generation, and pass the MPC's final check. Next they load the stored key under those same masks, as is done in a signing batch. The difference they open becomes the public correction for the new shares. A conversion of shares from $`P`$ to $`q`$ comes after that. The new parties have no share in the MPC, and their traffic is small. The public key does not change.

Because the key test on $`\Gamma`$ for the standard key does not vary with group size, the new committee can have any size up to 128. A lopsided key cannot leave [its parameter set](../../specs/moulin-signing.md#appendix-the-variant-with-a-lopsided-key) during its lifetime, and one of the two lopsided parameter sets caps the group at 32 signers.

In a resharing, the bound from the conversion check against victims chosen late holds only once the new parties' last echo in the [resharing protocol](../../specs/moulin-unaided.md#9-resharing) has passed. Until that echo, the coordinator can still choose which new parties store shares.

The table shows the data sent by one party. The figures for key generation count the reruns that follow a rejected key or a failed range check on $`\mathbf{t}`$.

| MB that one party sends | 3 of 5 | 17 of 25 | 67 of 100 | Rounds |
|-|-|-|-|-|
| key generation, reruns counted | 5.2 | 6.1 | 9.2 | 31 per run |
| resharing, old party | 4.4 | 5.2 | 8.1 | 20 |
| resharing, new party | 0.01 | 0.07 | 0.28 | 20 |

The table's figures are [computed](../../code/calc/moulin/costs.py) from the message formats. Moulin with [a lasting engine key](moulin-lasting.md) sends less during both key generation and resharing, but it adds a setup among all parties of each committee.

## Limits and attacks

### Forced restarts of key generation

After seeing the key, the coordinator or one party can abort and force key generation to run again. Each doubling of the run count fixes about one bit. Across 12 keys, fixing 1, 2 and 3 bits of the key needed 1.3, 3.6 and 8.6 runs on average.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-keys.py)</sup> The bound loses a factor equal to the number of runs started, because the reduction guesses which run is attacked. The bound for [Rime](../test-split/rime-keys.md) loses the same factor.

### Resharing and old shares

Resharing revokes nothing. Share conversion is part of each resharing and brings the small Rényi leakage described above. The key is still determined by any $`T`$ old shares. It is equally determined by a recording of one resharing combined with the decapsulation keys of its old signers and of as many new parties as the new threshold. If machines kept one such key across committees, the keys of $`T`$ machines would suffice after a resharing among the same machines. We ran both attacks on full-size parameters.<sup>[measured](../../code/calc/security/adaptive-moulin-unaided-reads.py)</sup> In response, each party draws fresh long-term keys for each committee, and old keys and shares must be erased.

Under an abstract erasure rule the key stays both secret and usable.<sup>[proof](../../proofs/adaptive-mobile.md)</sup> Its conditions are:

- true erasure;
- an outside channel for new keys and approvals;
- in each committee, at most $`T - 1`$ exposed parties and $`N - T`$ failed ones.

A party read by the attacker before the handover completes is considered failed. Usability depends too on each new party that has not failed holding a true share before the old shares are erased. This is proved for the standard key with no identifiable abort.

The specification as written has [a proof](../../proofs/moulin-unaided-erasure.md#2-the-theorem) of both properties, and of the erasure of old secrets, in four rounds and on machines that crash and fail to load. Nothing in the specification stops the coordinator from leaving a key that signs but cannot be reshared again. Three added rules for applications, one of which concerns clocks, let an honest coordinator reshare the key if fewer than half of the committee, and at most $`N - T`$ parties, are faulty and honest runs terminate.<sup>[proof](../../proofs/moulin-unaided-erasure.md#4-moving-the-key-again)</sup>

All new parties must participate. A [lower bound](../walls/handover.md) sets out what follows if old parties cannot wait for late ones.

### Binding of approvals

Imagine a variant of this design in which the approval for a resharing refers to a stored share only by its identifier. Cheaters sitting on a second committee with an honest party can then claim that identifier as their key, and the honest party reshares the first key to them. We ran this attack at 2 of 3 using the specification's building blocks and computed the MPC's part in the clear. The second dealer is the cheater from the first committee. In that run the third party, which also holds a share of the first key, approves too. Then 2 of 4 attempts by the target produce signatures under the first key that a stock verifier accepts.<sup>[measured](../../code/calc/security/attacks-moulin-unaided-keys.py)</sup> That is why an approval binds the public key and both committees.

### Agreement on derived values

If the old signers ran one implementation and new parties, equal in number to the new threshold, ran a second one that computed different weights for the 21 check combinations in the share conversion, each failed resharing would reveal up to 21 linear equations in $`\mathbf{s}_1`$ with no party cheating.<sup>[sketch](../../security/randomness-moulin-unaided-graupel.md#unaided-moulin)</sup> At 2 of 3, the key follows from 61 failed resharings. It makes no difference whether the weights are left unhashed or the hash takes in only the bytes of the streams that produce them. The runs that measure this do the MPC's computation in the clear.<sup>[measured](../../code/calc/security/randomness-moulin-unaided-builds.py)</sup> If the weights are hashed as used, the new parties notice the mismatch and abort at [check C4 in the share conversion](../../specs/moulin-unaided.md#63-share-conversion-and-the-public-key), before any long-term secret goes out. The protocol's answer is to include hashes of these weights as used, and of the vectors that test dealt shares, in the transcript [before a long-term secret is sent](../../specs/moulin-unaided.md#63-share-conversion-and-the-public-key), and to put a hash of the Lagrange coefficients in the pads of [key loading](../../specs/moulin-unaided.md#72-loading-the-key-and-fixing-mathbfw). In a second case, the hash of the vectors that test dealt shares is missing and one new party runs a different implementation. At 3 of 4 with two cheaters, each resharing then reveals six equations in the key, and 983 runs reveal it. As before, the MPC's computation is performed in the clear.<sup>[measured](../../code/calc/security/randomness-moulin-unaided-toss-vectors.py)</sup>

### Credit

[The proof on mobile corruption](../../proofs/adaptive-mobile.md#11-published-work) cites the published work that resharing builds on.

## References

The specification's [key generation](../../specs/moulin-unaided.md#6-key-generation) and [resharing](../../specs/moulin-unaided.md#9-resharing) sections, the [proof](../../proofs/moulin-unaided.md), [keys across designs](../across/keys.md) and the [code](../../code/moulin/unaided).
