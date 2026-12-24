# Majority Moulin in three rounds

An attempt (one nonce used with one challenge) runs over six online rounds in [Majority Moulin](moulin-majority.md). Signers with an honest majority can complete an attempt in three online rounds instead. This page explains how, and what is lost in the process. [Helped Moulin](moulin-helped.md) employs the same two techniques.

Just three values of an attempt have to be opened in sequence:

- the commitment $`\mathbf{w}`$, which determines the challenge $`c`$;
- the number $`v`$ examined by the rejection test, which decides, through the accept bit $`b`$, whether the attempt passes;
- the response $`\mathbf{z}`$, which must not be released unless $`b = 1`$.

The three other rounds are checks, and the construction attaches each check to the next of these openings. This is achieved with two techniques. The first is a set of pairwise masks that cancel only when all honest signers have seen the same messages, and it replaces one check. The second is a product of two shared values that $`T \ge 2f + 1`$ signers can form without an extra round. It hides $`\mathbf{z}`$ unless the attempt really passed. The remaining check, that of $`\mathbf{w}`$, becomes a private verdict to each signer.

The setting is unchanged from majority Moulin. Secrets are shared so that any $`f + 1`$ shares fix them, at most $`f = \lfloor (T-1)/2 \rfloor`$ parties are corrupt, the coordinator is untrusted, and signatures are checked by the FIPS 204 verifier without modification. Both the signature distribution and the mechanism that computes it depend on nothing beyond the standards. No three-round phase is defined for committees that change.

## The six-round protocol

With six rounds, a value is opened as a list of shares, all of which must lie on one polynomial of degree $`f`$. The $`f`$ corrupt parties hold $`f`$ shares between them, so one more honest share reveals the value. An opening consequently waits for a check:

- Round 1 is an echo. Each signer tags the hash of its transcript for every other signer, which keeps any share of $`\mathbf{w}`$ from being sent before all honest signers hold the same message.
- Round 3 is the second half of the opening of $`\mathbf{w}`$. With it, a signer can confirm that the $`\mathbf{w}`$ it reads is correct.
- Round 5 opens the accept bit $`b`$, and round 6 sends shares of $`\mathbf{z}`$ only if that bit is 1.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/moulin-majority-three-rounds-dark.svg">
  <img src="../../figures/moulin-majority-three-rounds.svg" width="640" alt="Six online rounds beside three. The echo becomes masks that cancel on one view, the check of the commitment becomes private verdicts, and the opening of the accept bit becomes a cover on the response.">
</picture>

**Figure 1.** Numbers mark the rounds. Each of the three checking rounds is replaced by a device sent with the following opening (dashed).

Figure 1's three replacements are each described below: transcript-keyed masks for the echo, private verdicts for the check of $`\mathbf{w}`$, and a cover for the opening of $`b`$.

## Masks keyed on the transcript

A signer sends its share times its Lagrange coefficient, with a mask added. For each pair of signers, the pairwise key is expanded into a stream that one of the two adds and the other subtracts. The masks thus sum to zero, and the messages sum to the value. Threshold Raccoon ([del Pino et al., 2024](https://eprint.iacr.org/2024/184)) works this way.

Streams here are further keyed on the hash of the transcript so far. This step is shared with the two-round scheme of [Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496) (§2.1) and the three-round scheme of [Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033) (§3.2). If two honest signers hold different messages or received different replies, the streams they expand differ, the masks fail to cancel and the sum is noise. Opening a sum therefore requires all honest signers to hold the same transcript, or view. Ensuring this was the echo's purpose, and the echo is left out.

The loss is redundancy: a sum offers no list of shares to check against a polynomial. A sum can be shifted, undetected, by the coordinator or by a corrupt signer. Primes mark the values as the coordinator reports them: $`\mathbf{w}'`$ and $`v'`$. A false $`\mathbf{w}'`$ steers the challenge, and a false $`v'`$ flips the accept bit. Either way, $`\mathbf{z}`$ must not be released. The cover takes care of a false $`v'`$, and the private verdicts take care of a false $`\mathbf{w}'`$.

## Conditional release by a local product

When $`T \ge 2f + 1`$, each signer can multiply its shares of two values of degree $`f`$. The product of the two values has degree $`2f`$, which is why the signers' products, each weighted by its Lagrange coefficient, add up to it. With $`T = 3`$ and $`f = 1`$, multiplying points on two lines gives points on a parabola, and three points pin a parabola down. The individual terms are masked. This opening is not checked, any more than the sums above were. Here the opening adds a cover to $`\mathbf{z}`$, a term that is zero if the attempt actually passed and uniform if it did not.

The cover is built from a shared value $`\delta`$ that is zero only if the attempt truly passes. Both $`v`$ and $`b`$ are shared modulo Moulin's 44-bit prime, $`P`$. The accept bit is a sum of prepared cell bits, and the reported $`v'`$ decides which cells count. With $`Z`$ a generator of an extension field of $`\mathbb{F}_P`$, the value is

```math
\delta = (v - v') + Z\,(b - 1) .
```

A correct report makes the first bracket zero. A passing attempt does the same for the second. Both brackets are in $`\mathbb{F}_P`$ and $`Z`$ is not, which prevents a false report in one term from cancelling a failure in the other. $`\delta = 0`$ holds exactly when $`v'`$ is correct and $`b = 1`$. The extension field cannot be dropped. With $`Z = 1`$, the report $`v' = v - 1`$ would cancel $`b - 1 = -1`$. Linearity of $`v`$ and $`b`$ in a signer's shares gives each signer a share of $`\delta`$ with no further work.

The preprocessing, which runs before the message, deals each attempt a fresh random vector $`\mathbf{a}`$ over the extension field. The cover is the product $`\mathbf{a}\delta`$. In the last round, $`\mathbf{z} + \mathbf{a}\delta`$ is summed modulo $`P`$. The shares of $`\mathbf{z}`$ enter this sum as integers below $`q`$. The coordinator ends up with $`\mathbf{z}`$ or with noise.

In Helped Moulin the helpers supply a mask of this kind. There the signers cannot multiply, which is why the design needs a MAC key and a round to reach it. The honest shares determine $`\delta`$ here, and that leaves no key to guess. Beskar ([Kolby, Orlandi and Pawlak, 2026](https://eprint.iacr.org/2026/3023)) is another design that opens the keys to its response through an unchecked opening of degree $`2f`$.

## Private verdicts on the commitment

The commitment $`\mathbf{w}`$ is a value modulo $`q`$, and not modulo $`P`$. It gets a separate check, which returns a private verdict to each signer. Preprocessing deals a secret key $`\Delta_w`$. The value under test is

```math
\delta_w = \langle \Delta_w, \mathbf{w} - \mathbf{w}' \rangle .
```

A correct report of round 1 makes it zero, and a false $`\mathbf{w}'`$ almost never does. In fields of degree 16 over $`\mathbb{F}_q`$, a false commitment has probability $`2q^{-16} \approx 2^{-367}`$ of passing in any one attempt. The test runs across the three rounds.

1. Round 1 opens one more value, $`\langle \Delta_w, \mathbf{w} \rangle`$ minus a one-time shared mask. The public result, added to the shares of the mask, brings this product back to a sharing of degree $`f`$. From it each signer computes its share of $`\delta_w`$ locally.
2. For each signer $`j`$, round 2 sums $`a_j\delta_w`$, with $`a_j`$ a fresh shared secret from the preprocessing. The other signers send their terms and $`j`$ holds back its term, which leaves $`j`$ as the only signer able to complete the sum and learn whether the product is 0. Beyond that, $`j`$ learns nothing, thanks to the random factor $`a_j`$.
3. Faced with a product that is not 0, $`j`$ sends zeros in round 3. With the masks of the other signers no longer cancelling, the sum is noise.

## The online phase

Once the message is known, an attempt comprises:

1. the sum of $`\mathbf{w}`$ alongside the masked product for the verdicts, whereupon every signer computes $`c`$ from $`\mathbf{w}'`$;
2. the sum of $`v`$ alongside the verdicts, each signer testing its own;
3. the sum of $`\mathbf{z} + \mathbf{a}\delta`$.

The only additions to the preprocessing are random shared values: $`\Delta_w`$ once, plus, for every attempt, the vector $`\mathbf{a}`$, the mask of the product and one $`a_j`$ per signer. No product and no round are added, and these values are small next to the random signs that every attempt needs anyway.

The security argument is modelled on that of majority Moulin. Its simulation is already built around an ideal signer that outputs $`\mathbf{w}`$, then $`v`$ for a challenge chosen by the adversary, then $`b`$ and $`\mathbf{z}`$ only for the true challenge. The three-round phase requires nothing further. The sole new term is the probability that an honest verdict accepts a false $`\mathbf{w}'`$. The final sum additionally reveals how many times the shares of $`\mathbf{z}`$ wrap past $`q`$, which says nothing about the key. The proof is [Theorem 5 of the adaptive proof](../../proofs/adaptive-moulin-majority.md#62-three-online-rounds).

## Limitations

### No identification of cheaters

Since masked sums cannot be decoded, spoiled and rejected attempts cannot be told apart. The same signers remain able to run six rounds on other attempts from the same preprocessing. In that protocol a false message leaves a [finding](moulin-majority-identify.md), which among $`2f + 1`$ signers may identify no cheater at first. For this reason the coordinator falls back to six rounds for a period whenever a signer sends zeros, or when more attempts fail than chance accounts for. The rule caps how much a cheater can spoil but does not stop the spoiling. No cheater that behaves correctly in six rounds is ever identified. Such a cheater can lower the number of signatures, force six rounds on every attempt after the first in each period, or hold up one request.

### Rejected responses are sent

In the six-round protocol a rejected response is never sent, whereas here it goes out, hidden by the pseudorandom masks and the cover. While the assumptions are unchanged, implementation errors do more harm. Any one of the following exposes a rejected response or lets a false $`\mathbf{w}'`$ through: every honest signer answering round 3 twice, a single unmasked message in that round, or a single reused $`a_j`$.

### Implementations must agree

The masks of rounds 2 and 3 are additionally derived from the challenge that each signer computes itself and from other public values. Implementations that disagree on these therefore expose nothing in three rounds. This leaves three sources of leakage: six-round runs on the same preprocessing, differences in other inputs (e.g. the Lagrange coefficients and the matrix), and faults in a value computed from secret shares ($`v`$, $`\delta_w`$, $`\delta`$ or $`c\mathbf{s}_1`$). All signers must therefore compute alike.

### Cloned or reset signers

The preprocessing is wrapped, as before, by majority Moulin's [sealed layer](moulin-majority.md#limits). The three rounds need no wrapping, because their masks are already functions of the transcript. The layer withstands repeats and copies provided that each batch of preprocessing has an honest signer, and each key generation and resharing an honest party, that is neither copied nor repeated. Its rule on expiry binds in the three rounds too: a signer reads a clock that nothing rewinds after each input, and drops an expired batch before any step.

## Tracing failed attempts

It would be natural to restore identification by tracing a failed attempt in the messages sent with the next one. Tracing divulges the keys of the attempt's masks, and that leaks at three points:

- if one of these keys masks the round's other attempts too, a coordinator that reports a failure falsely obtains a rejected response;
- merging trace steps to save rounds is a second leak: shares of $`v`$ sent before views are compared make $`v`$ available for two challenges under one mask;
- masks limited to the traced attempt still let values of $`\Delta_w`$ out, and they let out a rejected response too unless $`v'`$ is shown true and $`b`$ has been opened as 1.

We have no tracing procedure with a proof.

## Related designs

Helped Moulin runs an online phase of the same kind, in four rounds. The main difference is that its helpers supply the products with MAC keys beforehand, while in this design the signers form the products themselves.

We have [sketched](../../proofs/moulin-majority-sketches.md#three-online-rounds) one more step: a stream expanded from a short seed masks each share of $`\mathbf{z}`$, and the cover is applied to the seeds. Round 3 gets shorter, and the bound picks up a term for a search over seeds. Seeds bring helped Moulin down to three rounds too, if its helpers supply more products. In that setting a corrupt signer learns $`b`$ for a steered challenge, and the ideal signer as specified does not output this bit. An extra call to the ideal signer can output it, and [the signer's bound on paper](../../proofs/moulin-signing.md#2-the-theorem) for classical queries does not change.<sup>[proof](../../proofs/moulin-majority-sketches.md#three-online-rounds) for the call, sketch for the form</sup>

Other threshold schemes manage with few online rounds through different techniques. Beskar runs in three, relying on look-up tables prepared in advance and on keys to $`\mathbf{z}`$ that open only if the attempt passes. The figure reported for Quorus 2.0 ([Bienstock et al., 2026](https://eprint.iacr.org/2026/3044)) is four. [Moulin in two rounds](moulin-two-rounds.md) garbles the test ahead of time and opens $`\mathbf{w}`$ before the message. The three-round phase gets by without garbled tables or a second ring and leaves the ideal signer of majority Moulin as it is. Its preprocessing can still be used by the six-round protocol that identifies cheaters.

An attempt in the three-round phase needs half the online rounds it needs in majority Moulin. In exchange, cheaters can spoil attempts unseen until the coordinator falls back, and implementation errors leak more. [Frazil](frazil.md) improves on this phase. It opens $`\mathbf{w}`$ in advance too, chains its attempts, and signs in fewer rounds, without a garbled table and with far less traffic. [Chained Moulin](moulin-quorum.md#chained-moulin) applies the late coin and attempt chaining to Moulin's batches under the sealed layer, so that the nonces listed after a passing attempt get reused. There are no six rounds for it to fall back on. The three-round phase is still worth having where Frazil's limitations matter. As built, Frazil has no refresh and identifies cheaters only in [a robust form](frazil-robust.md), and its seed count keeps it to about 25 parties.
