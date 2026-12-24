# The dispersed signer

The [generic signer](generic.md) evaluates all of ML-DSA inside threshold FHE. The key, the nonce and the rejection test are never decrypted, which keeps the test completely hidden. Decryption is reserved for the finished signature. The signers carry it out jointly, and each sends a decryption share at least as long as the signature.

Presented here is the *dispersed signer*, a variant for an honest majority or for settings with helpers. A party's answer is only a fraction of a signature in length, about a seventh of one among 25 parties, and a signature is produced in one round.

When every signer but one may be corrupt and no helper answers, answers must be of almost the full length for a black-box reduction that does not program the hash. Such a reduction keeps the key: the group's public key is that of the signer it reduces to. It asks an off-the-shelf signer (unmodified FIPS 204) for signatures and programs no hash. That puts the burden on the last honest party, which must be able to [carry nearly all of the response](signer-bytes.md) single-handedly.

Fewer corrupt parties mean a lower bound. In an instance with 25 parties, 17 must approve a message and eight may be corrupt. Of 17 answering parties, nine are honest. The nine can divide the response among themselves, with each carrying a mere ninth of it. The dispersed signer approaches this bound: with noise and approval tokens counted in, each party sends about a seventh of a signature ([468 of 3,309 bytes](../../code/calc/variants/dispersed_costs.py)).

The saving is only available when several of the answering parties are honest. That condition holds under an honest majority, or when there are *helpers*: additional parties that hold key shares and answer but do not approve messages. With only one honest party, the dispersed signer has no advantage. Its techniques nonetheless shorten the generic signer's answers in that setting (see the end of [Costs](#costs)).

## Overview

The design combines three ingredients:

- each decryption share packs several values;
- the circuit encrypts what it outputs, the signature, under a short *wrap key*;
- each approval takes the form of a 32-byte *token*, and the wrap key can be reconstructed from any $`T`$ tokens.

A party can play two roles. As a *holder* of key shares it answers with a decryption share, and as an *approver* it sends a token. A signer plays both, a helper only the first. All parties appear on one list, each holding a token key. That makes a corrupt helper one of the corrupt parties, and its token goes toward the threshold.

Everywhere on this page, $`N = 25`$ parties take part and the approval threshold is $`T = 17`$. We write $`f`$ for the number of corrupt parties and $`g`$ for the number of values carried by one answer. Concretely, $`f = 8`$ and $`g = 9`$, and any set of $`f + g = 17`$ holders can decrypt.

## Packed decryption shares

A small case comes first, and it is reused later on. Five parties occupy the evaluation points, or *nodes*, $`-2, \dots, 2`$. One of the five is corrupt, so $`f = 1`$. Decryption targets two values, $`x_0`$ and $`x_1`$, giving $`g = 2`$.

Two sharings of the decryption key $`\mathbf{k}`$ are made, $`\mathbf{k}X + \mathbf{r}_0`$ and $`\mathbf{k}X^2 + \mathbf{r}_1`$, and their constants are uniform. Any one share of either sharing is uniform. Each party applies its first share to the first ciphertext and its second share to the second, and adds up the two results. By the linearity of decryption in the key, the results are evaluations of the polynomial $`x_1X^2 + x_0X + \rho`$, in which the uniform $`\rho`$ gathers what the constants contribute. Both values follow from any three results.

The general construction uses $`g`$ sharings. Sharing $`j`$, for $`j \lt g`$, puts the key at $`X^{f+j}`$, over $`f`$ uniform coefficients. The $`g`$ values are then recoverable from any $`f + g`$ answers. When eight parties are corrupt, 17 answers deliver nine values.

Flooding noise goes into every answer. This noise is a large random term, and it masks the small gap between the true answer and the answer a simulator can compute. Interpolating means dividing by differences of nodes, and modulo the ciphertext modulus $`P`$ the resulting fractions are large. To clear them, the generic signer multiplies by factorials, and among 25 parties this uses up [147 spare bits per value](../../proofs/generic.md#5-no-cap-on-signatures). Two choices do away with most of these bits, the first made for the simulator and the second for the decoder.

### Simulation with the key in the top coefficients

The simulator knows the values and the shares of the $`f`$ corrupt parties, but not the errors with which the ciphertexts decrypt. Each honest answer it outputs has to be correct up to a small shift, which noise flooding conceals.

For a toy instance, set $`f = 1`$ and $`g = 2`$, make node 1 the corrupt one, and let $`x_0`$ and $`x_1`$ decrypt with errors $`\delta_0`$ and $`\delta_1`$. As its polynomial the simulator picks the one whose top coefficients are $`x_0`$ and $`x_1`$ and which passes through the corrupt party's point. The true polynomial and this one differ by $`\delta_1X^2 + \delta_0X`$ plus a constant. Because the difference is zero at node 1, it is equal to $`\delta_1(X^2 - 1) + \delta_0(X - 1)`$. The simulator's error at node 2 is $`\delta_0(2 - 1) + \delta_1(4 - 1)`$, which involves no fraction.

More generally, when the secrets occupy the top coefficients, the shift comes from dividing by the polynomial that is zero at every corrupt node. That polynomial is monic with integer coefficients. This makes the shift an integer, and the ciphertexts' errors require no special form.

### Decoding modulo a prime

The decoder rounds the noise away first and divides afterwards. This relies on each decrypted value being a *word* of about 256 bits, meaning a piece of the circuit's output placed at scale $`P/p_0`$ for a prime $`p_0`$.

A run of $`f + 1`$ adjacent nodes among the answering parties forms a *window*. With short integer weights, the answers of a window can be combined so that all $`f`$ low coefficients, the uniform ones, cancel. For three adjacent nodes, for instance, the weights $`1, -2, 1`$ cancel a linear polynomial. These weights are a divided difference whose denominators have been cleared. After weighting, the sum is an integer combination of the $`g`$ words plus noise. For the toy instance, the answers from nodes 0, 1 and 2 make up two windows, with differences $`x_0 + x_1`$ and $`x_0 + 3x_1`$.

Because each word is placed at scale $`P/p_0`$, rounding any such combination yields a residue modulo $`p_0`$ free of noise. The $`g`$ windows provide a linear system in the $`g`$ words that can always be solved modulo $`p_0`$.

The noise grows by the weight of a window and no more. The weight is the sum of the absolute values of the window's integer weights. In the 17-of-25 case, a value accordingly needs 24 spare bits if any 17 parties answer and 9 if all 25 do, as opposed to 147 for the generic signer ([computed](../../code/calc/variants/dispersed_costs.py) from [the weights of windows](../../proofs/generic-dispersed.md#3-windows)). The party that relays messages and assembles the signature, the [coordinator](../../terms.md#coordinator), decodes from whichever answers do arrive, and the answering set need not be specified in advance.

## Wrapping the output under a shared key

In the generic signer, honest answers may carry masks that cancel when all answers are combined. This keeps the earliest honest answers from revealing anything about the output. Packing rules this out. Masks that cancel during decoding have to lie on a polynomial of degree below $`f`$, and the masks of the $`f`$ corrupt parties already fix such a polynomial. As a result the corrupt parties know every honest mask, and any honest answer leaks information about the output the moment it is sent. A proof would have to treat the message as signed from the first answer onward, before any party has approved it.

This is addressed with the method of [Krawczyk](../../references.md#krawczyk93), which encrypts the long secret, disperses the ciphertext and shares only the short key. In this setting the long secret is the signature, so the circuit's output is the *wrapped* signature

```math
x = \mathsf{sig} \oplus \mathsf{Str}(\mathsf{wk}, \mu),
```

with $`\mathsf{Str}`$ a keystream, $`\mu`$ the message and $`\mathsf{wk}`$ the 32-byte wrap key. The holders' answers decrypt to $`x`$ only.

The wrap key is fixed by the tokens. Every party holds a token key that the circuit is also able to derive. A party's token is a PRF of $`\mu`$ under that key. Taken byte by byte, the first $`T`$ parties' tokens define a polynomial over $`\mathrm{GF}(2^8)`$ with $`\mathsf{wk}`$ as its value at zero. For every remaining party, the output includes a correction mapping that party's token to its point on the polynomial. Consequently any $`T`$ tokens recover the wrap key, and a smaller set of tokens reveals nothing about it.

The construction above covers approval by any $`T`$ parties. In the *named* variant, the request specifies a set $`S`$ of approvers beforehand, and a token is a PRF of $`\mu`$ and $`S`$. The circuit derives $`\mathsf{wk}`$ as a PRF of $`\mu`$ under an encrypted key belonging to the circuit. The output includes the sum of $`\mathsf{wk}`$ and the tokens of $`S`$. Holders are required to verify that $`S`$ is made up of $`T`$ or more distinct parties, since otherwise a set of corrupt parties opens the wrap key with no approval.

Over the four steps of signing, holders decrypt and approvers approve:

1. The coordinator distributes the message to the holders and the approvers.
2. Every holder evaluates the circuit itself, since an answer on ciphertexts taken from the coordinator gives away the key, and returns its answer: one rounded value for each group of $`g`$ words of the output, 13 values in this instance, each of which reads all $`g`$ sharings. Holders do this without needing any approval.
3. An approver that approves the message sends its token.
4. The coordinator recovers $`x`$ by combining the answers one window at a time and rebuilds $`\mathsf{wk}`$ from the tokens. It then unwraps the signature and verifies it.

Consequently, a helper does not need evidence from the signers of their approval before answering, since without the tokens its answer is harmless. A signer not asked for an answer does no encryption of any kind and merely computes its token.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-dispersed-dark.svg">
  <img src="../../figures/side-dispersed.svg" width="640" alt="Under encryption the signature is added to a stream from a short wrap key. The wrapped words become the top coefficients of a polynomial whose low coefficient is uniform. Each holder sends one noisy point, and windows of neighbouring points return the words. Tokens from T approvers give the wrap key, which opens the signature.">
</picture>

**Figure 1.** The toy instance has five parties with one of them corrupt, two words of wrapped signature, and three holders answering. Since the answers carry nothing but the wrapped words, no approval is required for them.

## Security

The setting has static corruption of at most $`f \lt T`$ parties, a coordinator that may itself be corrupt, and $`N \le 255`$. The key shares are produced either by a dealer or [by generic MPC](../../proofs/generic-dispersed.md#6-where-the-sharings-come-from). The verifier is the ML-DSA-65 verification algorithm of FIPS 204, used with one long-term key generated as that standard prescribes.

Strong unforgeability of ML-DSA-65 and collision resistance of SHAKE256 underpin the distribution of the signatures, and the proof does not program the hash. Both are assumptions about the standards as they stand. The mechanism that computes the signatures needs PRFs, a collision-resistant hash for naming keys, and LWE with a very wide modulus. That is a lattice problem, but its parameters differ from the standard's. Faster FHE schemes assume circular security, which is security for a key encrypted under itself. That premise is not among the lattice problems, and no reduction for it is known.

The proof has three routine steps. Flooding makes each honest answer a function of the output. An LWE step strips the key from the ciphertexts. Random functions take the place of the PRFs.

A fourth step is particular to this design. The wrapped signature $`x`$ is released before any approval is given. In consequence, the reduction is obliged to query its signing oracle on messages that the adversary may still attack. If the adversary later outputs a valid pair that differs from the oracle's, the reduction forwards that pair. Being new and valid, it breaks *strong* unforgeability. FIPS 204 describes ML-DSA as designed for this notion.

Alternatively, the adversary may output the very signature the oracle returned. Until enough tokens have been released, $`x`$ appears uniform. This makes the oracle's signature independent of the adversary's view, and it amounts to a fresh run of the signer. The probability that a fresh run returns the adversary's output is denoted $`\varpi`$. The argument involves three events:

- The adversary's output coincides with the oracle's signature. Its probability is $`\varpi`$.
- The oracle's signature differs from the adversary's output, which happens with probability $`1 - \varpi`$. The adversary's output is then a valid signature that the oracle did not return.
- Two more runs each return the adversary's output, with probability $`\varpi^2`$. Because each run hashes fresh randomness, this event is a collision of SHAKE256 between two runs.

The first event is bounded by means of the other two. For any $`\epsilon \gt 0`$, $`\varpi \le \epsilon(1 - \varpi) + c_\epsilon\varpi^2`$, where $`c_\epsilon = (1 + \epsilon)^2/4\epsilon`$.

The analysis assumes static corruption and a dealt key, and it takes the encryption scheme as a parameter. It also assumes that the scheme supports read-out at a chosen scale, and [Lemma 1 on short answers](../../proofs/generic-short-answers.md#1-read-out-at-any-scale) proves this for the levelled scheme from LWE. When $`\epsilon = 1/16`$ and $`Q_m`$ messages receive an answer, [the proof](../../proofs/generic-dispersed.md) establishes

```math
\Pr[\text{forgery}] \le 1.07\,\varepsilon_{\rm suf} + 4.6\,\varepsilon_{\rm coll} + 5.6\,Q_m\varepsilon_{\rm stream} + \varepsilon_{\rm lwe} + (2N + 1)\varepsilon_{\rm prf} + \text{small terms}.
```

The terms on the right are the advantages against strong unforgeability, collision resistance, the keystream $`\mathsf{Str}`$, LWE and the PRFs, and $`N`$ counts the parties. The proof programs no oracle and treats classical adversaries.

The bound regards a message as signed only after enough honest parties have released their tokens. With a corrupt set $`C`$, enough means $`T - \lvert C\rvert`$ honest parties. In the named form it means every honest party of the named set $`S`$.

There are three further losses in the bound:

- **Distribution of the signatures.** The factor 1.07 means a loss of 0.09 bit, the logarithm of 17/16. The running time of the reduction is a different matter: it runs the circuit once on every request and is as slow as the mechanism. If only the hash is counted, that comes to about $`2^{49}`$ cycles on a faster FHE scheme at 8.5 s for each permutation. With the scheme the proof assumes, at 128 bits, the figure is $`2^{127}`$ operations. Both are estimates from [a script](../../code/calc/variants/dispersed_costs.py). Because the reductions to LWE and to the PRFs are equally slow, the dimension for 128 bits leaves no bound after a handful of messages. [Roughly twice that dimension](../../proofs/generic.md#10-the-price) is needed; keys of 32 bytes keep 137 bits or less against an adversary that is not charged for this work.
- **Keystream.** Suppose the adversary is charged for the work of these evaluations and 32-byte keys are broken by nothing better than key search. Under these conditions the keystream's term falls slightly short of category 3, the level of ML-DSA-65, at $`2^{64}`$ messages. With the scheme the proof assumes, the evaluations use up almost all of this level; they alone put the term at about $`2^{-6}`$.<sup>[estimated](../../proofs/generic-dispersed.md#4-the-theorem)</sup>
- **Adaptive corruption.** With dealt shares, the reduction guesses the corrupt set. With eight of the 25 parties corrupt, every term loses about 20 bits, the logarithm of the $`\binom{25}{8}`$ possible sets, and 20.8 bits in the named form.<sup>[proof](../../proofs/generic-dispersed.md#4-the-theorem), by [a guess of the set](../../proofs/adaptive-tools.md#3-guessing-the-set)</sup>

## Costs

The dispersed signer is strong on bytes and rounds and weak on computation. In bytes it does better than each main design with eight of the 25 parties corrupt:

- [Frazil](../test-hidden/frazil.md) programs the hash and involves all 25 parties in preprocessing. Its traffic is tens of kilobytes over about three rounds.
- [Yedoma](../test-hidden/yedoma.md) shares this design's choice not to program the hash. Over something like twenty rounds it sends tens of kilobytes, with all 25 parties online.
- [Packed Moulin](../test-hidden/moulin-packed.md) puts several secrets on one polynomial in preprocessing. It sends hundreds of kilobytes.
- [Gyre](../test-opened/gyre.md) is robust, and its traffic runs to megabytes.

Computation is another matter. All four are practical and the dispersed signer is not, since each holder evaluates the full ML-DSA signer under FHE (see the first item under [Limitations](#limitations)).

Wrapping the signature makes this evaluation only slightly heavier and one level deeper. The remaining costs depend on four choices:

- **Nodes.** Nodes can be chosen [in a small ring](../../proofs/generic-short-answers.md#5-what-rests-on-it-and-limits) and not among the integers, as a [toy implementation](../../code/calc/variants/dispersed_ring.py) does. A smaller modulus results, saving a few bytes.
- **Stored shares.** The nine values of a holder's answer come from nine sharings of the key, and a holder stores nine shares, each as large as the decryption key. Pairwise keys between holders let the other eight shares be derived from the first in one round, and the deals are not verified. The derivation hinges on rules whose removal let a toy leak the key. Among them are $`f + 1`$ distinct dealers, fresh coins for each deal, and an authenticated seal whose key is fresh and has the run, both ends and the index of the sharing as inputs. With these rules in place, all a false deal does is add an offset that its maker knows. Even so, it corrupts all outputs built on the recipient's answer, and nothing in it points to the cheater. An alternative is to multiply one share by powers of the node. That gives five values among any 17, and answer and token grow from 468 B to 846 B.<sup>[proof](../../proofs/generic-dispersed.md#6-where-the-sharings-come-from), with the rules in Table D</sup>
- **Evaluating holders.** There is a trade-off between bytes and computation. If the evaluation is left to nine holders, each of them sends more than a full signature, while the other eight signers send only their tokens.<sup>proof: [Lemma 2](../../proofs/generic-dispersed.md#3-windows) and [Theorem 1](../../proofs/generic-dispersed.md#4-the-theorem) at $`g = 1`$</sup>
- **Output with corrupt parties present.** With dealt shares, no named set, and both $`T`$ and $`f + g`$ at most $`N - f`$, the honest parties can manage both answering and approval without the others. In this approach the coordinator asks all 25 parties. When the 17 honest ones have answered and approved, it goes through the sets of 17, at most $`\binom{25}{8}`$ = 1,081,575 of them, until a signature comes out of one. None of this lengthens an answer.<sup>[proof](../../proofs/generic-dispersed.md#7-variants)</sup>

The generic signer, in the setting where all signers but one may be corrupt, can use the same techniques. For any answering set, integer nodes with words modulo a prime and the key in the top coefficient make the answer a quarter shorter (5.2 kB becomes 3.9 kB). With ring nodes it is a third shorter (3.5 kB).<sup>[proof; computed](../../proofs/generic-short-answers.md#5-what-rests-on-it-and-limits)</sup> Tokens also let the generic signer count a message as signed only after $`T - \lvert C\rvert`$ honest parties have approved, and no random oracle is needed for this. This comes with the tokens' bytes and with the premise used here, strong unforgeability of ML-DSA-65.

## Limitations

The list below is ordered by severity.

- **Computation.** On FHE schemes with circular security, each holder needs [between minutes and months](../../proofs/generic.md#10-the-price) for the evaluation. These figures exclude a final step to the wide modulus needed for flooding. For the scheme assumed in the proof, the evaluation is infeasible. A [toy implementation](../../code/calc/variants/dispersed_toy.py) evaluates the circuit in the clear and produces signatures that an unmodified verifier accepts. The construction locates a boundary of the design space; it is not a practical signer.
- **Two thresholds.** Regardless of $`T`$, the key can be recovered by any $`f + 1`$ holders acting together. Any $`T`$ token keys suffice to sign, provided the holders answer.
- **Unrestricted queries.** Holders answer any message that reaches them, no matter who sent it. Each answer means one evaluation by a holder, and the premise counts it as a signing call. After shares are renewed, the old token keys have to be erased. Answers are collected with no approval step, and any $`T`$ old token keys gathered over time would open them. The same holds for all old shares, deals, pair keys, noise keys and keys that open the dealer's message: with the shares of the corrupt parties, any one of them can leak the key. The old label regenerates the old keys, so new token keys need a new label. The proof handles one set of shares, and a [toy implementation](../../code/calc/variants/dispersed_inputs.py) exercises each of these rules.
- **No cheater identification.** A run with a false answer or token fails, and the failure does not say who cheated. Searching for a clean set scales as $`\binom{N}{f}`$. The search points out a cheater to the coordinator only, and only if all parties have replied over authenticated links. If one honest party is silent, false answers that cancel can keep an honest party out of all signing sets.
- **Plain unforgeability.** An argument that starts from plain instead of strong unforgeability is looser by a factor of $`Q_m`$, the number of answered messages. In outline, an added round gets rid of both the wrap and this loss. Tokens are sent first and carried in the request, and the circuit outputs the signature if $`T`$ distinct tokens are valid and zeros otherwise. A reduction then has to produce signatures only for messages that already count as signed. This handles only approval by any $`T`$ parties. For a named set, $`T`$ tokens would be enough to sign even though another honest member has not approved. Signing in one round is possible thanks to the wrap.

## Related work

[Packed Moulin](../test-hidden/moulin-packed.md) packs several secrets into one polynomial during preprocessing. The dispersed signer, by contrast, applies packing in the final decryption.

A signer's contribution is also reduced to a short token in [servers gated by approvals](../test-opened/stateless-helpers.md). Those servers check the approvals before signing, while the holders here never see the approvals.

The sharings follow the layout of [Fosli et al.](https://eprint.iacr.org/2021/1532) (Remark 2). [*SPRINT*](../../references.md#sprint) uses one share for several Schnorr signatures. As we do, and for the same reason, [Cramer, Fehr and Stam](https://doi.org/10.1007/11535218_21) put the secret in the top coefficient. [Kim et al.](../../references.md#kllps26) invert a clearing factor modulo the plaintext modulus, whereas the generic signer relies on factorials. [*Tulva*](../../references.md#tulva) and [*Pilvi*](../../references.md#pilvi) provide short decryption shares for arbitrary sets over rings. Wrapping the output and sharing its key are based on [Krawczyk](../../references.md#krawczyk93). Proofs for [adaptor signatures](https://eprint.iacr.org/2020/476) also query the signer on the target message.
