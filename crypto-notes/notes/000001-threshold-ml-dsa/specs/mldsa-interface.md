# The interface to ML-DSA: from a joint response to a stock signature

Every construction that signs for the stock verifier (unmodified FIPS 204) under a single shared key finishes with the same public steps, and they are specified once here. The exception is [evaluating the full signer under threshold FHE](generic-fhe.md), along with its variants. Symbols and algorithm numbers are those of [FIPS 204](https://doi.org/10.6028/NIST.FIPS.204). Because every input to these steps is public, any party may run them, and none needs a constant-time implementation. The functions named below are implemented in [code/common/mldsa](../code/common/mldsa). [lean/ties/Refine/Mldsa](../lean/ties/Refine/Mldsa) specifies what each one computes, expressed through the standard's algorithms and through Assemble as defined in [lean/Fips204](../lean/Fips204).

## Parameters

| | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|-|-|-|-|
| $`(k, \ell)`$ | (4, 4) | (6, 5) | (8, 7) |
| $`\eta`$, $`\tau`$, $`\beta = \tau\eta`$ | 2, 39, 78 | 4, 49, 196 | 2, 60, 120 |
| $`\gamma_1`$ | $`2^{17}`$ | $`2^{19}`$ | $`2^{19}`$ |
| $`\gamma_2`$ | $`(q-1)/88`$ | $`(q-1)/32`$ | $`(q-1)/32`$ |
| $`\omega`$ | 80 | 55 | 75 |
| $`\lambda`$; bytes of $`\tilde{c}`$ | 128; 32 | 192; 48 | 256; 64 |
| bytes of key, signature | 1,312, 2,420 | 1,952, 3,309 | 2,592, 4,627 |

All three parameter sets have $`q = 8380417`$, $`n = 256`$ and $`d = 13`$. The verifier uses $`\beta`$ only through $`\gamma_1 - \beta`$, so the bound it checks does not change when a protocol changes the distribution of the key. The stock signer's tests hide the key only when $`\beta`$ bounds the coefficients of $`c\mathbf{s}_1`$ and $`c\mathbf{s}_2`$.

## 1. PublicKey($`\rho`$, $`\mathbf{t}`$)

Input: a seed $`\rho`$ of 32 bytes and $`\mathbf{t} \in R_q^k`$.

1. $`(\mathbf{t}_1, \mathbf{t}_0) \leftarrow \mathsf{Power2Round}(\mathbf{t})`$ (Algorithm 35).
2. $`\mathsf{pk} \leftarrow \mathsf{pkEncode}(\rho, \mathbf{t}_1)`$ (Algorithm 22), and $`\mathit{tr} \leftarrow H(\mathsf{pk}, 64)`$.
3. Return $`(\mathsf{pk}, \mathit{tr}, \mathbf{t}_0)`$. Parties may keep and publish $`\mathbf{t}_0`$.

The seed comes from a trusted dealer or from a joint coin that no party can choose. A cheater can still abort and retry, and the proofs account for this by counting key generations, as in [majority Moulin](../proofs/moulin-majority.md#5-many-keys). A fixed constant seed is usable only in proofs that program ExpandA, and it gives all keys the same matrix. Each construction states which source it uses. Functions: sign::split_public (which overwrites $`\mathbf{t}`$ with $`\mathbf{t}_0`$ modulo $`q`$), hash::tr.

## 2. Representative($`\mathit{tr}`$, $`\mathit{ctx}`$, $`M`$)

1. If $`\mathit{ctx}`$ has more than 255 bytes, fail.
2. $`M' \leftarrow 0 \Vert \lvert\mathit{ctx}\rvert \Vert \mathit{ctx} \Vert M`$. For pre-hashed signing, $`M' \leftarrow 1 \Vert \lvert\mathit{ctx}\rvert \Vert \mathit{ctx} \Vert \mathit{OID} \Vert \mathit{PH}(M)`$ (Algorithm 4). The first two items are one byte each.
3. Return $`\mu \leftarrow H(\mathit{tr} \Vert M', 64)`$.

Every party whose approval counts must compute $`\mu`$ itself, from the key that it holds and the context and message that its application approved. For pre-hashed signing the application also approves the mode and the hash function, which must have at least $`\lambda`$ bits of strength against collisions and second preimages (section 5.4 of the standard). The party builds $`\mathit{OID}`$ and $`\mathit{PH}(M)`$ from these, never accepting them from the [coordinator](../terms.md#coordinator), the untrusted party that forwards messages. The function hash::mu_hashed takes both from its caller and checks neither. An approver that takes $`\mu`$ from the coordinator approves every pair $`(\mathit{ctx}, M)`$ that the coordinator can form. A party with no approval of its own, such as a helper in [Pingo for helpers and larger groups](glaze-helped.md), takes the message or $`\mu`$ as its construction specifies. Functions: hash::mu, hash::mu_hashed.

## 3. Challenge($`\mu`$, $`\mathbf{w}_1`$)

Input: $`\mathbf{w}_1`$ with coefficients in $`[0, (q-1)/2\gamma_2)`$.

1. $`\tilde{c} \leftarrow H(\mu \Vert \mathsf{w1Encode}(\mathbf{w}_1), \lambda/4)`$ (Algorithm 28).
2. $`c \leftarrow \mathsf{SampleInBall}(\tilde{c})`$ (Algorithm 29).

Each party must compute $`c`$ itself, from a $`\mathbf{w}_1`$ that the protocol has already bound, unless its construction specifies another rule and its proof covers that rule, as for the sent challenges of [joined Glaze](glaze-joined.md#7-signing). Functions: hash::commitment_hash, sample::try_challenge.

## 4. Assemble($`\mathsf{pk}`$, $`\tilde{c}`$, $`\mathbf{z}`$, $`\mathbf{w}_1`$)

Input: the summed response $`\mathbf{z} \in R_q^\ell`$.

1. If $`\lVert\mathbf{z}\rVert_\infty \ge \gamma_1 - \beta`$, fail.
2. $`\mathbf{v} \leftarrow \mathbf{A}\mathbf{z} - c2^d\mathbf{t}_1`$, with $`\mathbf{A} = \mathsf{ExpandA}(\rho)`$ and $`c = \mathsf{SampleInBall}(\tilde{c})`$.
3. For each coefficient, $`h \leftarrow 1`$ if $`\mathsf{HighBits}(v) \ne w_1`$, and $`h \leftarrow 0`$ otherwise.
4. If $`\mathsf{UseHint}(\mathbf{h}, \mathbf{v}) \ne \mathbf{w}_1`$, fail.
5. If $`\mathbf{h}`$ has more than $`\omega`$ ones, fail.
6. Return $`\mathsf{sigEncode}(\tilde{c}, \mathbf{z} \bmod^{\pm} q, \mathbf{h})`$ (Algorithm 26).

If $`\tilde{c}`$ came from section 3 on $`(\mu, \mathbf{w}_1)`$, the output verifies on $`\mu`$. Conversely, if Verify accepts $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$, then Assemble on $`\tilde{c}`$, $`\mathbf{z}`$ and the $`\mathbf{w}_1`$ that the verifier recomputes returns the same bytes: $`\mathbf{z}`$, $`c`$ and $`\mathbf{w}_1`$ fix the hint, and its encoding is canonical <sup>[Lean](../lean/Fips204/Statement/Interface.lean "AssembleSound, AssembleComplete")</sup>. In Lean the loops of ExpandA and SampleInBall each take a bound as a parameter. Both claims hold at all bounds, and Assemble and Verify give no value once a bound is passed ([bound](../lean/BOUNDS.md#s4)). The tie to the crate takes [the crate's bounds](../lean/TIES.md#ml-dsa): 336 triples (1,008 bytes) for an entry of the matrix and 256 bytes for SampleInBall. Past them the code refuses: it expands no key, assembles no signature and accepts none.<sup>[Lean](../lean/ties/Refine/Mldsa/Main.lean#L6 "Refine.Mldsa.refines")</sup> Function: PublicKey::assemble.

A failure in Assemble occurs after the response has been released, so the message counts as signed and the nonce as spent. A stock signer never outputs a response with more than $`\omega`$ hints or with $`\lVert c\mathbf{t}_0\rVert_\infty \ge \gamma_2`$ (Algorithm 7, line 28). A construction whose proof relays a stock signer's answers must therefore count the hints, in secret or through a public bound, before $`\mathbf{z}`$ is opened in full, and its proof must cover every part that is opened earlier. The test on $`c\mathbf{t}_0`$ is public and can fail only in ML-DSA-44. There each party of such a construction also runs it, on the $`\mathbf{t}_0`$ in its own record, before any part of $`\mathbf{z}`$ is opened, and a failure ends the attempt and spends its nonce. This test is not part of Assemble.

## Duties of every construction

- **One challenge for a nonce.** A party answers at most once on a nonce, across retries, restarts and copies, but for repeats that its specification allows under the same challenge, as in [the stateless signer](nunatak-stateless.md). Two responses on one nonce under different challenges give $`\mathbf{s}_1`$ ([attack](../code/calc/security/attacks-signer-leaks.py)). Where several sets of parties can open a response on one nonce, also inside one signer set, this is not enough: two sets that meet only in corrupt parties can each answer once ([a pooled nonce](../ideas/across/state.md#one-mask-under-two-multipliers)). The construction must then keep a response from opening under a second challenge, also where honest parties are shown different views.
- **No release without a pass.** A value that the construction's test guards opens only after that test has passed: rejected responses, once shown, give $`\mathbf{s}_1`$ ([attack](../code/calc/security/attacks-signer-leaks.py)). Each specification fixes what may be sent earlier, such as masked values.
- **Range checks.** A received ring element has coefficients below $`q`$, and a received $`\mathbf{w}_1`$ lies in its range.
- **Loops.** SampleInBall and ExpandA read a stream until enough values pass. Appendix C of the standard recommends no bound, and permits bounds of at least 221 bytes (SampleInBall) and 894 bytes (each entry of ExpandA), which are exceeded with probability about $`2^{-256}`$ or less. All parties must use the same bound. A party aborts at the bound, as Appendix C asks. At bounds of at least 256 bytes and 1,008 bytes (those of the crate) it may instead continue with the values placed so far and zeros in the remaining places. The crate's calls that return no flag, such as sample::challenge and sample::expand_a, continue in this way. Those that return one, such as sample::try_challenge, leave the abort to the caller, and the crate's verifier refuses. A uniform stream falls short at these bounds with probability below $`2^{-425}`$ for a challenge of ML-DSA-65 ($`2^{-331}`$ at ML-DSA-87) and $`2^{-546}`$ for an entry of the matrix.<sup>[computed](../code/calc/common/loop_bounds.py)</sup> Continuing relies on this event being rare, since a challenge of low weight can pass tests that assume full weight ([Glaze](../proofs/glaze-calls.md#2-public-streams-of-fixed-length)). With the hash modelled as a random oracle, the bounded loops return the values of the unbounded ones until an honest call meets a short stream, including on a seed chosen by a peer. A bound over $`Q`$ calls in total therefore grows by [the gain of a search](../proofs/ladder-lemmas.md#limits): at most $`Q`$ times this probability, or $`8(Q + 1)^2`$ times it for quantum queries ([Hülsing, Rijneveld and Song](../references.md#hrs16)). At smaller bounds, or with a fixed hash, a specification that continues states why, and its proof must cover the rule. The 2024 text of the standard allows no bound below 814 on the signer's attempts. NIST's list [FIPS 204: Potential Updates (Errata)](https://csrc.nist.gov/files/pubs/fips/204/final/docs/fips-204-potential-updates.xlsx) (July 2026) raises it to 821, because the count of hints also rejects, and gives 5.14 attempts on average for ML-DSA-65 ([Kwiatkowski, 2026](https://eprint.iacr.org/2026/2456)). The bound enters our proofs at [the step to the standard's signer](../proofs/low-bits.md#games-and-results), which is stated for every bound of 814 attempts or more and so covers 821, and the crate stops at 1,000.

## Test vectors

[code/common/mldsa/vectors](../code/common/mldsa/vectors) holds a small selection of NIST's ACVP vectors and Wycheproof's for the standard's algorithms and of the Keccak team's vectors for its hashes, two cases we wrote, and the script that builds a full list from the same sources, with a later revision of ACVP. The crate passes [the full list](../code/common/mldsa/vectors/README.md#the-full-set) of 5,818 cases. [tests/scheme.rs](../code/common/mldsa/tests/scheme.rs) tests Assemble.
