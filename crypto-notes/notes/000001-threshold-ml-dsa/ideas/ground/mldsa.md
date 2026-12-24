# ML-DSA for threshold signing

What follows is an account of what an ML-DSA verifier checks, what it leaves unconstrained, and how much noise the unconstrained parts can absorb. Familiarity with Schnorr signatures and [FROST](yardsticks.md) is assumed.

A threshold protocol for ML-DSA must output bytes that pass the standard Verify, but it is under no obligation to follow the standard Sign. The Verify of FIPS 204, used untouched, checks one norm, one count and one hash equation. How the key or the nonce was sampled is invisible to it. Except for designs that [run all of Sign under encryption](../walls/generic.md), any design that signs under one shared key leans on the gap between what Sign does and what Verify checks. Here that gap is made precise. It turns out that the difficulty left over reduces to one secret bit, which says whether a given response may be released.

## Comparison with Schnorr signatures

Like the Schnorr scheme that FROST distributes, ML-DSA proceeds in three moves: commit to a nonce, hash to a challenge, send a response. Scalars are replaced by vectors of polynomials in $`R_q = \mathbb{Z}_q[X]/(X^{256}+1)`$ with $`q = 8380417`$, and the generator by a public matrix $`\mathbf{A}`$, whose shape in ML-DSA-65 is 6 by 5. That puts $`5 \cdot 256 = 1{,}280`$ coefficients in a nonce or a response and $`6 \cdot 256 = 1{,}536`$ in a commitment. Ranges in the table are taken coefficient-wise, so the nonce is uniform on a box. The symbol $`\mu`$ denotes a digest of the public key and the message.

| | Schnorr | ML-DSA |
|-|-|-|
| key | $`x`$ uniform, $`P = xG`$ | $`\mathbf{s}_1, \mathbf{s}_2`$ uniform on $`[-4, 4]`$, $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ |
| nonce | $`r`$ uniform | $`\mathbf{y}`$ uniform in a box of width $`2\gamma_1 = 2^{20}`$ |
| commitment | $`R = rG`$ | **high bits** $`\mathbf{w}_1`$ of $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ |
| challenge | $`c = H(R, P, m)`$ | $`c`$ from $`\tilde{c} = H(\mu \Vert \mathbf{w}_1)`$, with 49 coefficients $`\pm 1`$ |
| response | $`z = r + cx`$ | $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$, **released only if tests pass** |
| extra | | a **hint** $`\mathbf{h}`$ with at most 55 ones |

The second secret, $`\mathbf{s}_2`$, is noise. Without it, $`\mathbf{s}_1`$ would follow from $`\mathbf{t}`$ by linear algebra. Of the three differences marked in bold, the tests are inescapable. The lattice problem that the scheme is based on is hard only for short solutions. This forces the response to be short, and a short value cannot wrap modulo $`q`$. A Schnorr response $`z`$ does wrap, and it is uniform for any $`x`$. In ML-DSA, on the other hand, the response $`\mathbf{z}`$ takes values in a box shifted by $`c\mathbf{s}_1`$, and around the edges of the box the shift shows through. Fiat-Shamir with aborts ([Lyubashevsky, 2009](https://doi.org/10.1007/978-3-642-10366-7_35)) throws such an attempt away and begins again. The remaining two differences are a matter of compression. High bits make the signature shorter, and hints make a shorter public key possible.

## Rejection tests, rounding and hints

**Rejection sampling.** An attempt pairs one nonce with one challenge. The coefficients of $`c\mathbf{s}_1`$ are bounded in absolute value by $`\beta = 49 \cdot 4 = 196`$. The signer releases $`\mathbf{z}`$ only when all of its coefficients are smaller than $`\gamma_1 - \beta`$ in magnitude. Any shift that can occur covers this inner region of the box uniformly, and so a released response is uniform regardless of the key. (Schemes with a larger modulus drown the shift in noise instead. On this, see [flooding](../test-skipped/flooding.md).)

**Rounding.** Anyone who has $`\mathbf{z}`$ can compute $`\mathbf{A}\mathbf{z} - c\mathbf{t} = \mathbf{w} - c\mathbf{s}_2`$, which is near $`\mathbf{w}`$ without being equal to it. Signer and verifier agree on high bits instead ([Bai and Galbraith, 2014](https://eprint.iacr.org/2013/838)). Each coefficient falls into one of 16 cells of width $`2\gamma_2 = (q-1)/16`$, and $`\mathbf{w}_1`$ lists which cells they fall into. A second test rejects the attempt if $`\mathbf{w} - c\mathbf{s}_2`$ comes closer than $`\beta`$ to some cell boundary. When the attempt passes, $`\mathbf{w} - c\mathbf{s}_2`$ is in the same cell as $`\mathbf{w}`$, and its low bits, which give its position inside the cell, do not depend on $`\mathbf{s}_2`$. The two tests pass with probabilities 0.62 and 0.32 <sup>[computed](../../code/calc/methods/budgets.py)</sup>, and on these figures one attempt in 5.1 ends in a signature ([FIPS 204](https://doi.org/10.6028/NIST.FIPS.204), Table 1).

**Hints.** Of $`\mathbf{t} = 2^{13}\mathbf{t}_1 + \mathbf{t}_0`$, the public key stores the high part and nothing more. The verifier lacks the low part, so the value it computes is off by $`c\mathbf{t}_0`$, an error that pushes about 38 of the 1,536 coefficients across a boundary. A hint bit marks each such coefficient and tells the verifier to move it back (Figure 1). In the rare case that more than 55 are needed, the signer starts over. The low part of the key is dropped to save space, and it is not secret. The standard says as much (section 6.1), the published proofs grant it to the adversary ([Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916), section 4.2), and [our security games](proof-recipe.md#the-forgery-game-and-the-lattice-problems) do the same.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/methods-cells-dark.svg">
  <img src="../../figures/methods-cells.svg" width="640" alt="One coefficient on a line of rounding cells, for the signer and for the verifier.">
</picture>

Figure 1: the line of rounding cells with one coefficient on it, from the signer's side and from the verifier's. The signer makes sure that $`\mathbf{w} - c\mathbf{s}_2`$ does not leave the cell of $`\mathbf{w}`$, and the hint cancels the displacement by $`c\mathbf{t}_0`$. The drawing is not to scale: $`\beta`$ is 1/2,700 of a cell, and $`c\mathbf{t}_0`$ is about 1/30.

## Verification

The FIPS 204 verifier starts from the key $`(\rho, \mathbf{t}_1)`$: it expands $`\mathbf{A}`$ from the seed $`\rho`$ and sets $`\mu = H(H(\mathsf{pk}) \Vert M')`$ for the message with its context string. Length checks aside, it tests $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ against three conditions, accepts when all of them hold, and looks at nothing more <sup>[Lean](../../lean/Fips204/Statement/Claims.lean "Checks, Canonical")</sup>.

1. **Norm bound.** $`\lVert\mathbf{z}\rVert_\infty \lt \gamma_1 - \beta = 524{,}092`$.
2. **Hint count.** $`\mathbf{h}`$ is validly encoded and has at most $`\omega = 55`$ ones.
3. **Challenge hash.** $`\tilde{c} = H(\mu \Vert \mathsf{UseHint}(\mathbf{h}, \mathbf{A}\mathbf{z} - c2^{13}\mathbf{t}_1))`$.

$`\mathsf{UseHint}`$ reads off the cell of each coefficient and, for a hint bit of 1, steps to the adjacent cell on the nearer side.

How a coordinator can assemble a signature follows from the same conditions. From $`\mathbf{w}_1`$, the challenge and a summed $`\mathbf{z}`$, the coordinator computes $`\mathbf{v} = \mathbf{A}\mathbf{z} - c2^{13}\mathbf{t}_1`$ using public values and sets a hint bit for each coefficient of $`\mathbf{v}`$ that has left the cell indicated by $`\mathbf{w}_1`$. Each of these bits undoes a move into the nearer half of either neighbouring cell. If no coefficient has gone any farther, and the norm and hint-count conditions are satisfied, the result is a valid signature <sup>[Lean](../../lean/Fips204/Statement/Interface.lean "AssembleSucceeds, AssembleSound")</sup>. [This final step](../../specs/mldsa-interface.md) uses no secret.

The freedom that the verifier leaves is its *slack*, and published signers such as [Mithril](https://eprint.iacr.org/2026/013) make good use of it. The five items below lie outside what the verifier can see, and a design may change any of them. The [classification of assumptions](assumptions.md) records what each change demands of the proof.

- **Key distribution.** The verifier accepts every $`\mathbf{t}_1`$ as a key. Under a [blank](../../specs/definitions.md#blank-keys) one anyone signs, so lists refuse it. Secrets can be drawn from a Gaussian, made wider in one half of the key than in the other, or built as a sum of pieces.
- **Nonce distribution.** A Gaussian nonce is allowed, as is a second part $`\mathbf{y}'`$ of the nonce, with $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$.
- **Tests.** A test qualifies if it hides the key. A design can even drop the test altogether if it accounts for the leakage that results.
- **Rounding.** $`\mathbf{w}_1`$ may be any cells within reach of the hint, which leaves a coefficient near a boundary free to round in either direction.
- **Expansion from seeds.** FIPS 204 uses SHAKE to expand the key and the nonce from short seeds, and a signature carries no trace of this.

## Noise budgets

Most designs set $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{y}'`$ in order to [mask both halves of the key](../test-hidden/open-commitment.md), and each signature then involves two responses, $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ and $`\mathbf{z}' = \mathbf{y}' + c\mathbf{s}_2`$. Both are modelled as Gaussians with standard deviations $`\sigma`$ and $`\sigma'`$. This is a fair model, as Gaussian pieces add up to a Gaussian. The verifier bounds each of them. These two bounds are the noise budgets, and the norm check is the source of the first.

The second response is not part of the signature. It can nonetheless be computed, as $`\mathbf{A}\mathbf{z} - c\mathbf{t} = \mathbf{A}\mathbf{y} - c\mathbf{s}_2 = \mathbf{w} - \mathbf{z}'`$. Once $`\mathbf{w}`$ is opened, $`\mathbf{z}'`$ is therefore known. In a design without $`\mathbf{y}'`$, the known value would be $`c\mathbf{s}_2`$ itself <sup>[measured](../../code/calc/security/attacks-signer-leaks.py)</sup>. The verifier now recomputes $`\mathbf{w} - \mathbf{z}' + c\mathbf{t}_0`$. The difference between this value and $`\mathbf{w}`$ has to be absorbed by the hints, which makes the hint limit the source of the second budget.

For a coefficient placed uniformly at random in its cell, an offset of $`e`$ carries it across a boundary with probability $`\lvert e\rvert/2\gamma_2`$. Every coefficient of $`c\mathbf{t}_0`$ is the sum of 49 terms, each uniformly distributed over $`2^{13}`$ values, for a standard deviation of 16,554. Variances add, and a Gaussian has mean absolute value $`\sqrt{2/\pi}`$ times its standard deviation. This puts the expected number of hints at

```math
1536 \cdot \sqrt{2/\pi} \cdot \frac{\sqrt{\sigma'^2 + 16554^2}}{2\gamma_2}
```

At $`\sigma' = 0`$ the expectation is 38.7, and it climbs to the limit of 55 near $`\sigma' = 2^{14}`$. (The stock signer sets slightly fewer hints, because its second check keeps values clear of the boundaries.) Figure 2 plots the probability that each check passes as the noise grows.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/methods-budgets-dark.svg">
  <img src="../../figures/methods-budgets.svg" width="640" alt="Pass chance of the verifier's tests against the standard deviation of a Gaussian response.">
</picture>

Figure 2: probability that each of the verifier's checks passes, as a function of the standard deviation of a Gaussian response. The hint count tolerates an order of magnitude less noise than the norm bound does. The bar on the left marks the Euclidean length of the shift from each half of the key, the quantity that a Gaussian test compares with $`\sigma`$. ML-DSA-65 with uniform $`\mathbf{t}_0`$ and $`\mathbf{w}`$. Lines show the formulas, and each dot is 6,000 simulated attempts <sup>[computed](../../code/calc/methods/budgets.py)</sup>.

This leaves room for $`\sigma`$ near $`2^{17}`$, about 131,000, and for $`\sigma'`$ near $`10^4`$, with each check losing fewer than one attempt in ten. Whether that much noise hides a key is decided by the rejection test. A Gaussian rejection test ([Lyubashevsky, 2012](https://eprint.iacr.org/2011/537)) thins out the shifted distribution until its centre is back at zero. For a shift of Euclidean length $`\alpha`$, measured in standard deviations, an attempt passes with probability about $`e^{-\kappa\alpha}`$. The constant $`\kappa`$ governs how far into the tail the test cuts and, through that, its statistical error: $`\kappa`$ is 9 for an error of $`2^{-63}`$ per attempt, and 13 for $`2^{-127}`$ <sup>[computed](../../code/calc/methods/budgets.py)</sup>.

A key from ML-DSA key generation shifts the two responses by about 650 and 710, or 0.005 and 0.07 in these units. Both figures are typical lengths <sup>[computed](../../code/calc/methods/budgets.py)</sup>. Under a bound that holds for all challenges, the combined shift is 0.11, averaged over keys. On these figures, a joint test of both responses passes between one time in two ($`\kappa = 9`$, typical shift) and one time in four ($`\kappa = 13`$, the bound) <sup>[computed](../../code/calc/methods/budgets.py)</sup>, which is barely adequate.

The second budget is the one that binds, and all parties that contribute noise share it. Several designs stretch it. Before the challenge, they [try public offsets](../test-hidden/open-commitment.md) of the commitment and go with the one farthest from the boundaries. Three consequences of the narrow second budget recur in this note. First, designs tend to narrow $`\mathbf{s}_2`$ and widen $`\mathbf{s}_1`$, shortening the shift on the side where noise is scarce. Second, [local rejection](../walls/local-nonces.md) works for only a handful of parties in [Rime](../test-split/rime.md) and Mithril when all but one may be corrupt. In a Gaussian model, a proof by [key-independent simulation](../../terms.md#key-independent-simulation) for $`2^{64}`$ signatures holds it to about a dozen parties ([at least 66 attempts at 9 signers and 1,500 at 13](../walls/local-nonces.md#gaussian-pieces)), as each party then gets a narrower share of the noise. Third, [keys that omit rejection](../test-skipped/short-lived-keys.md) must be retired early, since each response has little noise to hide it.

## Leakage and nonlinear steps

Members of a group exchange values that a solo signer keeps to itself. Four leaks that a design must block appear in the table. The first two surrender the key immediately. The latter two grow over many signatures, and a design must stop them or else limit how many signatures are made.

| If the adversary sees | then |
|-|-|
| $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ in full, and $`\mathbf{z}`$ | $`\mathbf{A}\mathbf{z} - \mathbf{w} = c\mathbf{A}\mathbf{s}_1`$, and one signature gives $`\mathbf{s}_1`$ <sup>[measured](../../code/calc/security/attacks-signer-leaks.py)</sup> |
| two responses on one nonce | their difference is $`(c - c')\mathbf{s}_1`$, as in Schnorr <sup>[measured](../../code/calc/security/attacks-signer-leaks.py)</sup> |
| responses of rejected attempts | a coefficient past the box gives an inequality on $`\mathbf{s}_1`$, and these add up: one fit on $`2^{18.6}`$ rejected attempts gave the key, and one on $`2^{17.4}`$ did not <sup>[measured](../../code/calc/security/attacks-signer-leaks.py)</sup> |
| a party's untested partial responses | each is a noisy linear equation in the key <sup>[measured](../../code/experiments/leak-demo/README.md)</sup> |

Most groups also let out something that a solo signer never does: the commitment and challenge of each rejected attempt. A proof must show that no information on the key can be drawn from them ([Damgård et al., 2021](https://eprint.iacr.org/2020/1110)).

Every step of the Schnorr signer is either linear in the secrets or public, and that is what makes FROST work. The table below sorts the steps of ML-DSA by the same rule, and its four bold rows mark the obstacles.

| Step | Kind |
|-|-|
| **draw a short key and short nonces** | pieces must be short, or sampling needs joint work |
| $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ | linear |
| **take the high bits** $`\mathbf{w}_1`$ | nonlinear on a secret, unless $`\mathbf{w}`$ may open |
| **hash to** $`\tilde{c}`$, $`c`$ | public once $`\mathbf{w}_1`$ is |
| $`\mathbf{z} = \mathbf{y} + c\mathbf{s}_1`$ | linear |
| **run the tests** | nonlinear on the joint secret, before anything is released |
| hint and encoding | public once $`\mathbf{z}`$ is |

- A Shamir share is not short. Being uniform modulo $`q`$, it makes each partial response a large vector, and one share gives no clue to the shift that a test must examine.
- Rounding is not linear, for the high bits of a sum differ from the sum of the high bits.
- The outcome of rejection turns on the joint nonce and the whole key, and no party holds these.
- The challenge comes from a hash. The fourth obstacle is one of timing: the parties computing the response must know the final $`\mathbf{w}_1`$, and that usually [costs a round](../walls/rounds.md).

Thanks to the second nonce $`\mathbf{y}'`$, $`\mathbf{w}`$ can be opened and then rounded by anybody. The one secret still to handle is a bit that says whether this response may be released. Each design we cover deals with the test behind that bit in one of four ways. It skips the test; it runs it [locally](../../terms.md#local-test), each signer testing the partial response it contributed; or it runs it in secret or in public.

## Related work

[Barthe et al., 2018](https://eprint.iacr.org/2018/381) make a related observation about rejection: an assumption under which the commitment of a rejected attempt may be opened. The authors of [Trilithium](https://eprint.iacr.org/2025/675) credit that work with it. The nonlinearity of rounding also surfaces in [Pellet-Mary and Seck, 2026](https://eprint.iacr.org/2026/895), where it takes the form of the carry term of high bits. [TALUS, 2026](https://arxiv.org/abs/2603.22109v5) states the claim about rounding formally, for noise-free linear maps.

## Further material

- [The interface](../../specs/mldsa-interface.md): the public steps leading from a joint response to a signature.
- [FIPS 204 in Lean](../../lean/Fips204/Statement/Algorithms.lean) and the [Rust crate](../../code/common/mldsa), which most constructions build on (background: [formal methods](../methods/formal-methods.md)).
- [Definitions](definitions.md): what counts as a forgery when there are many parties. [The proof skeleton](proof-recipe.md): the role of the three checks in the proofs.
