# A widened latent for Glaze

What follows gives [Glaze](glaze.md) a nonce that is slightly wider along the directions of the key shift, offset by a quadratic term in the score. When a signer tests its own response, as the signers of Rime do, the change cuts just under a tenth from the exponent behind the number of attempts. Glaze's joint test divides that gain by the number of signers $`T`$, and the level goes down by about $`0.086/T`$ (0.51% for seventeen signers). We also give a sketch of why a widening that varies with the key is of no use under Glaze's key check. Glaze without the widening remains the better choice.

## Widening the nonce

Each signer draws a nonce. When the challenge comes in, the signer shifts the nonce by the challenge times its secret. The rejection test trims the tail of the result, so that nothing about the secret can be read from the response. An attempt pairs one nonce with one challenge.

A nonce made slightly wider along the directions of the shift gets a heavier tail right where the test rejects, and fewer attempts fail. Rime, in which signers test their responses individually, has a variant along these lines, the [nonce shaped by the share](../test-split/rime-shorter.md#further-optimisations), or shaped Rime for short. There the shaping takes almost a tenth off the exponent on which the number of attempts depends.

Glaze puts all signers through one joint test. It derives the nonce from a random vector, the latent, and to widen the nonce is to widen the latent. The same construction applies, but the gain is divided by $`T`$, for the signers share the tail of one test while each of them pays to widen its nonce.

## Glaze's rejection test

- Each signer's nonce is built from a latent $`\mathbf{g}`$ of 257 standard normal values, drawn by that signer.
- The signer's score is an inner product of $`\mathbf{g}`$ with a vector $`\mathbf{k}`$ that contains the signer's secret. The length of $`\mathbf{k}`$ would vary with the key, were it not for its last entry, the pad, which lifts that length to a public bound $`B`$ so that the score's distribution is the same for all keys.
- A coin that the signers draw together rotates the latent and forces its length, the radius, into a thin shell.
- An attempt is accepted if the sum of the signers' scores and a secret exponential term exceeds a threshold $`\Lambda`$, the level. The number of attempts scales as $`e^\Lambda`$, so the level is the exponent of the cost.

How far the upper tail of the score extends determines how low the level may go. Glaze gives its parameters as a table, one row for each format and group size.

## Quadratic tilting

When a coordinate $`g`$ of the latent is accepted with weight $`e^{-kg}`$, its mean moves to $`-k`$ and its shape is preserved. Under the weight $`e^{-kg - tg^2/2}`$ the mean goes to $`-k/(1 + t)`$, and on top of that the variance drops to $`1/(1 + t)`$.

The nonce is therefore made to read the latent with a factor $`1 + t`$ too large, and a quadratic term in the score compensates for the excess. Written out, the widened score $`\hat\theta`$ is

```math
\hat\theta = -\langle\mathbf{k}, \mathbf{g}\rangle - \tfrac{t}{2}\lVert\mathbf{g}\rVert^2 + C_t, \qquad \lVert\mathbf{k}\rVert = B .
```

in which $`C_t`$ is a constant giving the weight $`e^{\hat\theta}`$ a mean of one.

- Prior to the test, the nonce is wider along the multiples of the signer's secret by a fraction close to $`t`$. The widening $`t`$ is about one part in a thousand.
- After the test the narrowing undoes the widening, and the response is centred with its original covariance.
- The quadratic term cuts off the upper tail of the score, so the level may be lower.

This costs Glaze almost nothing. The squared length $`\lVert\mathbf{g}\rVert^2`$ is the squared radius, already part of the proof of a score. The widened score $`\hat\theta`$ depends only on an inner product and a length, as the unwidened score did, so the pad still keeps its distribution independent of the key and the joint coin still forces both. A build changes the key check, a few constants and one product in the proof of a score, and shortens its blocks to fit the lower level. [The proof](../../proofs/glaze-shaped.md#what-changes-in-the-protocol) lists these changes with their tests and carries Glaze's theorem to twelve rows.

The quantity squared must be the same radius that appears in the product. A cheater who may square another value, one whose range has not been proved, can claim any score, and the test loses its soundness.

## Gain under a joint test

Soundness must hold nine or so standard deviations into the tail of the quantity that a test reads. In Rime the test is applied signer by signer, so each score is read nine deviations out, a depth at which a heavier tail helps markedly. In Glaze the nine deviations are taken on the sum of $`T`$ scores, putting each score a mere $`9/\sqrt{T}`$ deviations out, where the normal shape is already all but optimal. The level drops by the fraction $`z^2/1028T \approx 0.086/T`$, with $`z`$ about 9.4 to 9.5. The argument is a Chernoff bound.

The probability that the summed scores go beyond the level is bounded by way of a moment $`\mathbb{E}e^{s\hat\theta}`$ of the widened score, with the order $`s`$ picked so that the bound is as tight as it can be. At the optimal $`s`$, the sum of scores sits $`z = sB\sqrt{T}`$ deviations out, and one signer's score sits $`sB = z/\sqrt{T}`$ out.

Consider one signer. To first order, a widening $`t`$ raises the logarithm of that signer's moment by $`257s^2t^2/4`$, where 257 is the length of the latent, and lowers it by $`s^3tB^2/2`$. The optimum is at $`t = sB^2/257`$, where the signer gains $`(sB)^4/1028`$. Summed over the signers, the gain is

```math
T\,\frac{(z/\sqrt{T})^4}{1028} = \frac{z^4}{1028\,T} .
```

This is subtracted from $`s\Lambda`$, which is about $`z^2`$, giving the fraction above. The table gives the fall [computed](../../code/calc/variants/glaze_shaped_share.py) without the first-order step:

| Signers | Fall in the level |
|-|-|
| one | 8.1% (8.6% to first order), near the 8 to 10% of shaped Rime on ML-DSA-65 |
| thirteen | 0.66% |
| seventeen | 0.51% |

Cheaters make the gain larger: on the 18 rows of [the proof's tables](../../proofs/glaze-shaped.md#theorem), with $`T - 1`$ cheaters, the fall is [1.5 to 3.2 times](../../code/calc/variants/glaze_shaped_share.py) the fall with $`T`$ honest signers. A cheater is free to pick its radius inside its shell. Out in the tail that fixes the level, a longer radius wins in the inner product and loses in the square by nearly equal amounts, so under the widened score a cheater gets less out of this choice.

## Key-dependent widening

Part of Glaze's exponent is due to [the pad](glaze.md#limitations), and a natural thought is to convert the pad into widening. The secret is built from polynomials modulo $`X^{256} + 1`$. A polynomial takes a value at each root of $`X^{256} + 1`$, and a secret's size varies across roots. Two direct attempts present themselves:

- a widening that varies from root to root with the secret's size there, which is what shaped Rime does;
- a larger widening on the pad's coordinate than on the others.

Either one betrays the key. The distribution of a quadratic score pins down its widenings and, with each widening, the length of the part of $`\mathbf{k}`$ it acts on. Keeping the score free of the key would take a pad and a cap for each value of $`t`$. Splitting saves no pad: two caps together are at least as large as a single cap, because means add and deviations are subadditive.

The obstacle holds across one class: nonces with real values, and proofs in which a secret enters only through the key check (the condition key generation imposes on a secret). In this class a nonce is a centre, whose distribution is fixed before the challenge, plus an independent normal term for smoothing, and the signers' scores are independent given the challenge. It constrains the worst allowed challenge or, when conjugates are equally likely, the mean over challenges. Whether they are equally likely under Glaze's pick among 64 challenges is unresolved. The argument follows in outline, in three steps.

1. Consider a score whose distribution does not change across the secrets that pass the key check. Jensen's inequality shows that it is spread at least as widely as the true log-ratio of the worst such secret.
2. Among the worst secrets there is a flat one, whose polynomials are constants. Its size does not vary between roots, and on most rows no challenge makes it need a pad.
3. The maps $`X \mapsto X^k`$ with $`k`$ odd fix a flat secret and permute the roots, and they send an allowed challenge to its conjugates, which are allowed too. A nonce is drawn before its challenge, so what a shape favouring some roots gains on the original challenge it loses on a conjugate. After averaging, all roots share one $`t`$.

Applied to Glaze's key check, the argument makes one uniform widening the best Gaussian nonce as far as the moments of honest scores go, setting aside the pad's single coordinate, on the [13 of the 18 rows](../../code/calc/variants/glaze_shaped_share.py) where a flat secret needs no pad. The bound leaves [up to 1.9%](../../code/calc/variants/glaze_shaped_share.py) of the level open on the other five rows. It speaks only to the moments of honest scores and is silent on what cheaters gain under other shapes.

We examined three attempts to evade the argument:

- **Non-Gaussian nonces.** Hölder's inequality limits what any distribution of the nonce can add. [Sampled](../../code/calc/variants/glaze_shaped_share.py) over all 18 rows, for a flat secret and without the filter on challenges, it admits at most a further 0.004% of the level.
- **A key check with separate caps** on the mean and on the spread of the secret's sizes at the roots. A flat secret that needs no pad fails such a check, so the bound is out of play, and normal shapes may then gain more than the uniform widening. Where this approach leads is an open question.
- **A common multiplier.** Each nonce includes its signer's secret multiplied by one common random polynomial. The scores are then no longer independent, so the argument does not reach this construction, under which the group would gain [up to about 8%](../../code/calc/variants/glaze_shaped_share.py) of the level of honest scores. On the other hand, the multiplier must be jointly secret, and it entails 256 secret products in each attempt.

## Comparison with Glaze

On its own the widening gains little over unmodified [Glaze](glaze.md) and brings new limits. Its use is as one of the savings that [the joined form](glaze-joined.md) combines.

- The gain is a small fraction of the level and an even smaller one in bytes, since proofs make up most of the traffic and do not shrink.
- Glaze's exponential growth is unchanged, so at 17 of 25 the widened form sends more than both unaided Moulin and [the joined form](glaze-joined.md) of Glaze.<sup>computed: [the centred row](../../code/calc/variants/glaze_centred_costs.py), [the fall in attempts](../../code/calc/variants/glaze_shaped_share.py), [unaided Moulin](../../code/calc/moulin/costs.py)</sup> With a lasting engine key, [Glaze on a menu](glaze-menu.md) keeps the widening under a proof that covers $`2^{44}`$ attempts by each party and reaches ML-DSA-65's estimated level for one run of key generation and one set-up.<sup>[proof](../../proofs/glaze-menu.md#9-the-join), under the menu's premises</sup>
- The nonces depend on the key. In Glaze, a nonce taken in isolation reveals nothing. Here, enough nonces leaked from unanswered attempts reveal the direction of the secret at each root. The widening is unavailable to variants that audit or excuse cheaters by opening nonces.
- The form is settled at key generation. A key must be made for the widened form, and a Glaze key cannot be converted to it later.

## Related work

The widened nonce comes from our study of [the gap to the lower bound](../../proofs/lower-bounds/reject-gap.md#1-a-piece-shaped-along-the-key-part), in which a piece is shaped along the key. Shaped Rime applies the same device under local tests. In [MuSig-L](../../references.md#musig-l) (section 3.2), rejection is from a source that is wider than its target by a ring element. In that scheme the element is independent of the key and is a cost. [G+G](../../references.md#gg23) (Figure 3) narrows a nonce along the key without any rejection. In importance sampling, tilting a normal vector by a quadratic form is a classical technique [[Glasserman, Heidelberger, Shahabuddin 1999, section 2](https://www.informs-sim.org/wsc99papers/049.PDF)]. [Devevey et al.](../../references.md#dfps22) (section 3.1) bound exact rejection by averaging sources over spheres.
