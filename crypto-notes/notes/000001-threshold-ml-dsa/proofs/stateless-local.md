# A lower bound for nonces local to groups

The lower bound proved in this file concerns the variance of the rejection score. It covers every signer whose nonce is a sum of parts, each part computed in the clear by a fixed set of knowers, and that applies one rejection test to the summed score. [The index of lower bounds](lower-bounds/README.md) lists it, and it limits [the stateless signer on local nonces](../ideas/test-hidden/stateless-local.md). The attempt counts further down apply [the bound on checked inputs](lower-bounds/reject-checked.md) with the constants stated there. Four terms are used.

- The *shift* of a part, $`c\,\mathbf{x}_j`$, is the challenge multiplied by that part's share of the key; the part's nonce must mask it.
- The *score* of a part is the logarithm of the Gaussian weight at nonce plus shift divided by the weight at the nonce, both for the part's own covariance.
- $`\Sigma_0`$ is a reference covariance for the nonce. A part whose covariance is $`\rho_j\Sigma_0`$ holds the share $`\rho_j`$ of it. The shares sum to at most 1, which caps the covariance of the summed nonce at $`\Sigma_0`$.
- An *attempt* is one nonce meeting one challenge.

## 1. A bound for local nonces

Let the nonce be a **sum of independent parts**, where part $`j`$ has the covariance $`\rho_j\Sigma_0`$ with $`\sum_j\rho_j \le 1`$, is **computed in the clear by a fixed set of knowers**, and masks the shift $`c\,\mathbf{x}_j`$, where these knowers hold $`\mathbf{x}_j`$ and the $`\mathbf{x}_j`$ sum to the key. Let **the test read the sum of the scores**.

**Proposition.** If the signer goes on beside any $`f`$ silent parties of $`N = 3f + 1`$, and each set of $`f`$ parties lacks a part of the key whose shift has mean square $`b_0^2`$ in the norm of $`\Sigma_0`$, then the summed score has mean variance at least $`\big(b_0\binom{N}{f}/\binom{2f}{f}\big)^2`$.<sup>proof</sup> *Proof.* A part needs $`f + 1`$ knowers, so it is hidden from at most $`\binom{2f}{f}`$ sets. Let $`e_j^2`$ be the mean square of $`c\,\mathbf{x}_j`$ in the norm of $`\Sigma_0`$. The score of part $`j`$ has mean variance $`e_j^2/\rho_j`$, and these add, since the parts are independent. For each set $`U`$ the sum of the hidden shifts has mean square $`b_0^2`$ or more, so the $`e_j`$ of its hidden parts sum to $`b_0`$ or more. Add this over all $`U`$, and use $`\sum_j e_j^2/\rho_j \ge (\sum_j e_j)^2`$. ∎

For 7, 10, 13, 16, 19, 22 and 25 parties, the ratio $`\binom{N}{f}/\binom{2f}{f}`$ is 3.5, 6.0, 10.2, 17.3, 29.4, 49.7 and 84.0 respectively.<sup>[computed](../code/calc/bounds/local-groups.py)</sup> Setting $`T`$ to this ratio in [the bound on checked inputs](lower-bounds/reject-checked.md), whose constants are not restated for overlapping groups, leads to 1.7, 2.6, 5.0, 16, 110, 3,100 and $`9 \cdot 10^5`$ attempts for the same numbers of parties.<sup>[estimated](../code/calc/bounds/local-groups.py)</sup> Of the hidden shifts, the proof uses nothing except that their lengths add, so the ratio is reached only when those shifts are parallel; shifts that are independent spread the summed score more widely.

A signer that gives each group of $`f + 1`$ knowers its own hard part of the key does worse than the bound. The number of groups then replaces the ratio. On the best coverings in [the La Jolla tables](../references.md#ljcr), with 5, 10, 18, 34 and 72 groups, the same reading gives 2.2, 4.9, 18, 240 and $`10^5`$ attempts at 7, 10, 13, 16 and 19 parties. Such a signer becomes impractical at fewer parties than the bound alone would force. Even at the lower bounds on the size of a covering, 31 groups at 16 parties and 51 at 19, the same reading gives 150 and 3,900 attempts.<sup>[estimated](../code/calc/bounds/local-groups.py)</sup>

## 2. Credit

In section 1 the ratio is [Schönheim's covering bound](../references.md#schonheim64) with its roundings dropped, in the form restated by [Micali and Sidney, 1995](../references.md#ms95) (Theorem 1) and applied here to lengths of shifts. The sizes of coverings and their lower bounds are taken from [the La Jolla tables](../references.md#ljcr). The same count is stated in [Lemma 1 of seeded Graupel](graupel-seeded.md#2-no-cheaper-seeded-noise).
