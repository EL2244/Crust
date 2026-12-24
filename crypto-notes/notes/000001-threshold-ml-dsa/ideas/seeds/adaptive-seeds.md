# Adaptive security of the split lattice seed

We sketch two ways to argue that the split seed of [seeds from one key](seeds-from-one-key.md) remains secret when the adversary picks whom to corrupt while the run is in progress, and compare what they lose. The construction from that page is taken as known. [Adaptive corruption across designs](../../security/adaptive.md) situates the result among the other designs.

## Setting

The split seed starts from a noisy lattice PRF whose key is shared among $`N`$ parties with a polynomial, Shamir-style. Each party has a public evaluation point, and its share is the key's value at that point. On a public input $`x`$ (a *label*), a party responds with the inner product of $`H(x)`$ and its share, plus noise. The party derives this noise from a secret seed, its place and the label, with no fresh randomness. With fresh noise, the mean of repeated answers on a label removes the noise and gives the key ([exploration](../../code/calc/variants/adaptive_dprf_inputs.py)). Labels are attached to views, 128 views to a label in the module form below. Both the view's value and the seed derived from it are to be kept secret.

For this PRF the standard proof is *static*, with the set of corrupt parties fixed before the game. An *adaptive* adversary picks its corruptions as the game goes on, after seeing answers, and against it the static proof no longer goes through. The two arguments below are sketches. Each loses some bits of security in the reduction, and a larger key wins them back.

- The spare-coordinates argument adds a few coordinates to the key, and its reduction makes no guess about the corrupt set. It loses about 38 bits for any group size and enlarges the noise and the modulus.
- In the sandwich-guess argument the reduction keeps guessing, but it guesses a set lying between the corrupt set and a larger one, so that many guesses are correct. For one committee of a few dozen parties the key grows less.

In both the key is in *module form*, a vector of polynomials over ML-DSA's ring. The split seed of [seeds from one key](seeds-from-one-key.md) uses the cheaper *ring form* for its key, a form neither argument treats. [Limitations](#limitations) discusses the consequences.

## Where the static proof fails

The static reduction embeds its module-LWE secret in polynomials vanishing at the corrupt parties' evaluation points. The shares of those parties are then independent of the secret, so the reduction knows them and can release them upon corruption. This works only if the corrupt points are known from the start. An adaptive adversary can gather answers from every party first and corrupt afterwards, by which point the reduction has committed to all the shares.

A straightforward fix guesses which $`f`$ of the $`N`$ parties are corrupt, which costs a factor $`\binom{N}{f}`$ in the bound. With $`N = 3f + 1`$, 25 parties lose 20 bits this way and 100 parties lose 88. A key passed from one committee to the next incurs a fresh guess for every committee.

## Spare coordinates

Here the reduction knows all the shares and answers every corruption with the true share. The hard problem is planted in the hashing of labels instead.

The key $`\mathbf{K}`$ is a vector of sharing polynomials over the ring modulo $`Q`$, the PRF's prime. In addition to its main part $`\mathbf{K}_1`$, it has about 13 *spare coordinates* $`\mathbf{K}_2`$. Every hashed label $`H(x)`$ splits in the same way into $`(\mathbf{a}, \mathbf{a}')`$.

The reduction alters the way labels are hashed. Module-LWE makes this indistinguishable from setting $`\mathbf{a}' = \mathbf{B}^\top\mathbf{a} + \mathbf{e}`$. The hidden matrix $`\mathbf{B}`$ is the same for all labels, and a short $`\mathbf{e}`$ is drawn afresh for each label. For a label hashed this way the answer is a sum of two terms:

```math
\langle H(x), \mathbf{K}\rangle = \langle \mathbf{a}, \mathbf{K}_1 + \mathbf{B}\mathbf{K}_2\rangle + \langle\mathbf{e}, \mathbf{K}_2\rangle .
```

A label of this kind is *lossy*. Every label is made lossy except the *target*, the label of the view under attack, and the proof goes through three steps.

1. In the first term, $`\mathbf{K}_1 + \mathbf{B}\mathbf{K}_2`$ behaves like a smaller key. With $`\mathbf{K}_1`$ uniform, this sum is independent of $`\mathbf{K}_2`$, and it can be given to the adversary at no loss.
2. The second term involves $`\mathbf{K}_2`$ only via the short $`\mathbf{e}`$ and is masked by noise. Suppose $`\mathbf{K}_2`$ is shifted by a short vector times a polynomial vanishing at every point the adversary knows. This shift does not alter the shares in the adversary's hands, and it moves each answer by an amount the noise hides. Across all the lossy labels, $`\mathbf{K}_2`$ is determined only up to a Gaussian cloud of such shifts.
3. The target label, not made lossy, is uniform. Its answer is the inner product of the cloud with a uniform vector modulo $`Q`$, and this is uniform if the cloud is wider than about $`Q^{1/13}`$. That requirement dictates the number of spare coordinates. Over 13 coordinates a cloud of width $`w`$ has about $`w^{13}`$ points, which at $`w \approx Q^{1/13}`$ is about the number of possible values.

Steps 2 and 3 hold one final transcript fixed and weigh the keys and noise that could have generated it. It therefore makes no difference when the adversary picked its parties or why.

The reduction guesses only which of the $`L`$ labels is the target. With 128 views sharing each label, $`2^{40}`$ views need $`L = 2^{33}`$ labels. The reduction uses one module-LWE step for each spare coordinate. It loses a factor of about $`13L`$, which is 37 bits, for predicting a view's value, and twice this factor, 38 bits, for the secrecy of its seed, for any $`N`$.

This route costs noise. Every lossy label adds a further noisy sample of $`\mathbf{K}_2`$, and $`L`$ samples shrink the cloud by $`\sqrt{L}`$. The noise must then grow by that factor times the width the cloud requires, and the modulus grows with it. Neither votes nor the split seed's rows change size. The split seed's verification key and window proof, described in [seeds from one key](seeds-from-one-key.md), do grow.

We expect the same argument to cover adversarially chosen labels, with a larger loss and wider noise. It should also extend to a single key that persists through a bounded number of epochs via an ideal resharing modelled as a trusted step. That setting requires both that no epoch ever exposes more than $`T - 1`$ shares (copies, backups, listed keys and noise seeds included) and that no share answers a label from a different epoch. In addition, each share gets a fresh noise seed that is erased together with the share. A seed that is retained across epochs and then read removes the noise from later answers, leaving exact equations from which the key can be recovered.

## Sandwich guess

In a chain with $`N = 3f + 1`$ and $`T = 2f + 1`$, the corrupt set $`C`$ has at most $`f`$ parties, and knowledge of at most $`2f`$ evaluation points leaves a view secret. The known points belong to $`C`$ and to the honest parties that have already voted on the view. The larger set of all these parties is $`J`$.

The static proof goes through for any set $`D`$ with $`C \subseteq D \subseteq J`$. The reduction loses nothing by also knowing the shares of parties whose answers are public anyway. A good guess is then any set between $`C`$ and $`J`$, and $`C`$ is only one such set.

There is one right answer when guessing $`C`$, and many when guessing $`D`$. At $`N = 25`$, where $`C`$ holds 8 parties and $`J`$ holds 16, 70 sets of 12 parties lie between them, and a random set of 12 hits one of them with probability about $`2^{-16}`$. A random set of 8 matches $`C`$ with probability about $`2^{-20}`$. More generally, the *sandwich guess* of a set $`D`$ of about $`3f/2`$ parties succeeds with probability near $`2^{-2f}`$, while guessing $`C`$ itself succeeds with probability $`2^{-2.75f}`$.

One step has to be argued separately. In the game that ends the proof, the parties in $`D`$ keep answering with their shares and the others do not. From this an unbounded adversary could read off which set was guessed, and steer the run until its queries are consistent with the guess. The idea is to count the consistent queries as well, and to let module-LWE keep that count from growing across the games, at the cost of a further factor.

Nothing in the scheme changes. A larger lattice rank makes up for the loss, and in a window proof larger salts and hashes would.

The sandwich guess works for the [committee-checked split seed](checked-seeds.md) too. In that variant, every key share is re-shared with a degree-<i>f</i> polynomial. A party holds one evaluation of every such polynomial, and these evaluations are its *column*. Columns are sampled lazily: the reduction draws a party's column only when that party is corrupted.

## Cost comparison

Every lost bit is recovered through a larger key. The key grows until the block size that lattice reduction would need offsets the bit, taking ML-DSA-65 as the reference point. Here is what each of the three approaches to adaptive corruption loses:

- guessing the corrupt set: $`\log_2\binom{N}{f}`$ bits, which is 20 with 25 parties and 88 with 100;
- the sandwich guess: about $`2f`$ bits;
- spare coordinates: 38 bits at $`2^{40}`$ views for any group size, plus wider noise and a larger modulus.

In the steps of the static proof and in the count of consistent queries, each of the guessing approaches loses a few more bits.

With a single committee of a few dozen parties, the sandwich guess loses fewer bits and leaves the noise and modulus unchanged, which results in the smaller key. For very large groups, the outcome of the comparison hinges on unproved norm bounds. Spare coordinates work well for very large groups, and they are preferable both for adversarially chosen labels against quantum queries and for keys that outlive their committee.

## Limitations

- Each argument handles keys that are vectors over ML-DSA's ring, with ideal key generation. Both assume rung 3 of [the ranking of assumptions](../ground/assumptions.md), MLWE at distributions or sizes other than ML-DSA-65's. Neither applies to the ring form of the split seed. A view needs far more products in module form than in ring form.
- We do not know whether a verification key in module form binds its share, in the sense of determining it uniquely. If the rows and tokens that the parties publish are not bound in this way, one corrupt party can get nodes to accept a different value. In [an exploration under all rules](../../code/calc/variants/adaptive_dprf_inputs.py) over seven parties with $`T = 5`$, ideal signatures and broadcast, one cheater picks the value in the plain form and, without a proof, picks the seed by sending a late row.
- Under spare coordinates the number of labels has a bound fixed in advance. This gives the adaptive claim a horizon that the static claim does not have, and honest parties must stop at the bound. If the adversary chooses the labels, the protocol does not count them anywhere, so the claim does not reach past the bound. That argument also needs a noise sampler that is close to the Gaussian at every point up to its cut, in relative terms. A sampler with only a small statistical distance, such as a table of fixed precision, does not meet this.
- Against quantum oracle queries, the argument gives only that a view's value cannot be predicted, and only in the case where votes are not checked by a digest of their tokens. That leaves out the split seed, whose rows hold such digests.
- For the committee-checked form the argument is a classical one. It uses signed links that the reduction can open when a party is corrupted, plus more projections in the check. The term for the links, liveness and the delivery of windows are open.
- Whether the arguments cover the split seed's window proofs is open. So is the case, under spare coordinates, of a party that derives the seed of its noise from its share.

## Related work

[Libert, Stehlé and Titiu 2018](https://eprint.iacr.org/2018/927) devised the spare-coordinate approach, and their version needs short shares of an integer sharing. The split of key and label is adapted from [Abdalla et al. 2020](https://eprint.iacr.org/2020/788), where the spare part is short. In our case the shares stay uniform Shamir shares, so key generation needs no range proof. In the group setting, [Das and Ren 2023](https://eprint.iacr.org/2023/1553) add a spare key polynomial, the analogue of spare coordinates for groups, and use correlated programming of two hashes (section 3.2). [Brakerski and Döttling 2020](https://eprint.iacr.org/2020/119) proved that lossy labels leave entropy in an unbounded secret. [Zhang et al. 2026](https://eprint.iacr.org/2026/1627) report adaptive threshold decryption with two related tools: noise flooding at a polynomial modulus, and a leftover hash lemma for noisy linear leakage.
