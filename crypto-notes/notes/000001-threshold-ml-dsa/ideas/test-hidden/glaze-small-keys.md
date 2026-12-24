# A small key for ramp sharing

We give a way to share a key made of short pieces for 17-of-25 signing, and for larger groups, with many fewer seeds at each party and without testing all signer sets in advance. The page extends [Rime on a ramp](../test-split/rime-wider.md) and [Pingo for helpers and larger groups](pingo-wider-check.md).

In a *ramp* scheme, a key is shared so that no set of $`f`$ parties learns anything about it and every set of $`T`$ parties can sign. A set whose size falls between the two may gain some information. On this page, $`T = 2f + 1`$ of the $`N = 3f + 1`$ parties sign, and up to $`f`$ of the parties are corrupt. Signing with 17 of 25 parties corresponds to $`f = 8`$.

## Key storage and key-generation tests in Pingo

In Pingo such a key is a sum of short pieces, and the holders of a piece derive it from a seed that they keep. A signing by 17 parties leaves eight out, and so a piece with nine holders always has at least one of them among the signers. Pingo's choice is to attach a piece to each set of nine parties. Every party lies in $`\binom{24}{8}`$ of these sets, close to 735,000, and stores as many seeds. When 21 of 31 parties sign, the count becomes $`\binom{30}{10}`$, about 30 million.

Signing brings a second cost. Part of a signer's share, multiplied by the challenge, appears in its response, and it is the rejection test's job to keep that part hidden. Some of the share needs no such protection. Before testing, a public combination of noisy estimates is subtracted. The estimates are held by triples of parties, as in [Rime on a ramp](../test-split/rime-wider.md#pair-and-triple-estimates). What is left over is the signer's *rest*, and the rest is the sole input to the test.

The test checks the rest against a bound. A rest that failed while the key was in service would, through the refusal, tell the corrupt parties something about the key. To avoid this, Pingo runs the test during key generation on the rest for every signer set that a party could join: about 735,000 tests, the same figure as before.

The construction here changes two things. The sets of nine give way to a short list of holder sets derived from a hash, and instead of testing every rest we prove [a tail bound](../../proofs/glaze-small-keys.md#2-the-tail-of-the-key-check). The result is the *small key*.

## A hashed list of holder sets

A list handed over by the corrupt parties could put one of them in every set. To prevent this, every party computes the list from a hash without relying on anyone else. Each set on the list has ten holders, one beyond the nine needed. Since any signing leaves out eight parties, every piece has at least two holders among the signers, and no piece hinges on any one signer.

Small groups get dealt seeds of their own in key generation. The seeds of triples give the noises of the estimates, and those of groups of five (four at 33 of 49) give the keys on which a prover deals its masks. Pingo hashes such values from the seeds of the pieces that a group holds in common. On a short list a group of honest parties may hold no piece that the corrupt parties lack. They would then know its noise and its keys, which open deals and pads. So no noise and no key of a group comes from the seeds of pieces.

A random list leaves each set of $`f`$ corrupt parties short of only a few pieces. Hiding the key is up to those pieces. Each piece is drawn wider than in Pingo to make that possible. The argument hands every estimate to the corrupt parties. Even so, the pieces they lack must add up to a value as wide as a hard key.

One inequality bounds this width. If the corrupt parties lack $`H`$ pieces, $`n_G`$ of which a triple $`G`$ holds, and if a piece has variance $`\gamma`$ and the noise in $`G`$'s estimate has variance $`\sigma_G^2`$, both measured in units of the variance of a hard key, then the sum of the missing pieces has a variance of at least

```math
\frac{H^2}{H/\gamma + \sum_G n_G^2/\sigma_G^2} .
```

For Gaussian pieces and noises this amounts to the Cauchy-Schwarz inequality. Conditioned on the estimates, the missing pieces have the precision matrix $`\Lambda = I/\gamma + \sum_G\mathbf{1}_G\mathbf{1}_G^\top/\sigma_G^2`$, where $`\mathbf{1}_G`$ marks the pieces that $`G`$ holds, and the variance of their sum is $`\mathbf{1}^\top\Lambda^{-1}\mathbf{1} \ge (\mathbf{1}^\top\mathbf{1})^2/\mathbf{1}^\top\Lambda\mathbf{1}`$. Without estimates, the expression equals $`H\gamma`$, which is simply the variance of the sum. A *good* list is one under which every set of $`f`$ corrupt parties leaves a variance of at least 1. For moderate group sizes, sums over subsets allow this to be checked for every corrupt set individually. For larger groups, a martingale bound shows that a hashed list is good with all but small probability. At 27 of 40 and at 33 of 49, a hashed list fails to be good with probability at most $`2^{-20}`$ over the hash, a single probability shared by all keys on that list, and except with probability $`2^{-92}`$ every corrupt set still leaves a variance of no less than 0.79.<sup>[computed](../../code/calc/variants/_small_keys.py)</sup>

## A tail bound on the rejection test

The only requirement is that no rest fails its test except with negligible probability. For that, every piece and noise has to be derived with a salt that is not drawn until all seeds have been handed out and accepted. Without such a salt, corrupt parties could pick seeds that push an honest rest past its bound, and the refusal would leak information about the key to them. With the salt in place, key generation tests no rest; it keeps Pingo's other tests and tests that no draw of a piece or a noise fails, and a signer's rest is tested only when the signer joins a pool of attempts prepared for a signer set.

The bound on this probability begins with the values of the rest at the complex roots of $`X^{256} + 1`$, one root taken out of each conjugate pair. The *energy* at a root is defined as the squared magnitude of the value there. If the rest is Gaussian, its 128 energies are independent. The test is a condition on their mean and their spread, each of which is bounded by a sum of independent terms. A sum like this has a convolution as its tail, and that tail is computable.

The tail is also affected by the variance of the rest, which differs from one signer set to the next. The variance itself is public, fixed by the list and public weights. This is why a parameter set comes with two bounds, a *usual* bound and a larger *long class* bound, the latter for sets whose rests are wider. A pool's identifier hashes its class, since signers in two classes would otherwise read the random streams of one pool in two ways. A signer turns down a class whose bound is too small for its rest; anyone can compute this, so the refusal discloses nothing.

## Security

The argument follows that for [Pingo for helpers and larger groups](pingo-wider-check.md#security). In its games the key enters solely through the same properties. A good list preserves these properties, and the probability of a failed test contributes one additional term per key generation. Here the argument is given as a sketch, covering static corruption and classical queries. At 33 of 49 the engine for the coins is an added premise, since [the engine on dealt bits](../../proofs/pingo-wider-check.md#32-the-coin-on-dealt-bits) has a proof for up to 31 signers, and on ML-DSA-65 the argument covers only the usual class, not the long class. It also depends on five additional rules. A signer joins a pool only for a set of exactly $`T`$ distinct parties that includes it, since the level of the test and the tail bound count only such sets. It tests its rest only after the public comparison of variances and before any message of the pool, since a verdict on a wider rest would tell something about hidden pieces. Every two parties compare a hash of all the seeds they both hold, including those of small groups. Without this comparison, a dealer can hand out two seeds for one triple, and a second noise on its estimate cuts the hidden variance almost in half. The holders of a piece all weigh it in a single fixed order of the parties, since otherwise the released sums contain hidden pieces next to the key. Finally, the message is approved by all $`T`$ signers, and no party outside the set acts as an approver. If $`f + 1`$ approvers sufficed, a single honest approval would produce a signature.

## Cost

The small key saves state and setup at the expense of bytes. The seeds kept by a party are far fewer; key generation is light; new signer sets are admitted quickly. More is sent for each signature than with Pingo's key, the pieces being wider and the tail bound looser than a test of every rest. The core rests on SelfTargetMSIS and on MLWE with continuous errors, a lattice problem at parameters that differ from ML-DSA's.

Compared with [Moulin on lines](signs-on-lines.md), where only the $`T`$ signers are present to preprocess, it sends [far less](../../code/calc/variants/small_keys_costs.py) in small and medium groups. Moulin's packed form needs nearly all parties present to preprocess, but makes a weaker assumption, and by [the same count](../../code/calc/variants/small_keys_costs.py) it sends less than the small key on ML-DSA-65 from 27 of 40 on. Frazil, grounded in the standards alone, sends much less wherever all holders can preprocess.

## Limitations

- The key can be learned by small coalitions. On [lists for five group sizes](../../code/calc/variants/ramp_stores.py), there is a set of $`f + 3`$ parties that together hold every piece, which comes to 11 of 25 at 17 of 25. On a narrow key for ML-DSA-87's verifier, a set that lacks one piece can also find the key by guessing. If every set receives a piece, a coalition must have 17 members to hold all pieces, even though [any 15 can open the key](../../proofs/rime-wider-stores.md#3-the-rows). A single corrupt party beyond $`f`$ is already enough to open the masks of the check on shares, [as in Pingo](pingo-wider-check.md#limits), and with the masks open, enough recorded releases reveal the key.
- The argument says nothing about cloned or reset runs, and Pingo's rules for them do not extend to this setting. In those runs, corrupt parties can choose seeds late, until some rest fails its test under a live key.
- In both this scheme and Pingo, one corrupt party can spoil a key undetected during key generation, and one approval can result in many signatures.
- Very large groups are impractical, because the list still grows quickly with the group size.

## Related work

Random families of holder sets are due to [Micali and Sidney](../../references.md#ms95). [Rime on a ramp](../test-split/rime-wider.md#random-holder-families) also has a row on a list of random sets, where pairs hold the estimates in place of triples, and [its proof](../../proofs/rime-wider.md#58-what-lean-covers-and-open-steps) lists both bounds used here, on the variance hidden from the corrupt parties and on the tail of the test, as open steps. [Teams](pingo-wider-check.md#keys-and-seeds-when-helpers-are-present) have far fewer pieces and send less when one member of each team is always present. [SEC](../../references.md#sec26) builds a sparse ramp of short shares from expander graphs, with a wider gap between the sets that learn nothing and the sets that sign. A ramp of [del Pino et al.](../../references.md#depnp25), since withdrawn and continued as [Hermine](../../references.md#hermine), assigns short pieces to parties at random. The martingale bound on good lists follows [Freedman, 1975](https://doi.org/10.1214/aop/1176996452).
