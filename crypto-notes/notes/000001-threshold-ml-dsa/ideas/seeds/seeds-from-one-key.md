# Seeds from one key

The *split seed* is a construction that derives from one lattice key a distinct random seed for each view of a consensus protocol, as a threshold BLS key does. This page follows on from [what uniqueness buys](seeds.md).

Consensus among a committee of $`N = 3f + 1`$ parties, up to $`f`$ of them corrupt, proceeds in *views*, and each view needs a random *seed*, for example to choose its leader. The seed should take one value in each view, should follow from any $`T = N - f`$ votes on that view, and should stay unknown until $`f + 1`$ honest parties have voted on it. A threshold BLS key achieves this: one key expands into a value of this kind for all views.

Using only hashes, this is hard. If the holders of each hash value are set ahead of time, and nothing is dealt or carried over between views, a set-up lasts for a number of views proportional to its entropy, short of holding exponentially many keys. This is the reason the hash-based seed [Varve](varve.md) prepares each view in advance.

A lattice key very nearly expands like a BLS key. A party's answer is its share of the seed with a little noise added. Combining a quorum's answers gives the seed plus a small error, and rounding clears that error away. The catch is that the error varies with the quorum, and two quorums can round to different values. The split seed avoids this: each party splits its answer into a secret top digit and a public low digit, and publishes the low digits before the view begins.

## Three ways to expand a key

The tool for this is a *distributed pseudorandom function* [[Naor, Pinkas and Reingold, 1999](https://doi.org/10.1007/3-540-48910-X_23)]: each party answers an input independently, and any quorum's answers combine into one value. Naor, Pinkas and Reingold distinguish three forms (section 1.1): many keys, algebra and a bounded supply. The first two expand a long-term secret, and we treat the algebraic form as two cases, exact and approximate.

The many-key form is exact, and hashes are all it needs. To each set of $`f`$ parties belongs one PRF key, held by all the parties outside that set. In each view a party derives, from its keys and without communicating, a Shamir share of degree $`f`$ of a fresh value. The technique is known as pseudorandom secret sharing [[Cramer, Damgård and Ishai, 2005](https://www.iacr.org/archive/tcc2005/3378_342/3378_342.pdf)]. Any $`f`$ corrupt parties are missing the key of the set they form, and without it the value stays hidden. Over many views, the value of a set's key at view $`u`$ is a PRF of $`u`$. Under static corruption, the proof fixes a set of $`f`$ parties containing all the corrupt ones and swaps the PRF under that set's key, which only parties outside the set hold, for a random function. The swap costs one PRF advantage. With the function random, the count for one output holds view by view, up to the point where an honest share of that view is revealed. The form's weakness is its size: a party holds $`\binom{N-1}{f}`$ keys, 735,471 already at $`N = 25`$, and reads them all in each view.

Exact algebra is out of reach. A key-homomorphic function is one whose values under two keys combine into its value under their sum. Alamati, Montgomery and Patranabis report a quantum algorithm that breaks an exactly key-homomorphic weak PRF over an abelian group [[2019](https://eprint.iacr.org/2019/608)]. Group actions on isogenies keep exactness, but they apply a shared key party by party [[De Feo and Meyer, 2020](https://link.springer.com/chapter/10.1007/978-3-030-45388-6_7), section 3.1]. If no hard group is at hand, an answer linear in the share is one exact equation on the key: a key of $`L`$ values admits at most $`L`$ such answers, or $`L + 1`$ with a constant term, before the rest follow from them.

On lattices, approximate algebra is still possible: almost key-homomorphic functions exist there [[Boneh et al., 2013](https://doi.org/10.1007/978-3-642-40041-4_23), section 1]. A noisy distributed PRF has party $`i`$ answer view $`u`$ with $`\langle H(u), k_i \rangle`$ plus noise. Here $`k_i`$ is the party's share of one lattice key, and the noise depends only on place, share and view, so that a party's answer to a view never varies. Interpolating any $`T`$ answers gives the value plus a small error, and rounding removes that error. Under static corruption, secrecy reduces to plain module-LWE, and, as in the $`T`$-of-<i>T</i> threshold decryption of [[Micciancio and Suhl, 2023](https://eprint.iacr.org/2023/1728)], the noise does not need flooding. The *[Pilvi](https://eprint.iacr.org/2025/1691)* paper offers a reduction from LWE for Shamir shares at chosen points, and a distributed PRF built on it.

Two problems are left. The first is that a value near a rounding boundary rounds to one side for some quorums and to the other for the rest, much as redundant programs that compare nearly equal numbers can disagree [[Brilliant, Knight and Leveson, 1989](https://doi.org/10.1109/32.41339)]. The second is that at threshold $`T`$ no answer is spare, and a wrong answer is undetectable unless each answer comes with a proof.

With a sharing of degree $`f`$, approximate decoding gets around the second problem: of $`2f + 1`$ signed answers lying near one polynomial, $`f + 1`$ are honest and determine the value without a proof, provided key generation left all answering honest parties on one polynomial. The rounding boundary is still there. The method is the noisy counterpart of online error correction [[Choudhury, Hirt and Patra, 2012](https://eprint.iacr.org/2012/517)]. Lattice reduction decodes noisy Shamir shares in [[Steinfeld, Wang and Pieprzyk, 2004](https://www.iacr.org/archive/asiacrypt2004/33290168/33290168.pdf)], and the exact case, with $`2f + 1`$ shares on one polynomial of degree $`f`$, is in [[Ben-Or, Canetti and Goldreich, 1993](../../references.md#oec)], according to the account in appendix A.1 of Choudhury et al. But at degree $`f`$ the corrupt parties can compute the seed as soon as one honest party has voted, which is too early. Liveness also requires proofs on demand or a fast way of decoding in the presence of wrong answers. The split seed instead holds on to threshold $`T`$ and gets rid of the first problem.

## Publishing the low digits

Answers are written in terms of a *digit unit* $`G`$, which separates a coefficient into a top digit, the number of multiples of $`G`$, and a low digit smaller than $`G`$. Before the view, a party publishes its low digits and withholds its top digits. The sum of the published low digits, and its carry into the top digits, can be computed publicly. The top digit of the combined value is this public carry added to the secret sum of the top digits. A value is in the *zone* when the error can carry it across a multiple of $`G`$; for values outside it, the top digit does not depend on which quorum reads it.

As an illustration, $`G = 1000`$, the shared value is $`5{,}431`$, and two parties both answer $`2{,}717`$. The answers add up to $`5{,}434`$, which is the value offset by an error of 3. For both parties the top digit is 2 and the low digit 717. The public sum of the low digits is $`1{,}434`$, a carry of 1, and the secret sum of the top digits is 4. The top digit of the sum is $`4 + 1 = 5`$, equal to the value's top digit, and an error anywhere between $`-431`$ and $`568`$ inclusive would leave it at 5. If the value were instead $`5{,}998`$, an error of 3 could carry it past $`6{,}000`$; with different errors, one quorum could read 5 and another 6.

After a party publishes its low digit, only one value of its top digit is correct. That leaves the top digit as all a vote needs to carry. The digit can be committed to in advance and checked exactly. If $`G`$ dwarfs the error, the zone is thin. A large $`G`$ means a longer modulus and longer low digits, the latter sent before the view, while the vote does not grow at all.

### Short Lagrange weights

For $`T`$ parties, the answers are weighted by Lagrange coefficients and not simply added. The weights multiply the noise, which forces them to be short. Over a field, however, a Lagrange coefficient is a fraction, and a fraction taken modulo a prime is a large number.

To avoid large weights, the parties are assigned $`m`$-th roots of unity in a cyclotomic ring as their points. A Lagrange coefficient has as its denominator a product of differences between one party's root and the other roots in the quorum. Taken over *all* the other roots instead, the differences from one root multiply to $`m`$, up to a unit. It follows that $`m`$ times the Lagrange coefficient of party $`i`$ is a ring element $`\gamma_i`$ with no division: up to a unit, the product of the differences between that party's root and the roots outside the quorum. The $`\gamma_i`$ are short, and the shares weighted by them add up to $`m`$ times the shared value. The number $`m`$ has to supply $`N`$ roots or more: for $`N = 100`$ and $`m = 102`$, 100 of the 102 roots go to the parties.

Evaluation points at roots of unity appear in [[Albrecht and Lai, 2021](https://iacr.org/archive/crypto2021/12826091/12826091.pdf), Theorem 1], for $`m`$ a power of two. The paper on *[Tulva](https://eprint.iacr.org/2026/2485)* makes the same choice of points, writes each Lagrange weight as a product over the unused points (Remark 7 of its full version), and bounds the weights in its Lemma 4.

### Digits modulo Q

Answers are computed modulo $`Q = PG + 1`$, with $`P`$ and $`Q`$ both prime. A coefficient of an answer is written as $`G\mathsf{t} + o`$, where the top digit $`\mathsf{t}`$ is secret and bounded by $`P`$, and the low digit $`o`$ is smaller than $`G`$ and published by the party before the view. The form of $`Q`$ keeps a wrap from doing damage: adding $`Q`$ moves the top digit by $`P`$, which is 0 modulo $`P`$, and the low digit by 1, which is treated as error.

As in the example above, the low digits, weighted by the $`\gamma_i`$, produce a public carry; that carry, added to the weighted top digits, is the top digit of $`m`$ times the value, modulo $`P`$. This makes the top digits an exact Shamir sharing, up to public carries, whenever the value is outside the zone. Peikert's reconciliation [[2014](https://eprint.iacr.org/2014/070), section 3] is a public hint of the same sort for two parties: it makes two values a small distance apart agree on their top bit. In [[Rotaru et al., 2022](https://eprint.iacr.org/2019/1300), Figure 8], copies of shared bits are tied by random sums that cannot wrap, and Lemma 4.1 of that paper reads, from the high digits of a bit's additive shares, how often the sum of those shares wraps. [ML-DSA's hint](../ground/mldsa.md) for the verifier and [robust Graupel's exact conversion](../test-hidden/graupel-robust.md) for ciphertexts publish the carry of a rounding, as the split seed publishes the carry out of its low digits.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/seeds-split-digits-dark.svg">
  <img src="../../figures/seeds-split-digits.svg" width="640" alt="Each party's answer split into a secret top digit, revealed in its vote, and a low digit published ahead. The low digits' weighted sum gives a public carry, so the weighted top digits give the view's value modulo P, except when its low digit lies in a thin zone near 0 or G.">
</picture>

**Figure 1.** An answer separates into a secret top digit, which the vote reveals, and a low digit published before the view. The carry is computable by anyone from the public low digits; the votes supply the top digits and nothing else. A disagreement between two quorums is possible only if the value's low digit is within $`\Gamma^\ast`$ of a multiple of $`G`$, with $`\Gamma^\ast`$ a bound on the error after weighting.

## Votes and tokens

The ring for $`m = 102`$ has degree 32. Taking $`P \equiv 1 \pmod{102}`$ makes it split modulo $`P`$ into 32 independent *slots* of 96 bits, and a single ring element holds a block of 16 views at two slots apiece.

The PRF takes as input a public *label*, which is hashed into a ring 512 times larger, of degree 16,384, where each party's key share lives. Since one product of the share with the hashed label yields 512 elements of the small ring, each label covers a *window* of $`512 \times 16 = 8{,}192`$ views. Within a view, a party's vote reveals its top digits in the two slots of that view. Those digits make up the *token* $`\kappa = (\kappa_1, \kappa_2)`$, which occupies two slots of 96 bits, or 24 bytes. A token names no block, so each vote is signed, on its view, its block and its token, and receivers check these signatures in certificates too. A *certificate* gathers $`T`$ votes on a block, hence $`T`$ tokens, and these tokens together with the public carries produce the view's seed.

Before a window begins, each party publishes its *rows*. These consist of its low digits for the upcoming views together with the data that a receiver needs for checking its tokens. A party publishes only one window per label, because two windows on the same label would reveal all of its tokens under that label. Its noise, its masks (one for each token) and the coins of its proof are derived from its share and the label, so that a restarted or cloned party publishes the same bytes.

### Checking tokens

A one-time MAC tags a value with a mask plus the product of a key and the value, and a false value gets through only if the key is guessed. Every party holds a separate MAC key $`\Delta = (\Delta_1, \Delta_2)`$, obtained by hashing its commitment to its top digits and masks together with its low digits and the token digests below. This makes the key public, yet fixed only after all of these. A party that could choose its digests or its masks once it knows $`\Delta`$ could make a false token pass. The dealer in the hash-based VSS of [[Atapoor, Baghery, Cozzo and Pedersen, 2023](https://eprint.iacr.org/2023/992), Figure 1] proceeds similarly, deriving its challenge from the hashed, masked shares it produced.

For every token, the rows contain a digest, the hash of the token with a secret mask $`r`$, together with the check value $`\chi = r + \Delta_1\kappa_1 + \Delta_2\kappa_2`$. A receiver who gets the token computes $`r = \chi - \Delta_1\kappa_1 - \Delta_2\kappa_2`$ and verifies the digest. Because the digests are fixed before $`\Delta`$, a false token hashed beforehand has to satisfy an equation in a key that has not yet been drawn, while one hashed afterwards has to match a digest that is already fixed.

### Checking rows

The MAC establishes that a token matches the rows. That the rows match the key share is shown by one zero-knowledge proof per window from each party, which binds its rows to the share fixed by its public *verification key*. The proof shows that the committed top digits and the published low digits give the party's answer up to small noise, and that each check value is formed from the committed token and mask. A receiver checks it under the party's final verification key, and a window whose proof fails gives its party no rows for that label. Since the check values are linear in the tokens, no hash appears in the proof's statement. For its commitment the proof relies on [WHIR](https://eprint.iacr.org/2024/1586). As a result, a certificate's seed can be computed from its $`T`$ tokens and its signers' public rows, so that every honest node reaches the same verdict on it.

## Security

### Secrecy

We sketch the argument. It first uses ring-LWE to replace each label's polynomial by an independent uniform one. After that, one must bound what the public low digits reveal about the top digits. The choices of polynomial and small noise consistent with the low digits and with the corrupt parties' values correspond to the points of a lattice, and the top digits depend on a point only through its class modulo $`P`$. If the noise is wide enough to smooth that lattice, all classes get almost equal weight and the top digits form an almost uniform sharing. A view's seed and each unreleased token stay hidden until $`f + 1`$ honest parties have voted on the view. The sketch takes static corruption, in which the corrupt set stays fixed for the life of the key, and the classical random oracle model.

### Agreement on the seed

Outside the zone, the true value can be computed from any $`T`$ accepted tokens. Inside it, a corrupt party that assembles a certificate can choose among a few seeds. Honest parties may then disagree on who leads those views. A finalize vote signs the seed, and so those views can lose their finalizations. When each leader's term is one view long and *hand-off votes* are turned off, this is all that can happen. In a hand-off vote, a consensus option, an incoming leader votes early, when its term begins. If that option is on, a split might reach safety, so it stays off.

The zone is closed by an *anchor*: the sum of low digits from one quorum, named by a final block. A later sum that falls in the zone is interpreted relative to the anchor. Uniqueness then rests on the safety of the chain. How the anchor ties in with the rules for finalizing is open. An attacker that holds the anchor back until the seed has been released still has a choice of neighbouring values.

### Key generation

Each *era* (a span of epochs under one committee and one key) has its key generated once, by the same session of dealings that Varve uses, run over the ring's slots. The dealings have degree $`f`$, which means the key can be recovered from the memories of $`f + 1`$ parties in that session. Each party erases its points of the dealings before its first vote in the era. A token belongs to one era, epoch and view, and no epoch number runs twice in an era, since a second run would reuse tokens that are already public and its seeds would be known ahead. Shares are never opened. Each is committed to, one opening shows random combinations of the shares under masks, and every party proves that its committed values are consistent with those combinations and binds its verification key to them.

### Clients

A client with no rows cannot check tokens and instead reads the seed from a finalization. A party casts its finalize vote after seeing the seed, and the vote signs block and seed as a pair. The client asks for $`T`$ of these votes on one pair. Matching votes from $`f + 1`$ keys would be too few, because the corrupt keys, with one honest key that leaks later, could vouch for a false seed on an old block.

## Comparison with Varve

In reach, the split seed has the edge. One key works for every view of an era, nothing is dealt or agreed for any one view, a vote is 24 bytes long, and $`f + 1`$ honest votes release the seed, much like threshold BLS. [Varve](varve.md) is exact and assumes only the standards (rung 1 in [the classification of assumptions](../ground/assumptions.md)), but a view it has not prepared is out of its reach.

Four drawbacks of the split seed weigh against this. First, it assumes ring-LWE at degree 16,384, a size peculiar to it and a long way from the sizes in the standards. This assumption is rung 4a, another studied problem. Second, in each window every party must supply a zero-knowledge proof. Third, a receiver leaves a certificate pending until it has the rows of that certificate's signers, which means those rows need reliable broadcast under consensus. If an era starts before its keys are final, it can halt for good, and a node stranded in an era that has already ended reads a chain that can be forged with the old keys. As a result, nodes and clients determine the era of each epoch from final blocks that they hold themselves, and one that falls behind restarts from a source it trusts. The fourth is the zone, with the anchor that closes it.

In a [committee-checked variant](checked-seeds.md), each party's share is shared a second time, with degree $`f`$, among the parties. Each party then checks a window's linear claims at its point, and echoes the window only if that check passes. Smallness is checked with random projections, under masks that the sender of the window shares. No proof system or verification key is needed, and the assumption is module-LWE of degree 256 (rung 3). The price is that the key can be reconstructed from any $`f + 1`$ stored shares, and checking anything about a window takes more than public data.

## Other approaches

Three alternatives come up short:

- *A seed under homomorphic encryption.* Holders evaluate a PRF on an encrypted key, and the values come out exact and fixed for every view. A quorum can release them from long-lived shares. Then, though, a vote with its proof is kilobytes long, the keys have to be made by a dealer, and evaluating one view takes each verifier seconds.
- *A presigned seed.* The number of each view is signed ahead of time in MPC, and the response is held in shares so that a second signature would break ML-DSA. Like Varve, this depends on a prepared table, and its votes are kilobytes long.
- *A hash computed in MPC.* For each view, the SHA3 of its shared value is published ahead of time, so that a certificate carries the value itself, which one hash checks. Computing SHA3 in MPC for every view means tens of thousands of AND gates.

[What uniqueness buys](seeds.md) · [Varve](varve.md) · [checked seeds](checked-seeds.md) · [other seed forms](seed-forms.md)
