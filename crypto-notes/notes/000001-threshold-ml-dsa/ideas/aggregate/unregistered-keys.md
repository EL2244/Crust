# Aggregating ML-DSA-65 signatures under unregistered keys

This page presents a variant of [two-layer Moraine](moraine-two-layer.md) that accepts keys nobody has registered, the way a BLS aggregate verifier does. Once registration is gone, the security of the aggregate depends on one constant, the table of digest matrices. The construction draws on [the extractable digest](extractable-digest.md) and [two-layer Moraine](moraine-two-layer.md).

An aggregate is one short proof that many ML-DSA-65 signatures on distinct messages all verify, and it replaces those signatures. [Two-layer Moraine](moraine-two-layer.md) builds it in two layers. The inner proofs each show that a batch of signatures verifies, and one outer proof then merges them. The merge is done through an [extractable digest](extractable-digest.md). In the security proof, the reduction plants a trapdoor in the matrices of the digest, and LWE conceals it. Using the trapdoor, the reduction decodes the signature of a forged entry from the digest and converts it into a forgery against stock ML-DSA.

A [BLS](../ground/yardsticks.md) verifier works without any setup, taking keys, messages and one signature as its inputs. Two-layer Moraine depends on a prior step in which someone registers the key list. This variant removes that step, and as a result the aggregate accepts *unregistered keys*.

## The roles of registration

Registration plays three roles.

1. It expands the matrix $`\mathbf{A}`$ of each key once, and does so outside any circuit.
2. It assigns each key an *address* and derives the key's digest matrices from that address by calling an oracle $`H_{\mathrm{mat}}`$. The reduction programs this oracle to plant its trapdoor, which rules out calling it from any circuit.
3. Once the keys are known, it fixes a salt for the inner hash, which is the hash used inside the inner proofs.

In the absence of registration, each role needs a substitute. For the first and third, the substitute is straightforward.

The keys are public input to the inner circuit. An ML-DSA key is a seed $`\rho`$ and a vector $`\mathbf{t}_1`$. Its hash is $`tr`$, and hashing $`tr`$ with the message gives the message hash $`\mu`$. Each position of an inner proof treats $`\rho`$, $`\mathbf{t}_1`$ and $`\mu`$ as public words and runs ExpandA on $`\rho`$ itself. The verifier computes $`tr`$ and $`\mu`$. The aggregate lists the *entries* (pairs of key and message) in each inner proof, and if some entry is in no inner proof, the verifier refuses the aggregate. The verifier hashes the $`tr`$ values of an inner proof's keys to make that proof's salt, which fills the third role. An inner proof ends in a claim about the table of its public words at a random point. The verifier binds the proof to each of those words by evaluating the table's [multilinear extension](proving-mldsa.md#proof-system-background) once, at that point. A verifier for a layered circuit reads its input this way ([Thaler, 2013](https://arxiv.org/abs/1304.3812), section 4.3.3). [Khaburzaniya et al., 2022](https://eprint.iacr.org/2021/1048) (section 4.3) also treat keys and messages as public input. The verifier ends by hashing the entries of each inner proof under that proof's salt, writing the salts, these digests, the points and the evaluations into the outer statement, checking the outer proof on that statement under an identifier hashed from the salts, and testing the proof's folded claim on the fixed tables that describe the circuits ([specification](../../specs/unregistered-keys.md#7-an-aggregate-and-its-verification)).

## Planting by position

The hard part is the second role. The reduction plants its trapdoor before the attacker starts. The attacker, for its part, sees the keys and then chooses the list. When keys are registered, the matrices are derived from the victim's address, and the planted trapdoor consequently follows the victim wherever it goes. Remove registration, and no one has committed to those matrices, while the circuit is not allowed to compute them.

The matrices are therefore tied to positions. Position $`w`$ of an inner proof draws its matrices from one constant table, committed once and used for all lists. Before seeing any key, the reduction guesses a position and plants its trapdoor at that position. Consider six positions, with the trapdoor placed at the second. If the victim is second in the list, decoding the digest gives the victim's signature. If not, the decoded signature belongs to another signer. We name this *planting by position*. [Hohenberger, Koppula and Waters, 2015](https://eprint.iacr.org/2014/745) (section 6) used such a digest in this form. A complete construction in theory, from pairings, is given by [Waters and Wu, 2022](https://eprint.iacr.org/2022/336) (Construction 7.3 and Theorem 7.6). There the statements are keys and messages, and the reduction guesses a position and plants at it.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/aggregate-planting-dark.svg">
  <img src="../../figures/aggregate-planting.svg" width="640" alt="With registration each key brings its own matrices, so the planted one follows the victim into any list. Without registration the matrices belong to positions, so the plant catches the victim only at the guessed position.">
</picture>

**Figure 1.** Address-derived matrices leave the reduction one guess, the victim. Position-tied matrices add a second: where in the list the victim will stand.

Guessing the position loses a factor of $`W`$, the number of positions. A reduction from a plain list of $`U`$ honest keys guesses the key and faces $`U`$ forgers. Here the reduction guesses the key and the position, which makes the number of forgers it faces $`WU`$. With $`W = 1008`$ positions, the largest inner proof has a loss of about ten bits. In exchange, LWE is needed for only $`W`$ samples rather than $`2^{64}`$, addresses are unnecessary, and a repeated key does no harm. The argument is the one for two-layer Moraine, with positions acting as keys. It is valid if the table is a *common random string* drawn after the attacker's program has been fixed, if no call to the salt hash is counted, and if the inner game is assumed. In the circuit as built, winning that game is once more a collision, a false fold or an accepted inner proof of a false statement among salted calls of the inner hash.<sup>[Lean](../../lean/Aggregate/Unregistered/Proof/OnCalls.lean "Aggregate.Unregistered.onCalls"), given tests on the tables and distinct system keys</sup> Lean models the table as 1,008 streams of 8,600 draws, and the attacker loses if any of them runs short. If the table is drawn at random, this happens with probability at most $`2^{-230}`$, which is added on paper. The table given in the specification has no short stream ([bounds](../../lean/BOUNDS.md#s1)). [Theorem 4](../../proofs/aggregate.md#7-unregistered-keys) states the result for classical attackers and the module digest, with two steps on module-LWE and $`2W`$ samples; the built form takes the ring digest, with one step on ring-LWE and $`W`$ samples. In the case of [quantum calls](../../proofs/aggregate.md#8-quantum-attackers), a variant of the inner game is used, in which the salt hash is called in superposition, and the bound makes the heuristic assumption that each problem is no easier against programs with a free record of oracle calls.

## A fixed table and precomputation

A deployment cannot draw its table after the attacker. Instead, it derives the table once and for all from two fixed strings. As a result, the table predates any *advice*, that is, any string computed in advance with unbounded effort and hard-wired into the attacker ([Unruh, 2007](https://eprint.iacr.org/2007/168)).

Against classical queries to a random oracle, advice is defeated by prefixing every call with a public salt ([Coretti, Dodis, Guo and Steinberger, 2018](https://eprint.iacr.org/2017/937), following [Dodis, Guo and Katz, 2017](https://cims.nyu.edu/~dodis/ps/romai.pdf)). There is no theorem for a complete aggregate, in any form, against quantum attackers with precomputation. A plain list of signatures is already salted, since each message hash begins with its key's $`tr`$. Where it can, the construction with unregistered keys follows the same rule by including a key-dependent value in every hash call that the argument relies on.

An essential consequence of the rule is that each inner proof tests the claim about its public words at a point of its own, drawn in its own transcript. The salt of an inner proof containing only the attacker's keys is known in advance. Were that proof to share a single test, at a single point, with the inner proof containing the victim, stored collisions would let it adapt its claim once the point is drawn, and thereby cancel a false claim in that other proof.

The salts come from SHA-512, which reads its input block by block, so stored collisions can give several lists one salt. This widens the premise on the inner hash, and we know no string that exploits it ([lists that share a name](../../proofs/aggregate-precomputation.md#lists-that-share-a-name)).

Yet the table is itself fixed in advance, which breaks the argument at two points.

- Because a uniform table almost never has a trapdoor, a single bit of advice tells the real table apart from a planted one. This invalidates the LWE step. Registered keys share this gap.
- More seriously, the verifier keeps a constant Merkle root of the table, and a second preimage of that root, built to fit, opens to a table the forger chooses. A single such string would enable permanent forgery under every ML-DSA-65 key, even keys whose owners never took part. According to [a sketch](../../proofs/aggregate-precomputation.md#a-constant-table), the best known method of finding one needs roughly $`2^{300}`$ calls to an ideal permutation ([count](../../code/calc/security/recursion-routes.py)); no proof bounds this cost.

For the deployed table the claim is therefore one on counted work. If work done before the keys is counted as the attacker's own, a classical bound holds ([Corollary 7.4](../../proofs/aggregate-precomputation.md#counted-work)), with the inner game assumed and key hashes that are hard to guess. It covers programs whose text holds no more than those counted calls can find. The two strings from which the table is derived must also be trusted to have been chosen without search. These cases are worked through in [the analysis of precomputation](../../security/precomputation.md).

Every table is subject to two limitations. [A single fault in the circuit](aggregate.md) permits forgery under every key, here meaning any ML-DSA-65 key. Separately, the number of entries does not tell how many signers there are: an entry that appears in two inner proofs can have its repeats added or removed by any party, which means quorums and weights must be enforced by the caller.

With this variant, two-layer Moraine offers the interface of BLS, AggregateVerify ([Boneh et al., 2022](https://datatracker.ietf.org/doc/html/draft-irtf-cfrg-bls-signature-05), section 1.4). It comes with four drawbacks:

- more work for the prover, which runs ExpandA inside the circuit;
- more work for the verifier, which hashes every key and evaluates the table of public words;
- a loss of ten bits in the reduction;
- a constant that has no proof against advice.

Unregistered keys are also accepted by [Flat Moraine](aggregate.md), which is a single, larger proof over all signatures. Its classical reduction, on the other hand, extracts the signatures and plants no trapdoor, so no fixed table exists for advice to target.

## Deriving the table from the key list

Another fix derives the table from the keys, which ensures that the table is never older than the keys. The verifier sorts the $`tr`$ values of all the keys, hashes them to one name, and derives the salt, the table and the outer hash from that name. A list containing an honest key cannot be targeted by advice computed before that key existed, provided that the key's hash is [hard to guess](../../proofs/aggregate-precomputation.md#2-two-models-of-precomputation).

Different lists now have different tables, and each table assigns every key in its list a fixed position. From the moment the list is first named, the reduction knows where the victim sits, and it plants its trapdoor in that position. No position has to be guessed any more, and the ten bits that $`W`$ cost are regained. But for up to $`4W`$ honest keys, the reduction [spends more work on planting](../../proofs/aggregate-precomputation.md#6-name-salt-and-table-from-the-key-list) than this saves it. The verifier must also build a table for each key list.

One technique from this variant is of interest beyond it. A classical reduction can wait until a table's name is first queried and plant a trapdoor in that table then. A quantum attacker can instead query all the tables in superposition, of which there are exponentially many. Against such an attacker, the reduction plants in all of them together:

1. It holds a pool of ring-LWE samples.
2. The value at each position of a table is the sum of these samples, with each sample multiplied by a private monomial $`\pm X^e`$.

The difference of two such monomials is invertible, which makes the sum a universal hash of the exponents. If the samples are uniform and the pool is big enough for the exponents to carry more entropy than one sum, the leftover hash lemma says that, from the point of view of a program with counted calls, all the tables together are close to a uniform function. With LWE samples as the stored values instead, each sum is again an LWE sample, with a wider error. One step on these samples then plants in all tables, if each call holds the complete list of key hashes and not just the name of the list. The wider error calls for smaller digits in the digest. It also means that a tail bound on the noise has to replace a bound that always holds. The quantum theorem that this technique would support is open.

## Related work

[Aardal et al., 2024](https://eprint.iacr.org/2024/311) (section 1) describe the generic approach as well, taking keys and messages as the statement and signatures as the witness. The public project [Hekate](https://oumuamua.dev/primitives/signatures/mldsa) ("What the proof states") puts the keys in the witness instead, and runs the complete Algorithm 8 of FIPS 204 on the encoded key within the proof. [Zhang and Zhang, 2026](https://eprint.iacr.org/2026/2936) give another proof of ML-DSA verification in a single layer.

[Two-layer Moraine](moraine-two-layer.md) · [flat Moraine](aggregate.md) · [the extractable digest](extractable-digest.md) · [recursion and advice](../../security/recursion.md) · [precomputation](../../security/precomputation.md)
