# Glaze with designated-verifier proofs by vector OLE

This page covers a variant of [Glaze](glaze.md) that swaps Glaze's publicly verifiable hash-based proof for MACs from vector OLE, with which each signer's score is proved to each other signer separately. One honest verifier is all that the security proof of Glaze needs, which makes designated-verifier proofs sufficient. The proofs weigh most on [ML-DSA-87's verifier](glaze-87.md), and there a party's downloads shrink several-fold, since [a message to one verifier](../../code/calc/variants/vole_stores.py) is several times shorter than [the hash-based proof](../../code/calc/variants/vole_hash_sizes.py). The variant adds LPN (learning parity with noise) as a new assumption, a set-up between each pair of signers, and a store of correlations that is held in memory only and is lost at any restart. [Glaze with commitments by one sample](glaze-lasting-samples.md) reaches short proofs of this sort without those burdens, and it comes out ahead in [the comparison](#costs-and-comparison). A smaller saving, with no new assumption, has [a section to itself](#recomputing-the-challenge-from-one-sum).

A Glaze signer does not answer until it has confirmed that the *score* of every other signer was drawn honestly. A signer's score is its input to Glaze's joint test. In Glaze, each score is backed by a hash-based proof that convinces all who check it, and these proofs account for most of a party's downloads. In the variant, each score is proved to each partner separately, with MACs under a key private to that partner.

## Proofs on MACs from vector OLE

A *vector OLE* (oblivious linear evaluation) gives a prover many random values $`\mathsf{u}`$ with MACs $`\mathsf{m}`$, and gives a verifier a secret $`\Delta`$ and keys $`\mathsf{k} = \mathsf{m} + \mathsf{u}\Delta`$. Each value with its MAC and key is one *correlation*. The prover commits to a value $`a`$ by sending $`a - \mathsf{u}`$, and the verifier adds $`(a - \mathsf{u})\Delta`$ to its key, which becomes $`\mathsf{m} + a\Delta`$.

Read $`\mathsf{m} + ax`$ as a line in a variable $`x`$. The prover knows the whole line, and the verifier holds its point at $`x = \Delta`$. For a claimed product $`a_1a_2 = a_3`$, the polynomial $`(\mathsf{m}_1 + a_1x)(\mathsf{m}_2 + a_2x) - (\mathsf{m}_3 + a_3x)x`$ has top coefficient $`a_1a_2 - a_3`$, and the verifier can compute its value at $`\Delta`$ from three keys. If the top coefficient is zero, the prover sends the lower ones under a mask, and the verifier compares at $`\Delta`$. A false claim passes only if $`\Delta`$ is a root of a polynomial that the prover fixed without knowing $`\Delta`$.

This is the QuickSilver check, and it applies to constraints of any low degree. All constraints are folded into one polynomial, so the proof consists of the witness, sent once, and a few coefficients. A high degree makes range checks short: a value is written in digits, and each digit is shown to be a root of a fixed polynomial. At degree 19, one digit may therefore take 19 values.

A signer does not prove every attempt. Glaze runs many attempts, and only the one that passes the joint test has to be proved. We call the request to prove it a *call*; a call occurs about once per signature. [A lean statement](glaze-lean.md) is a smaller statement for the signer to prove, without the digits that make up about half of the witness.

As in Glaze, a signer binds its values before the coin is drawn, so that they cannot depend on it. Each attempt has a *leaf*, a salted hash of its values minus a mask, and one mask covers a block of attempts. The mask is what changes here: it is a *slice* of the vector OLE, a run of consecutive values $`\mathsf{u}`$. A slice is dealt and named before the coin, and it is opened only once. A verifier looks for a leaf only at the position in the Merkle tree given by the attempt's number. Without that rule, a cheater could commit many leaves for one attempt and open the most favourable.

## Consistency across verifiers

A proof under one verifier's key carries no weight with the other verifiers, and a cheater is not forced to bind the same values toward all of them. This is harmless. Responses travel under pairwise masks, which prevents anything from opening before a fixed honest signer has answered, and the reduction observes each cheater only through that signer's view. The other honest signers may see different values. If so, their answers stay behind the masks, or else add another condition that has to hold before anything opens.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-one-view-dark.svg">
  <img src="../../figures/glaze-one-view.svg" width="640" alt="A cheater binds one direction toward the honest party A and another toward the honest party B. The answers of A and B share a mask, so nothing opens unless A answers, and the reduction reads the cheater only in the view of A.">
</picture>

Figure 1. No response opens without A's answer, which leaves a cheater free to bind different values toward the honest parties A and B.

Ordinary two-party vector OLE is enough for this, with an instance for each ordered pair of signers. In this arrangement, which we label the *pairwise form*, a party sends each partner a different leaf, and the volume it uploads grows with $`T`$ accordingly.

In the *shared form*, a party applies the same mask toward all its partners and sends one leaf. Safety here requires that no partner join a batch of correlations after that batch is first used, which confines a batch to one fixed signer set.

## Generating the correlations

A handful of correlations come from oblivious transfer and are stretched into many under LPN. The signers do this pairwise, before the message arrives, in three layers.

1. *Set-up.* The pair runs 256 oblivious transfers based on MLWE and extends them with hashing. The receiver presents two keys with a proof that one of them came from a joint coin toss, ensuring it does not hold that key's secret. [Nunatak on oblivious transfer](../test-opened/nunatak-ot.md) proceeds the same way. The initial correlations arise from transfers matched one to one with the bits of the verifier's secret $`\Delta`$, and the column of values from each transfer is checked independently.
2. *Batches.* The prover begins with a long random noise vector that has few nonzero entries. For each nonzero entry the verifier expands a seed tree, and the prover ends up with all of its leaves except the one at that entry's position. From these *punctured trees* come MACs on the noise vector. A public cyclic code maps the vector to many values, which appear uniform under LPN. Each batch consumes a few hundred earlier correlations, which [must serve nothing else](../../proofs/glaze-vole.md#stores-of-correlations).
3. *Stored seeds.* The two ends store their seeds only and expand batches one at a time.

## Security

The argument tracks Glaze's, adding a new game in which all correlations become ideal. In place of Glaze's hash-based proof come four lemmas:

- the statement at degree 19 never wraps around Glaze's prime;
- the check is sound, and nothing is learnt from it;
- the cheaters' values can be read off at the coin;
- one sum suffices to fix the challenge.

All other games of Glaze stay in place. [The theorem](../../proofs/glaze-vole.md#theorem) takes a key from a trusted dealer, exact draws and static corruption, on Glaze's own parameter sets for ML-DSA-65 with exactly $`T`$ signers, and counts as a forgery a signature on a message that no honest party approved. It is not carried to ML-DSA-87's verifier, and a key that lists a larger signer set lies outside it, also for its sets of $`T`$. Glaze's hedge against bad randomness is not carried over either, so all random bytes must be uniform, independent and unseen: known bytes give away $`\Delta`$ and the share. The new parts lack any proof against adaptive or quantum adversaries.

The added assumption is LPN for a quasi-cyclic code with *regular* noise, noise that places one nonzero entry in each block of the vector. The problem has been studied, but ML-DSA's security does not assume it, which puts this machinery on rung 4a, other studied problems. MLWE comes in through the transfers, and ML-DSA's proof uses this lattice problem among others. The core keeps the assumption Glaze already makes, one of those problems at other parameters, and the engine that makes Glaze's coins keeps its own, also on rung 4a.

The noise weight of 136 nonzero entries may be too low for ML-DSA-65's level. We derived it from [published formulas](../../code/calc/variants/vole_lpn.py), with no table of parameters for this quasi-cyclic code to check it against. A table for other rings over fields of characteristic two shows a weight similar to ours for 128 bits [[Li et al. 2025](https://eprint.iacr.org/2025/169), Table 4]. If that table is relevant to our code, our weight does not reach ML-DSA-65's level, and since the costs in these formulas grow about linearly with the weight, a quarter more noise would not close the gap. A preprint revises such estimates downward on benchmark sets [[Kim, Kim, Lee, Lee 2026](https://eprint.iacr.org/2026/2563)]. The preprint's formula is stated for unstructured codes, and for our sizes it places one batch inside the range covered by the other published formulas.

Cheater identification is [a sketch](../../proofs/glaze-vole.md#open-problems). If a proof fails although its message bears a valid tag, which shows the coordinator left it unaltered, the failure identifies the cheater, but only to the verifier of that proof.

## Costs and comparison

Downloads are what shrink. For ML-DSA-87's verifier they are several times smaller than with Glaze's hash-based proof. For ML-DSA-65 the reduction is smaller, since there the preprocessing of the test ends up as the largest part of what a party receives. Uploads do not shrink. The pairwise form sends each partner a leaf and so uploads more, and the shared form saves just a little.

The downsides are structural.

- *The share does not survive cloning.* When two copies of a process draw on the same correlations, a partner learns the noise of a batch and reads the values under each leaf opened later. Glaze keeps only its key from one *pool* to the next, a pool being a set of attempts that Glaze prepares in advance. The correlation store is different: it lives on across pools, so memory is the only place it may be held.
- *Restarting means setting up again* with every partner. A cheater is able to impose a set-up on the pairs it belongs to, and a coordinator can impose one by holding up honest pairs until they give up.
- *Batches have a cap.* The cap, $`2^{62}`$ batches, permits [about 2<sup>61</sup> to just under 2<sup>64</sup> calls](../../proofs/glaze-vole.md#ideal-stores) at 17 signers, by the number of honest ones, fewer calls than Glaze's $`2^{64}`$. LPN security drops by one bit each time the number of calls doubles.
- *Blame stays local.* A bad or missing tag could have come from the coordinator. A false sum in Glaze's [link](glaze.md#signing) points at nobody.
- *The shared form calls for a stable signer set.* If any one partner goes silent, a batch stops for everyone.

These costs settle the comparison with [Glaze with commitments by one sample](glaze-lasting-samples.md), a design other than the one on this page. That design builds MACs of this sort from module-LWE and does without LPN. Its engine key is long-term, which for a fixed signer set releases Glaze from pools, and its store and its signer's records stay on disk. The result is short proofs without a new assumption or a store kept solely in memory.

Two other forms of Glaze stay with the hash-based proof because of what they assume. [Glaze on a ramp](glaze-ramp.md) builds on the standards alone, and [Glaze on oblivious transfer](glaze.md#preprocessing-by-oblivious-transfer) is grounded in ML-DSA's lattice problems. With proofs by vector OLE both would come to rest on other studied problems, so they borrow only the saving from the next section.

## Recomputing the challenge from one sum

The saving described here needs no new assumption, and it applies equally to Glaze's hash-based proof and to proofs by vector OLE. Because the coordinator sends the challenges in the forms considered here, a party must, when an attempt is called, recompute the challenge under which it computed its score. It could do so by fetching all the *cells*, each cell being one signer's rounded commitment padded with that same signer's one-time pad. The party needs nothing but the sum of these padded commitments, and a Merkle root binds that sum before any pad opens. [Joined Glaze](glaze-joined.md) makes this move. It is a form of Glaze whose hash-based proof is shorter and which adds no new assumption.

## Other approaches

Other techniques for shrinking the downloads fare worse.

- *Tossed coins.* Some coins of the hash-based proof come from a joint toss by the signers in place of hashing. That shortens the proof and adds rounds. [A tossed proof](glaze-tossed-proof.md) is the design built on this idea.
- *Correlations made only with oblivious transfer* add no assumption beyond ML-DSA's lattice problems, but they are costly for each call and each partner.
- *The same check in the head.* The prover itself generates the correlations, from seeds that it commits to. The proof is back to being public, and it is larger.
- *Splitting a proof among the verifiers* breaks down when only one verifier is honest.

## Related work

Checking a product at one point of a line is an idea from line-point zero knowledge [[Dittmer, Ishai, Ostrovsky 2021](https://eprint.iacr.org/2020/1446)]. QuickSilver [[Yang, Sarkar, Weng, Wang 2021](https://eprint.iacr.org/2021/076)] adapted it to small fields and to polynomials. Our coefficients are independent, the choice made in QuickSilver's section 4 and in [[Baum et al. 2023](../../references.md#voleith), section 6.2]. From [FAEST](https://faest.info/faest-spec-v2.0.pdf) (version 2.0, section 2.2) we borrow the triangular masks.

Our correlations derive from Wolverine [[Weng, Yang, Katz, Wang 2021](https://eprint.iacr.org/2020/925)], itself an extension of [Ferret](../../references.md#ferret). Their other models are Le Mans [[Rachuri, Scholl 2022](https://eprint.iacr.org/2021/1579)], [[Boyle et al. 2019](../../references.md#bcgikrs19)] and SoftSpokenOT [[Roy 2022](../../references.md#softspokenot)]. For the correlations from the set-up we apply Roy's check in the form that Baum et al. prove column by column (section 5.2). We use the LPN problem of [[Bombar et al. 2023](../../references.md#bccd23)].

The pairwise form, which puts one vector OLE on each ordered pair, has a close forerunner. [[Garillot, Kondi, Mohassel, Nikolaenko 2021](https://eprint.iacr.org/2021/1055), section 9] produce Schnorr signatures for $`N`$ of $`N`$ with all but one party corrupt, and give each ordered pair one designated-verifier proof. Nothing in their protocol makes the committed keys consistent across parties (the nonces go through an echo broadcast), and the answers get pairwise masks. [[Zhou, Zhang, Zhou, Ren 2025](https://eprint.iacr.org/2024/305), section 3.1] give a name to the form with plain two-party instances and credit it to Qiu, Yang, Yu and Zhou (ICICS 2022).

The shared form, in which one mask goes toward all partners, closely resembles [[Feng et al. 2024](https://eprint.iacr.org/2024/358), first version, sections 2.1 and 3.6, Theorem 2]. In that paper each EdDSA signer proves its nonce by vector OLE, with one vector toward all verifiers and no broadcast. That version finishes with a joint check and states that different values toward different verifiers are detected (section 4.2). The published version (PKC 2025) does the same. Our design has no such check, for the reason stated in [Consistency across verifiers](#consistency-across-verifiers). Our shared form uses the correlation of Zhou et al. (2025) with its consistency check taken out. Stripped of that check, it is the programmable vector OLE of Le Mans (Figure 22) on one seed. Our rule that a shared batch is closed at its first use comes from a functionality of Le Mans (Figure 4).

Proofs that give many verifiers one common verdict tackle a harder problem. [[Escudero, Polychroniadou, Song, Weng 2024](https://eprint.iacr.org/2024/997), section 1.1] make the prover's byte count independent of how many verifiers there are when a constant fraction of them is honest. When only one verifier is honest, the count is linear in that number. In section 5, Zhou et al. (2025) prove a bound for UC security: one-round proofs with all but one verifier corrupt need a broadcast channel. The bound applies to the proofs in Zhou et al., and to those of [[Duan, Yi, Chen 2026](https://eprint.iacr.org/2026/918)] as those authors describe theirs.
