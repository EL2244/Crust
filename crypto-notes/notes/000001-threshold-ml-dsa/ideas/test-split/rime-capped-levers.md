# Capped Rime with a centred row, chosen hash inputs and a third stage

Three changes described here raise the pass rate of an attempt in [Rime under two counts](rime-capped.md), referred to below as capped Rime. A fourth change, a third stage before the message, gives a saving that depends on an unproved premise. The starting point is that page together with [its form for any signer set](rime-capped-any.md).

With capped Rime, a small group can produce one ML-DSA-65 signature that unmodified FIPS 204 verification accepts. Every signer except one may be corrupt; the coordinator is untrusted; no helpers are involved. Each signer applies the rejection test to its piece of the response. Because the proof covers a bounded number of attempts (an attempt being one nonce used with one challenge), the key is retired at a cap, for instance $`2^{24}`$ signatures. Every party maintains two counters, one counting its attempts and the other the responses it has sent. Neither counter may ever be rolled back.

Because failed attempts consume almost all of the traffic, a higher pass rate means fewer bytes sent. Most of the gain among the three changes comes from the centred row. None of them moves the endpoints of capped Rime's proof. These are MLWE with continuous errors (ML-DSA's problems at other parameters) or, when the key pieces follow the standard distribution, the lattice problems of ML-DSA-65 itself; SelfTargetMSIS; and, for the mechanism, nothing beyond the standards. Before the message, a session needs three rounds, or four with the third stage.

## Attempts and hints

How wide the noise of an attempt may be is bounded by the hints. ML-DSA's HighBits splits the range of every coefficient of the commitment $`\mathbf{w}`$ into 16 intervals. There are 1,536 coefficients in $`\mathbf{w}`$, arranged in six rows of 256. A coefficient has the form $`2\gamma_2 j + r`$, with $`j \lt 16`$ its interval (its high bits) and $`r`$ its position within the interval. When a coefficient lies near an edge of its interval, it may cross into the neighbouring one. In that case the signature includes a hint for that coefficient, and a signature may carry only a capped number of hints.

Opening $`\mathbf{w}`$ before the message happens in two steps:

1. **Open** makes the positions of every coefficient public, while their intervals, the top bits of $`\mathbf{w}`$, remain closed until the message is bound.
2. **Refine** uses a second nonce to rework the coefficients closest to an edge; these are the refined coefficients.

A signer's response adds the shift $`c\mathbf{s}^{(i)}`$, the challenge times the signer's key part, to its nonce. A key check, run before signing, certifies that on uniformly random sets of refined coefficients the shift remains short.

A wider second nonce (within the limit that the hint cap sets) or a shorter shift makes an attempt pass more often. The three changes target these:

- centring one row of $`\mathbf{w}`$ allows wider noise in that row;
- fixing a coefficient of the challenge makes the shift shorter;
- choosing among several hash inputs prefers the ones that predict fewer hints.

## Centring one row before the top bits open

Using a reduced basis of a public lattice, one can compute an offset that brings one row of $`\mathbf{w}`$ near the centres of its intervals. Because a centred coefficient lies well away from both edges, that row can bear wide noise, leaving the hints to the remaining five rows. [Glaze](../test-hidden/glaze-centred.md) centres a row in this way, using a rule that reads $`\mathbf{w}`$ in full. When capped Rime needs the offset, however, the intervals have not yet been opened.

The positions suffice for the rule. Because $`q = 16 \cdot 2\gamma_2 + 1`$, multiplying a coefficient by 16 gives $`16r - j`$ modulo $`q`$, and up to an error below 16 the interval disappears. Accordingly the rule can be placed between Open and Refine:

1. In its request for Open, the coordinator names a public file containing the basis.
2. Once the positions have been made public, it names an index into that file, one of $`2^{16}`$.
3. The offset is determined by the file, the index and the positions of row 0, which is the row to be centred.

A malicious file controls where the coefficients of row 0 end up. For this reason, both the choice of refined coefficients and the scores used to rank them are computed from the remaining five rows, never from row 0.

The proof needs no test of what the file holds. Each signer only computes the file's name itself, from the bytes and under its key, and keeps to that file for the rest of the session. Since the key check certifies uniformly random sets of refined coefficients, the property that matters is that the file gives the coordinator no control over which coefficients are refined beyond its choice of an index. With row 0 of the honest signer's point held fixed, every index yields a single fixed offset while the remaining five rows stay uniform. The refined coefficients are consequently distributed as evenly as they would be with no offset. A poor file wastes attempts and responses but does no other damage.

The protocol fixes the point at which the file is named. If the coordinator names the file once the positions are open, it can push the refined coefficients out of the sets covered by the key check. If it names the file after the top bits have been opened, it can forge, as [in designs that open all of <b>w</b>](../test-hidden/fewer-attempts.md#centring-one-row-of-the-commitment). In addition, every party has to compute the rule identically, bit for bit; otherwise sessions fail.

A second, more demanding method achieves the same effect. Each signer draws its nonce with a reduced basis, which puts some coefficients in the middle of their intervals from the beginning, and sends those coefficients' four top bits and nothing more. Its traffic is [much the same](../../code/calc/variants/rime_levers_long_runs.py) as the centred row's, and the two approaches do not combine. This method lies beyond the scope of [the theorem on the three changes](../../proofs/rime-capped-levers.md#2-the-theorem). It cannot do without a lattice sampler that runs on secret values. Then there is the sampler's file, which must pass tests under every key it is used with; if it fails, the responses betray the key part. To take one case, if the rows of the file span only a sublattice, some coefficients of the nonce are multiples of 1,024, and every response makes the shift visible there. To guard against such files, a signer checks that the rows lie in the lattice of this key and share its determinant, that no coefficient of the nonce is listed twice and that the inverse of the basis has bounded entries. Each process runs these tests again on the bytes, forms the sampler's data itself and keeps one file from the first step of a session to the last. The sampler reads random bytes of its own, redraws with the chance that levels its weights and hides its centres, in time and cache too, and the rejection test reads the wide variance on the fixed coefficients. Dropping one of these rules gives away part of the key or an estimate of it, or hands the coordinator the refined set or bits of the challenge.<sup>[measured on a toy](../../code/calc/variants/capped_basis_inputs.py)</sup>

## Choosing among hash inputs

Each attempt in capped Rime hashes one input and receives one challenge. A hint can bring the verifier across an edge, though, so a coefficient close to one may be assigned either interval. Pushing a small number of coefficients of $`\mathbf{w}_1`$ over the edge closest to them produces more hash inputs, and each of these costs a fraction of a hint. We refer to these inputs as candidates.

The proof's simulator pins down its challenge at Open. A public rule is allowed to choose among candidates, subject to one condition: the simulator must remain able to program its challenge at the candidate that the rule will choose. Two rules meet this condition, and [the proof](../../proofs/rime-capped-levers.md#3-the-proof) covers both.

**Fixed coefficient.** A tenth of challenges, give or take, have constant term $`+1`$. Under this rule, $`2^d\mathbf{t}_1`$ is subtracted from the summed commitment, and the candidate taken is the first whose challenge $`c`$ has constant term $`+1`$ and for which $`c - 1`$ passes the public filters on challenges. With the verifier subtracting $`c\,2^d\mathbf{t}_1`$, the commitment has already absorbed the constant term of $`c`$. The response of each signer carries the shift $`(c - 1)\mathbf{s}^{(i)}`$, with 48 terms, down from 49. The rejection test, the charge for a response and the key check read $`c - 1`$ too: a test on $`c`$ leaves [part of the shift](../../proofs/rime-capped-levers.md#5-what-fails-without-each-rule) in every response, enough to estimate the key part. The term in $`\mathbf{t}_0`$ has 48 too, and that offsets the hints of the moved coefficients. The challenge is all the rule reads, so the simulator samples a challenge of this form beforehand and programs it in place of the first such challenge.

**Selection.** This rule sorts $`\mathsf{g}`$ candidates whose challenges have this form by how many hints each predicts, and a fresh hash, which reads the seeds that open the top bits, picks one of the $`\mathsf{k}`$ best. Each signer forms the candidates and the pick itself, and tests and answers the pick alone. The simulator programs its challenge at a randomly chosen one of the $`\mathsf{g}`$, which turns out to be among the best with probability $`\mathsf{k}/\mathsf{g}`$. Since a signer accepts on one attempt in $`M`$, the simulator needs to prepare a response $`\mathsf{g}/\mathsf{k}`$ times as often as that, but it cannot prepare more than one in any attempt. This limits selection to $`\mathsf{g}/\mathsf{k} \le M`$.

Both rules place extra hashing after the message. With a second coefficient fixed, there would be ten times as much of it.

## A third stage under a premise

Refine moves coefficients, leaving some farther from their edge and others closer to it. A third stage sends the first refinements in the clear. Before the message, it also inserts one more round, which gives a second refinement to whichever coefficients are now nearest to an edge. This makes room for wider noise at Open. Three grids are used for rounding, one more than before, and the top bits go unopened. The counters stay, and on the coefficients refined twice a response is tested and charged at the narrowest width. The new round runs a single time, with fresh draws reserved for it, on a second set of distinct coefficients: a set of fixed size contained in the first. Naming or refining a coefficient more than once opens several draws around one centre, and testing at the wider width leaves part of the shift in every response. Either is enough to estimate the key part.<sup>[measured on a toy](../../code/calc/variants/capped_stage_inputs.py)</sup>

In the two-stage proof, one step breaks. The corrupt signers pick their refinements once the first positions have been made public, and one honest refinement is narrow next to the sum of theirs, so it is they who choose the second set of refined coefficients, though before the challenge shows. The certification from the key check applies to uniformly random sets and tells us nothing about a chosen one.

In a row of the shift, each coefficient is read off a signed rotation of one shared polynomial. Because of this, a chosen set does little to the mean length of the shift, but the shift's tail becomes heavier than the tail the check certifies. Checking the worst set for each challenge would take this tail into account, at [a cost](../../code/calc/variants/rime_levers_costs.py) that eats nearly all of the saving.

That is why the saving is conditional on a premise: *on all but $`2^{-125}`$ of the keys that pass the check, no choice of the second set inside a uniform first set raises the certified tail by more than a fixed factor* (with values 1, 2, 4 and 16 in [the cost model](../../code/calc/variants/rime_levers_costs.py)). This premise is a statement about random polynomials in which no running time appears. It comes close to certifying a restricted isometry property, and we have not proved it. No theorem, then, covers the third stage. The factor is squeezed from both sides. It has to hold for the rare keys that pass the check, not just for typical ones, and the larger it is, the less there is to save.

## Savings and comparison

The figures of this section come from [a cost model](../../code/calc/variants/rime_levers_costs.py). The biggest cut in capped Rime's bytes comes from the centred row, and it cuts more as the group grows. The fixed coefficient trims a few per cent. In the largest groups the selection trims up to about a tenth.

For a fixed set of signers, capped Rime with the three changes sends less than [Glaze](../test-hidden/glaze.md) with the hash-based proof from Glaze's note. With up to nine signers this is true at [every cap priced](../../code/calc/variants/rime_levers_costs.py), and with eleven at caps up to $`2^{30}`$. The lead ends sooner over forms of Glaze whose signers send shorter proofs, such as [approximate norm proofs](../test-hidden/glaze-lean.md) and [the joined form](../test-hidden/glaze-joined.md). The lead over [shared proofs](../test-hidden/glaze-cheaper-parts.md) with a centred row is lost at high caps even with nine signers. At 13 and 17 signers Glaze sends less as the cap increases, because in Rime the number of attempts climbs steeply with the size of the group. In the model, with the factor at 4, which is likely too small for rare keys that pass the check, the third stage hardly moves these crossover points. In the form for any signer set it changes the bytes sent by $`-9`$ to $`+8`$%, raising them in some rows. [Graupel with tokens](../test-hidden/graupel-turns.md) is uncapped, and its mechanism needs more premises (rung 4b in [the ranking of assumptions](../ground/assumptions.md)). Against a fixed set it sends less at all but the smallest caps. The changes are worthwhile for small groups, when the mechanism must not stray far from the assumptions of ML-DSA, and when a key of capped lifetime is acceptable.

## Limits

The limits of [the fixed set](rime-capped.md#limits) and of [any set](rime-capped-any.md#limits) remain in force: the counters never roll back, and steps without approval use them up; a session stops when one party stays silent; aborts are not identifiable; one honest approval can lead to four signatures in a session, and to more in further sessions; the proofs are for classical queries only, and the strong form is not proved.

The changes bring three new limits:

- Unless the file is named before the positions are opened, the coordinator can steer which coefficients are refined.
- One of the two notions of forgery loses bits to the selection. This is forgery at a hash input for which the honest signer never sent an accept bit that was set, the bit signalling that its own test passed. For messages that the signer never approved, this loss does not arise. In both notions the selection also multiplies [the charge on attempts](../../proofs/rime-capped-levers.md#2-the-theorem) by $`\mathsf{g}/\mathsf{k}`$, which the parameters repay with a larger $`M`$.
- The third stage saves only under a premise that is still open. No run on sampled keys can test a claim about all but $`2^{-125}`$ of the keys. If the premise failed by more than the factor, the loss against an adversary whose chosen sets follow the hidden part of the key would grow correspondingly.

## Credit

Credit for the centred row and its file goes to [Glaze](../test-hidden/glaze-centred.md). The other sources of capped Rime are credited in [its page](rime-capped.md#credit).

Candidates, for the fixed coefficient and the selection. In adaptor signatures ([Esgin et al., 2020](https://eprint.iacr.org/2020/845)), a public image goes into the commitment and its preimage into the response. With the fixed coefficient, the key acts as the image. [SPHINCS+C](https://csrc.nist.gov/csrc/media/Events/2022/fourth-pqc-standardization-conference/documents/papers/sphincs-plus-c-pqc2022.pdf) hashes again until part of the digest is zero, and then dispenses with that part's opening (section 4.1). [Baum et al., 2024](https://csrc.nist.gov/csrc/media/Events/2024/fifth-pqc-standardization-conference/documents/papers/one-tree-to-rule-them-all.pdf) keep rehashing until the openings come out short (section 3). [Cramer et al., 1994](https://doi.org/10.1007/3-540-48658-5_19) simulate, across statements, challenge shares that are fixed in advance (Theorems 8 and 9). [BLISS-B](../../references.md#bliss-b) chooses the signs of its challenge (Algorithm 1). The simulator of [Fischlin](https://www.iacr.org/archive/crypto2005/36210148/36210148.pdf) draws all the hashes and programs the winner, and the one of [Katz and Wang](https://doi.org/10.1145/948109.948132) programs at a hidden bit (Theorem 2 in both).

Bases, for the centred row and the nonce drawn with a basis. The sampler is Klein's ([GPV](../../references.md#gpv08), section 4), with the levelling of [Brakerski et al., 2013](../../references.md#blprs13) (section 5.2). Nearest plane is due to [Babai](../../references.md#babai86), and running it on a stored basis follows [GLV](../../references.md#glv01) (section 4). [TALUS](../../references.md#talus) keeps nonces clear of edges (section 4.1), and [HILA5](https://eprint.iacr.org/2017/424) keeps coefficients near centres (section 3).

Stages, for the third stage. [Whitehouse et al., 2022](https://arxiv.org/abs/2206.07234) retrace one Brownian path (section 3), after Ligett et al.'s noise reduction (NIPS 2017), which in turn rests on [gradual release](../../references.md#khp17).

Tails, as work towards the premise of the third stage. That premise is a bound on the tail of the shift on a chosen set. The Hanson-Wright inequality bounds such tails for sparse vectors ([Zhou, 2019](https://arxiv.org/abs/1510.05517), Theorem 1.1; its Lemma 2.2, due to Rudelson, works with signs on a uniform set of fixed size), for dependent vectors with convex concentration ([Adamczak, 2015](https://arxiv.org/abs/1409.8457), Theorem 2.3) and uniformly over matrices ([Krahmer et al., 2014](https://arxiv.org/abs/1207.0235), Theorem 1.4). In each of them the constants are not given explicitly. [Bauerschmidt and Bodineau](https://arxiv.org/abs/1712.03676) and [Eldan et al.](https://arxiv.org/abs/2007.08200) formulate spectral conditions for Ising models (Theorem 1).

## Related pages

- [Capped Rime for a fixed signer set](rime-capped.md)
- [Capped Rime for any signer set](rime-capped-any.md)
- [The centred row in Glaze](../test-hidden/glaze-centred.md)
- [Lower bounds under a cap](../../proofs/lower-bounds/reject-capped.md)
