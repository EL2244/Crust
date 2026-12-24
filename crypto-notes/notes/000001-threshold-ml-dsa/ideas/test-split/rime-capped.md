# Rime under two counts

*Rime under two counts* is a variant of [Rime](rime.md) for keys that sign a bounded number of times. The question it studies is how far the signers' own rejection tests can go when the key ends after a fixed number of signatures. A fixed set of $`T`$ signers all sign each time ($`T`$ of $`T`$), and the comparisons below take groups of seven to seventeen signers. All signers but one may be corrupt, the coordinator is not trusted and no helper is present. The verifier runs FIPS 204 exactly as published, at ML-DSA-65 with one key, and signing calls on hashes, with no other machinery. When keys are long-term, the limit that matters is [the lower bound for local nonces](../walls/local-nonces.md), which concerns signers that test the nonces they draw.

In Rime each signer holds a short piece of the key that only it knows, and tests the response it produces. An attempt is a nonce paired with a challenge. The product $`c\mathbf{s}`$ of the challenge $`c`$ and the key piece $`\mathbf{s}`$ is the shift, and a signer's response is its nonce plus that shift. The test rejects responses that would reveal the shift. Under a long-term key the test must be strict. Few attempts then pass it, and the count of attempts behind each signature climbs fast as the group gets larger.

A key whose use comes to an end can afford a looser test. If the key has a cap of $`Q`$ signatures, each response is allowed to leak a bit more, and each signer's test may let more attempts through. The design gives each party two capped counts, of the responses it has given and of the attempts it has made. It departs from Rime in three places, each taking up one section:

1. separate counts of responses and of attempts;
2. the error left by rounding the commitment, taken as a second nonce, with the commitment rounded in two stages before the message;
3. at small caps, a test that looks at part of the shift and leaves the rest untested.

Among the designs compared below that tolerate all but one corrupt signer without a helper and whose machinery is grounded in the standards or in ML-DSA's lattice problems, and setting aside forms that fix or centre places by a reduced basis, this design sends the fewest bytes for up to 13 signers at the caps compared. [The comparison](#assumptions-and-comparison) comes from [a cost model](../../code/calc/variants/rime_capped_costs.py).

## Counting responses and attempts

The security argument may fix one honest party and treat all the others as corrupt, as every party signs. Masks and pairwise keys are unnecessary, and the signers send their responses in the clear.

Accept bits go first, the order used in [Rime with accept bits first](rime-shorter.md#accept-bits-before-responses). A signer reports, attempt by attempt, whether its test passed, and not until then does the coordinator ask for the response to one attempt that all signers accepted. In Rime's argument the coordinator is allowed to ask for all responses whose accept bit is set. A signer sets many of these bits in the course of a signature, and the argument ends up paying for many responses with each signature.

The response count gets rid of that factor. Over the key's lifetime a party releases $`Q`$ responses at most, however many attempts it accepted.

The attempt count deals with the coordinator's choice. The coordinator may pick the accepted attempt whose challenge shifts the key piece most, and there the test errs most. Capping attempts puts a bound on the pool it picks from.

The two counts let the argument split its charge for leakage into two parts. A response costs what it reveals of the key piece, measured as a Rényi divergence. The argument sets a threshold on that cost. Each of the $`Q`$ responses is charged at the threshold. Each attempt, answered or not, is charged only the amount by which its cost would go over the threshold.

The second charge is driven by the rare challenges that make the shift long: the far tail of how the shift's length is distributed over challenges. The key check in Rime bounds only moments of that length, and those say little about the far tail. That is why each party samples the tail. At key generation it draws many random challenges, counts how many give long shifts, and redraws its key piece if that number is too high. No rate below about $`90/n`$ can be certified by a sample of $`n`$ challenges: at rate $`p`$ the sample shows no long shift with chance about $`e^{-pn}`$, which falls to $`2^{-130}`$ only at $`pn \approx 90`$. Shifts rarer still fall to a public test on the challenge, which bounds the tail averaged over keys. From the average comes a bound on the probability that a drawn key has a heavy tail, and from the sample a bound on the probability that such a key passes. The two bounds multiply. A key that passes this check is screened.

## Rounding error as the second nonce

A signer commits to $`\mathbf{A}\mathbf{y}`$, the image of its nonce $`\mathbf{y}`$. The signature retains only the high bits $`\mathbf{w}_1`$, which locate each coefficient in one of the 16 cells of HighBits. In ML-DSA, the discarded low bits already function as a second nonce that remains secret. Rime first adds noise $`\mathbf{y}'`$ to the image and then discards 13 bits of each coefficient. This rounding consumes room in the signature's hints without hiding anything.

Signers in this design add no noise. A signer instead rounds every coefficient of $`\mathbf{A}\mathbf{y}`$ randomly onto a grid of roughly 500 points modulo $`q`$, weighting the nearby points by a Gaussian. The resulting rounding error is the second nonce. The total weight is slightly larger near a grid point than between two of them. To compensate, the signer redraws its nonce with a chance that levels this total, which takes [one to seven draws per nonce](../../code/calc/variants/rime_capped_integers.out) on the specified rows.

The wider the second nonce, the better it hides the shift. The hints constrain its width only close to the cell edges. This is why the commitment is rounded in two stages, both of which precede the message:

1. The sum of all signers' grid points is opened under wide noise. For every attempt, the coordinator names one of $`2^{16}`$ offsets that the parameters fix, to steer the sum away from the cell edges. A free offset would let it choose the coefficients refined in the next stage, and the key check covers only uniform choices. The only check each signer makes is that the offset's score (the expected number of hints) is below a bound.
2. The signers refine the approximately 200 coefficients closest to an edge, rounding them again on a finer grid with noise of about half the width.

This leaves the second nonce with two widths: wide in most coefficients, narrower in the refined ones. For an unchanged number of bytes, the nonce that the test faces is on average wider than a single width would permit.

Were the refinements not fixed beforehand, a cheater who had seen the first stage could pick its refinements so as to position the sum, and thereby choose $`\mathbf{w}_1`$ before the message. Preventing this adds no bytes. The grid step is picked to divide the cell, which makes the index of a grid point split into four top bits, identifying one of the 16 cells, and a position within that cell. Positions are added modulo the cell, and any carry from them changes only the top bits. Since steering and refining depend on positions only, the top bits remain closed until the message has been bound. In every coefficient that is not refined, $`\mathbf{w}_1`$ equals the honest signer's top bits plus a vector fixed before those bits open, and the hash input remains fresh.

This design gives up one feature of Rime. In Rime, every attempt can choose among eight challenges. Here, part of the image is already open before that choice is made, and the simulation no longer covers it. Each attempt is therefore left with a single challenge.

## Testing part of the shift

A key piece drawn wider needs no test at all for up to [roughly 2<sup>22</sup>/<i>T</i>](../../code/calc/variants/rime_capped_costs.py) signatures, because the nonce is enough to drown the shift (the public filters on challenges, the counts and the budget described below stay in force). [Whiteout](../test-skipped/flooding.md) works the same way. Past that point, the signer tests only a portion of the shift, an idea that [gains too little for long-term keys](rime-shorter.md#share-estimates). The test cancels a fixed fraction of the shift, and accepted responses stay centred on the rest of it. Every response is then a noisy observation of the key piece. This makes it a hint as understood in [Hint-MLWE](../ground/assumptions.md#rungs-3-and-4-other-parameters-and-other-problems), not to be confused with the hint inside a signature. Every party tracks the cumulative precision (inverse variance) of these observations and stops once that total reaches a budget. The untested fraction shrinks as the cap grows, and [the rows](../../proofs/rime-capped.md#5-constants-and-rows) for $`2^{30}`$ signatures, like those on pieces from the standard's distributions, test the whole shift.

In the argument, every one of these hints is answered from a single noisy copy of the key piece, whose precision equals the budget. The problem lies in timing. Each attempt's response is fixed by the simulator at the first opening, before the coordinator has chosen which attempt to answer. The simulator therefore cannot limit its use of the copy to the attempts that end up answered.

Slots resolve this. A noisy copy can be divided into noisier parts with precisions that add up. Each session sets aside a small number of slots. Each slot holds one part, with enough precision for the largest charge that any attempt in the slot could incur. Every attempt in a slot uses the same part, and no more than one of them gets answered. The answered attempt is charged what it actually needed, and any precision it leaves unused goes back into the budget.

## Assumptions and comparison

The core of Rime under two counts depends on the hardness of MLWE with continuous Gaussian errors, an instance whose distributions differ from the standard's. Alternatively, with key pieces drawn from the standard's distributions, it depends on the hardness of the lattice problems underlying ML-DSA-65. Either way, SelfTargetMSIS is needed. For the machinery, which comprises hashes and Rime's key generation, the standards suffice.

The comparison takes in designs that, like Rime, tolerate all but one corrupt signer without any helper, and whose machinery relies on the standards or on ML-DSA's lattice problems. Forms that fix or centre places by a reduced basis are left aside, here and in the next paragraph. In [the cost model](../../code/calc/variants/rime_capped_costs.py), Rime under two counts on Gaussian pieces sends fewer bytes than any of the others at all three caps compared, $`2^{20}`$, $`2^{24}`$ and $`2^{30}`$, for groups of up to 13 signers. With 17 signers it does so at caps as far as $`2^{23}`$. Its bytes climb more steeply than theirs, both in the cap and in the group size.

Outside that class, [Glaze](../test-hidden/glaze.md), whose machinery takes another studied problem to be hard, [transmits less](../../code/calc/variants/rime_capped_costs.py) with 13 signers once caps pass $`2^{20}`$, with 17 once they pass $`2^{19}`$, with 9 only once they pass $`2^{37}`$, and with 7 at no cap up to $`2^{50}`$. [Graupel with tokens](../test-hidden/graupel-turns.md) does without a count and [sends less](../../code/calc/variants/rime_capped_costs.py) once caps pass $`2^{18}`$ to $`2^{20}`$. But its table is large, and no reduction is known for the premise underlying its machinery.

Two related designs extend the idea. [A second form](rime-capped-any.md) serves any $`T`$ of $`N`$. Its shares are longer, and the piece that the argument hides is shared among up to $`N - T + 1`$ honest signers, each keeping its own counts. It suits small groups, and Glaze overtakes it as groups grow. [Earned responses](rime-earned.md) replace both counts with a credit held in memory, in a short-lived form proved for $`2^{44}`$ attempts of each party.

## Lower bounds on attempts under a cap

That leaves the question of the fewest attempts that any argument under a cap could allow.

The common local test accepts with the ratio of two densities, truncated at 1. With an error probability of $`1/Q`$ allowed for each response, this test runs in few attempts. Over the cap as a whole, however, that error erodes the security level by many bits.

Any argument that preserves the level, shedding only a few bits, is limited by two facts:

- It must take a Rényi step of high order, in which the cost of the mass cut off by the test is proportional to that mass, not to its square.
- When a Gaussian key splits exactly into a hard part and a remainder (as in Hint-MLWE), responses are able to tilt the distribution of the key, much as a shifted mean does, but have no means of cutting off its tail. Hints are therefore limited to paying for a test of part of the shift.

[A lower bound on attempts](../../proofs/lower-bounds/reject-capped.md) is stated for a class of arguments with these properties:

- they use [local nonces](../walls/local-nonces.md) on equal pieces;
- they split a Gaussian key in this way;
- they lose two bits;
- they cover nearly every key piece;
- they have a stateless simulator that does not read $`\mathbf{t}`$.

This bound forces far more attempts than [the bound on proofs that price the leak as hints](../../proofs/lower-bounds/reject-gap.md#2-proofs-that-price-the-leak), but fewer than this design takes ([counts of the bounds](../../proofs/lower-bounds/reject-capped.md#4-counts), [counts of the design](../../code/calc/variants/rime_capped_costs.py)). The design itself does not belong to that class: it uses screened keys, stops on reaching the precision budget, and gives its second nonce two widths. Hence the bound suggests the design's cost without bounding it. A bound for screened keys is [open](../../proofs/lower-bounds/reject-capped.md#5-what-the-bound-leaves-out).

## Limits

- Counts, and with them the total of precision, must never roll back. On disk a party writes them before the reply that spends them leaves. A party restored from an old state, or from its seed with fresh counts, restarts its counts, which lets the key leak through one more full cap. With enough of these restarts the key piece is revealed. At most one process runs at a time, and a process starts only after every earlier one has ended for good.
- Parties track their counts independently, each either on a disk that is never restored or by a clock that the network cannot set. A party that loses its counts on disk thereby ends the key, for its seed no longer restores the right to sign. Where a clock is used, a restart forfeits whatever has accrued, counts accrue only until an end date that the group sets, and a restart after that date ends the key.
- A single fault is enough to reveal a key piece. A cloned session reveals one, as it does in Rime. The same is true of a single fault that skips a nonce, even when no party is corrupt, because responses go out in the clear and are not tested before they leave. Key generation is also unguarded, so [one fault there](../../specs/rime-capped.md#10-what-the-caller-must-ensure) can reveal the key piece, or loosen or skip the key check.
- A party loses its say if its key generation is cloned or repeated. Because sessions carry no masks or tags, one corrupt party together with a dishonest coordinator can cancel that party's key piece, after which the others sign without it. Should this happen to every honest run, only the corrupt parties hold the key.
- Every party must answer, and one silent or lying party stops every session. A party that accepts and then withholds its response spends the others' counts, and so can end the key. Anyone who can reach a party can spend its count, since the steps before the message need no approval, so the transport must authenticate coordinators and ration those steps.
- One approval can yield four signatures in a session, and more in further sessions, since no step uses it up. A message counts as approved once one honest party has approved it. Requiring approval from all honest parties multiplies the argument's bound by their number.
- The samplers read $`\mathbf{A}\mathbf{y}`$, which must not be visible through timing or cache behaviour.
- Aborts are not identifiable: the coordinator names a party only for a reply that echoes its request and fails a test, and the name is no proof for others. [The proof](../../proofs/rime-capped.md) covers static corruption (adaptive corruption at the loss of a factor $`T`$) and classical queries, and neither the strong form nor [bound sessions](../../proofs/rime.md#69-bound-sessions). It takes the accuracy of the samplers as a premise and reads Rime's proof of key generation beyond five parties. The key check errs with chance at most $`2^{-124}`$ per key. Anyone can force new runs of key generation, and each doubling of their number costs a bit.

## Credit

Rejection tests run by the signers themselves have appeared in multisignatures with aborts since [El Bansarkhani and Sturm, 2016](https://doi.org/10.1007/978-3-319-48965-0_9). [Damgård et al., 2021](https://eprint.iacr.org/2020/1110) apply them to the $`N`$ of $`N`$ case, with attempts in parallel (section 3.2). [*Finally!*](https://eprint.iacr.org/2025/872) uses them on short pieces, [*Mithril*](https://eprint.iacr.org/2026/013) for the unmodified verifier, sized to $`2^{50}`$ queries (section 3.5 of the USENIX version), and [*Pebble*](https://silencelaboratories.com/papers/pebble-normal-threshold-ml-dsa.pdf) with Gaussian nonces.

Charging mainly for the answers that are released and little for the attempts that are only checked comes from the sparse vector technique of Dwork et al., Roth and Roughgarden, and Hardt and Rothblum (as described by [Cohen and Lyu, 2023](https://arxiv.org/abs/2302.11044), section 1). Composition of Rényi costs that depend on earlier answers follows [Feldman and Zrnic, 2020](https://arxiv.org/abs/2008.11193). [Ogryczak and Tamir, 2003](https://doi.org/10.1016/S0020-0190%2802%2900370-8) compute a sum of the largest costs by charging $`Q`$ responses at a threshold plus every excess over it (Lemma 1 and the program after it).

Deterministic checks on $`c\mathbf{s}`$ at key generation are common. [*qTESLA*](https://eprint.iacr.org/2019/085) is one example. A public test on the challenge resembles [*LaBRADOR*](https://eprint.iacr.org/2022/1341), which rejects challenges by operator norm (section 2). Sampling the tail rather than bounding it follows [Rubinstein and Aldà, 2017](https://arxiv.org/abs/1706.02562), who sample a sensitivity (Theorem 15).

The secret low bits of ML-DSA follow [Bai and Galbraith, 2014](https://eprint.iacr.org/2013/838). Rounding with Gaussian weights is due to [Gentry, Peikert and Vaikuntanathan, 2008](https://eprint.iacr.org/2007/432) (section 4), who build on Klein. Our rounding of each coefficient follows [Peikert, 2010](https://eprint.iacr.org/2010/088) (section 4.1). [Brakerski et al., 2013](https://arxiv.org/abs/1306.0281) prove that the rounded point is close to uniform and that the error is Gaussian on its coset (proof of Lemma 3.5). They also compensate for the uneven sum of weights by a redraw (section 5.2), and our signer does the same. [Lyu, Liu and Ling, 2024](https://eprint.iacr.org/2024/714) use a Gaussian quantization error as the noise in encryption.

Narrower noise drawn on the same Brownian path as the wider noise reveals no more than the last release, which makes refining with narrower noise safe ([Koufogiannis, Han and Pappas, 2017](https://arxiv.org/abs/1504.00429), section 4.1 of the journal version; [Whitehouse et al., 2022](https://arxiv.org/abs/2206.07234), section 3). A lower bit may be public while the top bit stays uniform ([Peikert, 2014](https://eprint.iacr.org/2014/070), Claim 3.1). For this reason positions may be opened while the top bits stay closed. [*TALUS*](https://arxiv.org/abs/2603.22109v5) retains only nonces that clear the cell edges (section 4.1). Like this design, it also keeps $`\mathbf{w}_1`$ committed until the message is fixed, so that cheaters cannot choose it (sections 7.1 and 7.2).

For a secret that is used once, [Wang, Lai and Liu, 2024](https://eprint.iacr.org/2023/826) let the accepted response depend on the shift (Theorems 4.1 and 4.4), following the subset rejection of [Lyubashevsky, Nguyen and Seiler, 2021](https://eprint.iacr.org/2020/1448). The untested start and the partial test here combine rejection and flooding over time, as [Devevey et al., 2022](https://eprint.iacr.org/2022/1249) do (section 6). Hints combine additively in the precision sum, as they do in [Kim et al., 2023](https://eprint.iacr.org/2023/623) (Lemma 7).

In [Smith and Thakurta, 2022](https://arxiv.org/abs/2210.17520) (proof of Theorem 1), a single noisy copy answers adaptive Gaussian queries. [Hwang et al., 2026](https://eprint.iacr.org/2026/1585) reduce adaptive hints to MLWE. A slot reserves the largest charge and pays the actual one. [Rogers et al., 2023](https://arxiv.org/abs/2306.13824) do this for steps in sequence (Lemma 6.2).

See also: [Rime](rime.md), [this design for any <i>T</i> of <i>N</i>](rime-capped-any.md), [further options for it, among them a centred row](rime-capped-levers.md), [caps for other designs](../across/longer-caps.md), [the lower bound on attempts](../../proofs/lower-bounds/reject-capped.md).
