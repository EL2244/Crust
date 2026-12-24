# Glaze with a pooled pick

The *pooled pick* is a variant of [Glaze](glaze.md) in which one nonce is paired with many challenges and a secret-shared point on a line decides which challenge is answered. Familiarity with Glaze is assumed.

In Glaze, an *attempt* consists of one nonce and one challenge. It is accepted with probability $`e^{\theta}`$ divided by a constant. The attempt's *score* $`\theta`$ is the log-ratio from rejection sampling, and its *weight* $`e^{\theta}`$ has mean one. For the acceptance probability to stay at or below one, the constant must cover a score nine standard deviations out. The effect is that almost every nonce is discarded to allow for a tail that hardly ever occurs.

The pooled pick avoids provisioning for this tail nonce by nonce. A nonce can be paired with many challenges at no extra cost, and a sum of many weights fluctuates a great deal less than one weight does. Accordingly, the weights of a nonce's challenges are laid end to end along a line, and a secret point is drawn on it. The challenge answered is the one whose interval contains the point. A signature now needs a handful of nonces, compared with many in Glaze. The trade-off lies in the number of rounds. The point is found by a search over secret-shared values, and each step of that search has to wait for a MAC check.

## Selecting a challenge on a line

The message enters ML-DSA's hash together with $`\mathbf{w}_1`$, the commitment $`\mathbf{w}`$ rounded into cells. If a coefficient of $`\mathbf{w}`$ lying near a cell edge is moved into the adjacent cell, the result is a different $`\mathbf{w}_1`$ and, with it, a different challenge. In this way one nonce has $`K`$ challenges $`c_1, \dots, c_K`$. Challenge $`k`$ comes with a score $`\theta_k`$ and a weight $`W_k = e^{\theta_k}`$.

An interval of length $`W_k`$ is allotted to challenge $`k`$, and these intervals are laid end to end along a line whose length $`R`$ is public. The *boundaries* are the ends of the intervals. A point $`u`$ is drawn uniformly on the line. The probability that $`u`$ lies in interval $`k`$ is $`W_k/R`$, in exact agreement with the weight that rejection sampling requires, regardless of the other weights. A point beyond the last interval leaves the nonce unanswered.

For instance, weights of 1.2, 0.5 and 0.8 on a line of length 5 put the ends of the intervals at 1.2, 1.7 and 2.5, and the point selects the three challenges with probabilities 0.24, 0.10 and 0.16. The other half of the draws leave the nonce unanswered.

The selection is exact if the intervals do not run past the end of the line. $`R`$ has to cover the sum of the $`K`$ weights. It does not have to cover $`K`$ times the largest one. The gain lies here. The constant now covers a sum, which is tightly concentrated, and no longer a single weight with a heavy tail.

A nonce has more challenges than are needed, and a public rule must decide which $`K`$ of them are used. Two such rules are considered.

- The *plain rule* applies a public test to each challenge, collects those that pass into blocks of $`K`$, and takes the first block to pass a second test. The challenges it selects do not depend on anything else.
- The *ranked rule* uses the challenges expected to need the fewest hints. Hints are the corrections carried in an ML-DSA signature wherever $`c\mathbf{t}_0`$ moves a coefficient across a cell edge. The rule orders every challenge by $`c\mathbf{t}_0`$, using the key's single $`\mathbf{t}_0`$. It has no connection to [the ranked pick](glaze-ranked-pick.md), whose ranking is hidden.

The selection has to be computed in secret, for once a response is released, the score of any other challenge is a noisy linear equation in the key. To that end, the weights, the boundaries and the point $`u`$ are secret-shared among the signers. Each signer contributes an input to the point, and only the chosen $`k`$ is revealed. This raises two problems, which are the subject of the next two sections. The shared scores must be correct even when parties cheat. The selection also requires exponentials, which are expensive to compute on shares.

## Proving the latents before the message

The only input to a party's score is its *latent* $`\mathbf{g}`$, 256 values that the party draws before anything else.

Glaze proves the score that is used and none of the others, and the proof comes after the message. A cheater is free to send any score in an attempt that is never called. Glaze's answer is padding: each padded score has a public distribution, and what the cheater sent has no bearing on it. If a nonce had many challenges, the scores' joint distribution would have to be public as well, and securing that took up part of the gain of [the ranked pick](glaze-ranked-pick.md#a-covariance-that-depends-on-the-tuple).

The pooled pick uses few nonces, few enough that all of them can be checked before any message arrives:

1. A party commits to an index for every value of every latent.
2. The index is then shifted by a joint coin.
3. The shifted index selects a thin *shell*, one of $`2^{44}`$ intervals of equal probability under the normal distribution, and the value has to lie inside that shell.

The shifted index is uniform for every possible commitment. Even a cheater's values are then normally distributed, except for their position inside their shells. Every party gives one hash-based *batch proof*, which covers all the nonces of a *pool* for one signer set.

Next, every party multiplies its latent by its secret ring element $`\kappa`$ and inputs $`\kappa\mathbf{g}`$ to the MPC under MACs. In Glaze a score is the inner product of $`\mathbf{g}`$ and $`\kappa c`$. This is the same as the inner product of $`\kappa\mathbf{g}`$ and the public challenge $`c`$, and the score for any challenge is then a public linear form in shared values.

One MAC key serves a whole pool, and every check opens under a fresh mask, since two openings under one mask give this key. A check covers all earlier openings of its nonce. A *verdict* (the public outcome of a comparison) opens only under a [cover](cover.md) from such a check, so it shows only if all earlier openings were correct. With that, every score is correct, and its distribution is allowed to stay hidden. Padding becomes unnecessary, the variance of a score shrinks with it, and parties send no proof after the message.

The MACs are produced by the ring-LWE [preprocessing engine](preprocessing-engine.md), or at lower cost by vector OLE, which adds LPN to the assumptions. Both belong to rung 4a.

## Envelope and exact test

The line requires the weights $`e^{\theta_k}`$ as shares. An exponential on shares is expensive, while a square is cheap. Squaring a shared value $`x`$ works through a random mask $`r`$ whose square is already shared: one opens $`d = x - r`$, after which $`x^2 = d^2 + 2dr + r^2`$ is linear in the shares.

Interval $`k`$ instead gets a slightly greater length $`P_k`$, which is the value at the score of a polynomial of degree 4 lying above the weight. Evaluating this *envelope* takes two squarings for each challenge. Inside interval $`k`$ the initial segment, of length $`W_k`$, accepts and everything after it refuses (Figure 1). Locating the point proceeds in two stages.

1. *Search.* Comparing $`u`$ with the shared boundaries about $`\log_2 K`$ times finds the interval $`k`$ that contains it. These verdicts can safely be public, because $`k`$ determines which path the search takes.
2. *Exact test.* Whether $`u`$ lies in the accepting segment is decided by one comparison and one exponential, the latter computed for this $`k`$ only.

Where most scores fall the envelope stays near the weight, so refusals by the exact test are rare.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/glaze-pooled-line-dark.svg">
  <img src="../../figures/glaze-pooled-line.svg" width="640" alt="Above: on a logarithmic scale the weight of a challenge is a straight line in its score, and a polynomial of degree 4 lies over it up to the cap. Below: six intervals with the lengths of this envelope lie on a line of length R, each with its weight shaded, and a secret point falls in the shaded part of the fourth.">
</picture>

Figure 1. Top: up to a cap on the score the envelope stays above the weight, and lies close to it where most scores fall. Bottom: a secret point on the line picks a challenge, and the interval of that challenge accepts in its initial segment and nowhere else. The first interval starts just above zero. The six intervals are for illustration, and their refusing segments are drawn wider than they are in practice.

### Key-independence of refusals

Since $`k`$ is already revealed whenever the exact test refuses, the probability of a refusal must be independent of the honest key. That probability is proportional to $`P_k - W_k`$ averaged over the honest latents.

The score has the form $`\theta_k = \xi_k - v_k/2`$, in which $`\xi_k`$ is linear in the latents and $`v_k`$ is the variance of $`\xi_k`$. Both are split into an honest part and the cheaters' part, $`\xi = \xi^{\rm h} + \xi^{\rm c}`$ and $`v = v^{\rm h} + v^{\rm c}`$. Ignoring rounding, $`\xi^{\rm h}`$ is centred normal with variance $`v^{\rm h}`$. The average of the weight $`e^{\xi - v/2}`$ over $`\xi^{\rm h}`$ is $`e^{\xi^{\rm c} - v^{\rm c}/2}`$, in which only the cheaters' part appears. The envelope must preserve this property.

Raw powers lose it. The mean of $`\xi^2`$ over $`\xi^{\rm h}`$ is $`(\xi^{\rm c})^2 + v^{\rm h}`$, and once scores stop being padded, $`v^{\rm h}`$ varies with the honest key. The mean of $`\xi^2 - v`$ is instead $`(\xi^{\rm c})^2 - v^{\rm c}`$, which does not.

Hermite polynomials make this correction at all degrees. Two of them are $`\mathrm{He}_2 = \xi^2 - v`$ and $`\mathrm{He}_4 = \xi^4 - 6v\xi^2 + 3v^2`$. Once the honest part is averaged out, each is the same polynomial in the cheaters' part and the cheaters' variance. The weight transforms in the same fashion. The envelope is expressed in Hermite polynomials so that every outcome has a probability independent of the honest key, up to a small deficit of mass that the security argument deals with.

### Sharing the variance

The Hermite terms involve $`v_k`$, so it too must be shared. As a sum of $`\lVert\kappa c_k\rVert^2`$ over the signers, $`v_k`$ is a linear form in the coefficients of each $`\kappa^2`$, and these coefficients are shared once per pool. At degree 4, $`v_k^2`$ enters as well, and the products of the summed coefficients are shared to supply it.

The envelope must also lie above the weight, up to the cap on the score, at every value that $`v_k`$ can take, and this is only possible if the range of these values is known. The *spectrum* of a polynomial consists of its squared magnitudes at the roots of $`X^{256} + 1`$. The dealer runs a key check that puts public caps on the mean, the spread and the maximum of the spectrum of each $`\kappa`$, and the batch proof re-proves those caps. Any mean below its cap is filled up to the cap, and the batch proof forces the mean to equal this public value. The caps and a public filter on the challenges confine $`v_k`$ to a known range, and the envelope is fitted over the full range.

### Comparisons

In the search, a comparison opens the masked distance from $`u`$ to a boundary. Two more openings compare this value with the mask's top sixteen bits, which are kept secret. They rely on [the quadratic character](../test-opened/gyre-helped.md#packed-preprocessing) and go through the digits in order, starting from the least significant. For each digit, a public table lists an affine form in the mask's bits and the carry. That form is a square modulo the prime precisely when the comparison holds on the bits read so far. Each form is multiplied by a precomputed secret factor before it is opened. The first of the two openings carries no information. The second is delayed until after the MAC check and reveals only the verdict.

Close to a boundary, the comparison can be wrong by an offset known to the cheaters. Each interval has a small margin in its refusing segment that absorbs this offset. Having no such margin, the exact test reads [49 bits](../../proofs/glaze-pooled-pick.md#rules-on-kits). A coarser grid would make the accepted mass $`W_k`$ plus a constant, which is not proportional to $`W_k`$.

## Protocol

The pool and the commitments come before the message.

1. *Pool.* The signer set runs the engine for masks, bits and products. Each party commits to its indices. After the coin toss, each party proves its latents and puts them under MACs.
2. *Commit and reveal,* unchanged from Glaze. Each party next derives the $`K`$ challenges locally.
3. *Scores.* The shared boundaries come from two openings per challenge, opening each squaring once.
4. *Search.* A first comparison tells whether $`u`$ lies past the last interval. If it does, the parties go on to the next nonce; if not, the search finds $`k`$. With distances computed modulo a prime, a very long sum of intervals could wrap around and look short. The *guard*, a coarser comparison run in parallel with the first step of the search, excludes this.
5. *Exact test.* The exponential opens the masked score of challenge $`k`$, under a cover from a check of its own, so that it shows only for the true $`k`$. One comparison then outputs one hidden bit, which is opened under a [cover](cover.md): a mask that cancels only if all earlier openings were correct.
6. *Answer.* The responses are encrypted under keys that open only if all openings were correct and the bit is one.

## Security argument

From the batch proofs, the simulator extracts the cheaters' latents. Nonce by nonce, it samples the outcome (a pass at $`k`$, a refusal at $`k`$, or termination without a selection) from the key-independent probabilities above. For a pass it samples the response, solves for the honest commitment and programs the hash, as Glaze's simulator does. The other openings are uniform, each under its mask.

These probabilities are exact apart from missing mass, which arises where a weight is longer than its interval or where the intervals together exceed the length of the line. The choice of $`R`$ makes this deficit tiny. Most of it is small relative to the probability of the outcome, and the argument accounts for it as it occurs. Glaze's device of tilting the coin takes care of the rare large part.

Here the two rules part ways. Under the plain rule the challenges depend on nothing else. This independence lets the deficit be bounded for every key, and the simulator samples each nonce all in one step.<sup>sketch; bound computed on rows of [ML-DSA-65](../../code/calc/variants/pooled_pick_bound_1.py) and [ML-DSA-87](../../code/calc/variants/pooled_pick_bound_3.py)</sup> The plain rule comes with a longer line.

The argument supporting the ranked rule is only a sketch. Because that rule ranks every challenge by $`c\mathbf{t}_0`$ under the one $`\mathbf{t}_0`$ that the key has, the challenges have a common component, which cheaters can line up with their latents. A public cap on the spectrum of $`\mathbf{t}_0`$ constrains this effect without ruling it out, and some keys fail the cap. [An estimate](../../code/calc/variants/pooled_pick_renyi.py) puts the reduction's loss at roughly one bit. For ML-DSA-65 that loss uses up all of [Glaze's margin over a stock key](glaze.md#security): unless the key is made slightly wider, the design there sits below a stock key's level. With the ranked rule, the size of $`R`$ is set in [a model of correlated scores](../../proofs/glaze-pooled-pick.md#limits), which gives an average over challenges rather than a bound. For the large part of the deficit, no bound independent of the key is known. Beyond a sketch, the rejection loop required by the simulator has not been worked out.

The argument leans on several small protocol rules, which [the proof lists in full](../../proofs/glaze-pooled-pick.md#rules-and-what-they-guard). Four are listed here, each with what happens if it is dropped.

- The first interval starts slightly above zero. Through their inputs to $`u`$, the cheaters can push up the start of its range. If the first interval begins two steps of $`u`$'s grid too low, the first challenge's accepted mass is its weight minus a constant the cheaters know, and the key leaks through the responses to that challenge.
- The guard runs only on nonces that continue. Revealing its verdict on nonces whose point lies beyond the last interval would make the outcomes depend on the key.
- A MAC check hashes the sums that it tests. It takes a linear combination of the openings' errors, with coefficients hashed from the reported sums. A check that skips hashing those sums lets cheaters choose errors that cancel, and a false opening passes.
- A cover's keys are never detached from their mask. A correct check has the value zero and is opened under a mask, so its opening reveals the mask. Keys that could be split off from their mask and reused later would cover nothing, letting a false opening pass.

## Setting and cost

The threshold is $`T`$ out of $`N`$, with $`T \le 17`$. All signers but one are statically corrupted, the coordinator is untrusted, and the key is dealt for a list of signer sets. Verification uses the ML-DSA-65 verifier as standardised, or else the ML-DSA-87 verifier with [Rime-87's key](glaze-87.md#two-keys), of widths $`(1.0, 0.663)`$, at the security level of ML-DSA-65. The core assumptions are Glaze's, MLWE with a Gaussian secret (rung 3) and SelfTargetMSIS; the MPC machinery is placed on rung 4a.

The pooled pick improves most on [Glaze](glaze.md) where shares are long. That is the case for smaller keys, which store less and thereby leave each signer a longer remainder to hide, and for ML-DSA-65 with many signers. [Graupel](graupel.md) needs more computation and a large table. In exchange, by [a count of its kits](../../code/calc/variants/pooled_pick_costs.py), the pooled pick sends more bytes and uses many more rounds than Graupel does.

## Limitations

Because each comparison waits for a MAC check, a signature needs [dozens of rounds](../../proofs/glaze-pooled-pick.md#protocol) after the message, whereas [Glaze](glaze.md#cost) and [unaided Moulin](moulin-unaided.md) need five to seven. Spending more bytes can win back some of these rounds: sending a check in the same round as an opening, widening the search (which adds slightly to the reduction's loss), combining the exact test's digits in a tree rather than a chain, and letting several nonces enter the first comparison in parallel.

Each pool belongs to one signer set and is kept in memory. Each signer keeps on disk a count of its starts, which is never set back. With either rule, the key fixes one file of its [centred row](glaze-centred.md) for each parameter set. The dealer is responsible for generating and testing the file, because no step of the protocol does so, and a poor file leaves that parameter set unusable for the lifetime of the key. The ranked rule additionally requires that the file come from the dealer, as the argument for that row does not extend to a file chosen by the adversary.

Honest parties do not detect a false opening once a pool has passed its checks. A coordinator can drain the pool this way, and no cheater is identified.

Cloning a process does more damage here than it does in Glaze. A clone that answers twice leaks its share. One that repeats a single round of a check betrays the MAC key, and from that point no test holds.

$`R`$, the length of the line, still grows exponentially in $`T`$ times the width of a share. The pooled pick shifts this factor from nonces to challenges without removing it.

Under the ranked rule the argument takes Glaze's replicated key, so [smaller keys lie outside it](../../proofs/glaze-pooled-pick.md#limits). No context string other than the empty one is supported. The ranked rule has no key generation and no fixed-point sampler. Adaptive corruption, quantum queries and strong unforgeability are sketched for the plain rule only, with a dealt key, in [a hardened form](glaze-pooled-hardened.md). That form also tolerates cloned processes as long as each pool has one signer that is honest, is never cloned and never repeats its draw. The arguments for cloning, adaptive corruption and quantum queries need altered versions of the protocol and a premise on calls, itself only sketched: each call is a function of its inputs, and its timing reveals no more than its verdicts and the positions of refused words. The quantum-query case further needs an assumption on the engine that has not been proved for this program.

## Related work

Work on sampling:

- Iterative rejection sampling [[Gärtner 2024](../../references.md#gartner24), section 3] lets one uniform value choose among shifts of a lattice nonce or abort, for one signer and two shifts.
- In [Shuttle](../../references.md#shuttle) (section 3.3), one uniform value is tested against a union of intervals with density ratios as their endpoints.
- [Ensemble rejection sampling](../../references.md#ensemble-rs) chooses among many proposals by weight, with a bound that varies with the other weights (sections 2.1 and 2.2).
- The envelope and the exact test select by upper bounds and accept by the exact ratio, which is [Devroye's](../../references.md#devroye86) modified composition method (section II.4.3).
- Behind the key-independence of refusals lies the mean of a Hermite polynomial over one summand, which is Corollary 2.17 of [Ta, 2015](https://arxiv.org/abs/1311.4999).

Work on multiparty computation:

- Searching shared prefix sums of exponentials under an honest majority is done in [Eigner et al., 2014](https://eprint.iacr.org/2014/482) (section 4).
- [TOPCOAT](../../references.md#topcoat) merges two parties' first messages into many challenges, subject to local tests.

Full credit for these, and for the sources of the shells, comparisons, masks and MACs, is given in [the protocol's write-up](../../proofs/glaze-pooled-pick.md#credit).

The pooled pick joins these into one secret-shared selection, and the stock verifier accepts its signatures.
