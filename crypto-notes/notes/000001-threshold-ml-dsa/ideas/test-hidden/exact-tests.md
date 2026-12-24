# Secret rejection tests with open high bits

We describe a threshold ML-DSA signer that opens the high bits of every attempt while performing all of FIPS 204's rejection tests in secret. We explain why opening the high bits is secure under that condition, set the approach beside earlier ones, and discuss what it costs in rounds. For background, see [ML-DSA for threshold designers](../ground/mldsa.md) and [the proof recipes](../ground/proof-recipe.md).

Most threshold signers for ML-DSA compute the hash in the clear. The parties open $`\mathbf{w}_1`$, the high bits of the commitment, derive the challenge $`c`$ themselves, and leave only the tests and the response on shares. Here an *attempt* means one nonce paired with one challenge. With this approach the high bits of every attempt become public, whether the attempt is accepted or rejected. A standard signer, which is simply FIPS 204, keeps them private.

The design we study, the *exact signer*, opens $`\mathbf{w}_1`$ like those signers, yet keeps every FIPS 204 test secret. With the tests secret, a simulator can produce a rejected attempt without knowing the key, and opening $`\mathbf{w}_1`$ then poses no danger. This observation appears in [Quorus 2.0](https://eprint.iacr.org/2026/3044) (2026) by [Bienstock, de Castro, Polychroniadou, Shah and Takahashi](../../references.md#quorus-2).

The exact signer is a circuit for any MPC mechanism that can add, multiply and open shared values. In runs that no party aborts, its signatures follow FIPS 204's distribution exactly. Its security reduces to the unforgeability of the standard signer, in the form that the proofs for ML-DSA use, where all of $`\mathbf{t}`$, the public vector, is published. That places the design on rung 1 of [our classification of assumptions](../ground/assumptions.md), the standards themselves: it introduces no new lattice assumption.

## Information revealed by a rejected attempt

Both $`\mathbf{w}_1`$ and the challenge $`c`$ computed from it are public during an attempt. The secret tests assign each coefficient one of three verdicts: pass, fail, or pass with a hint. The overall verdict, and how many hints were set, can be derived from these verdicts in the clear.

The side on which a failing coefficient failed is never opened. The response is opened only when every coefficient passes and at most 55 hints are set. The *ideal attempt* is the name we give to the functionality that makes exactly this public and nothing else. It is the target that the MPC mechanism must realise and the view that the proof must simulate. On Gyre's mechanism, the security proof for the textbook circuit reaches this ideal attempt under static or adaptive corruption ([proof](../../proofs/gyre-programs.md#4-secret-tests-on-the-engine)). Its forgery bound holds with actively malicious parties and a corrupt coordinator, and completing an attempt in spite of false shares needs an honest coordinator and $`T`$ honest members who hold approvals and respond in time (see [Limitations](#limitations)). Other mechanisms must each come with a proof that they realise the ideal attempt.

This looks dangerous at first. The nonce $`\mathbf{y}`$ determines the vector $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, and 6,144 of that vector's bits are in $`\mathbf{w}_1`$. Where coefficients fail depends on $`c\mathbf{s}_1`$ and $`c\mathbf{s}_2`$, both of which involve the key. Each rejected attempt seems, then, to offer a noisy equation in the key.

## Simulation of rejected and accepted attempts

Rejected and accepted attempts are handled differently in the proof. Rejected ones are simulated without the key, while accepted ones come from a standard signer and are inserted into the simulated transcript.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/exact-splice-dark.svg">
  <img src="../../figures/exact-splice.svg" width="640" alt="Two strips of five attempts. In the real one a hidden nonce gives four rejected attempts and one signature. In the simulated one each rejected attempt is a uniform draw that reads no key, and the accepted one comes from a standard signer.">
</picture>

Figure 1. The simulation needs no key for rejected attempts and takes the accepted attempt from a standard signer. The marked dots are the failing coefficients.

### Rejected attempts

The nonce's 1,280 coefficients have 20 bits each, for a total of 25,600 bits, and a rejected attempt reveals roughly a quarter of them. By analogy with the leftover hash lemma, a random linear map that is partially revealed to this degree should be close to a fresh uniform draw.

Hence the simulator samples afresh. It chooses a response $`\mathbf{z}`$ uniformly from the nonce's range, together with a uniform vector in place of $`\mathbf{w} - c\mathbf{s}_2`$. Hashing the high bits of that vector gives a challenge, and running the standard's tests on both vectors gives the verdicts of an ideal attempt. The hints depend on $`c\mathbf{t}_0`$, where $`\mathbf{t}_0`$ is the low part of $`\mathbf{t}`$; this is public because all of $`\mathbf{t}`$ is. As input the simulator takes the message, the hash and $`\mathbf{t}`$, and nothing secret.

Here is why the key does not show in the failing positions. The key moves each coefficient of the response by no more than $`\beta = 196`$. A coefficient fails near one of the ends of its range. Under any shift, exactly 393 of the nonce's $`2^{20}`$ values fail. The key decides which values fail but not how many. The low bits of $`\mathbf{w}`$ behave the same way within each rounding cell.

Consequently, if $`\mathbf{w}`$ were uniform and independent of $`\mathbf{y}`$, the real and simulated views would be identical. The vectors $`\mathbf{w}`$ and $`\mathbf{y}`$ are linked only through $`\mathbf{w} = \mathbf{A}\mathbf{y}`$, and we bound this dependence by [Fourier analysis](../../proofs/exact-tests.md#4-one-view). We fix $`\mathbf{w}_1`$, which also fixes $`c`$. For every coefficient of $`\mathbf{y}`$ and of $`\mathbf{w}`$, the view now specifies the interval containing it, namely whether it passes or fails and its position within its rounding cell. We expand the condition on $`\mathbf{w}`$ in terms of frequencies $`\mathbf{v}`$. The zero frequency recovers the independent case. Each nonzero frequency contributes the product of two exponential sums, taken over the intervals of $`\mathbf{w}`$ at $`\mathbf{v}`$ and over the intervals of $`\mathbf{y}`$ at $`\mathbf{A}^\top\mathbf{v}`$ respectively.

The key and the challenge act only by shifting intervals. Since a shift multiplies an interval's exponential sum by a phase and leaves its modulus unchanged, the key and the challenge drop out. This leaves a quantity $`\varepsilon(\mathbf{A})`$ that is a function of the matrix only. A single attempt lies at distance at most $`\varepsilon(\mathbf{A})/2`$ from the simulation. Averaged over a uniform matrix, $`\varepsilon(\mathbf{A})`$ is below $`2^{-395}`$.<sup>[proof](../../proofs/exact-tests.md#5-the-mean-over-a-uniform-matrix), [Lean](../../lean/LowerBounds/Exact/Main.lean#L48 "LowerBounds.Exact.random_expand")</sup> Matrices with small $`\varepsilon(\mathbf{A})`$ will be called *typical*. In the standard, $`\mathbf{A}`$ is expanded from a seed $`\rho`$ with SHAKE128, and for that function typicality is an assumption, comparable to the min-entropy of $`\mathbf{w}_1`$ in the published proofs of ML-DSA ([Kiltz, Lyubashevsky and Schaffner](../../references.md#kls18); [Barbosa et al.](../../references.md#barbosa23)).

### Accepted attempts

Because an accepted attempt of the exact signer is a pass of the standard's signing loop on a uniform nonce, the reduction queries the standard signer and inserts its answer. The obstacle is the rate. An inserted signature must occur with the frequency at which one real attempt passes, whereas the standard signer keeps looping until it signs. A coin toss determines when the reduction queries, and it queries at most once per attempt.

### Result

For every hash function and every $`\mathsf{ExpandA}`$, from a forger against the exact signer that starts $`Q_s`$ ideal attempts one obtains a forger in the game against the standard signer with all of $`\mathbf{t}`$ public. This holds for ordinary and for strong unforgeability, with a loss of $`\mathbb{E}_\rho\min(1, Q_s\varepsilon(\mathbf{A})/2) + Q_s2^{-299}`$.<sup>[proof](../../proofs/exact-tests.md#2-results), [Lean](../../lean/LowerBounds/Exact/Main.lean#L21 "LowerBounds.Exact.unforgeable")</sup> Since the reduction programs no hash value, it applies to SHAKE256 unmodified, for a standard signer that samples its key and nonces. Moving to a derived key and derived nonces means either modelling the hash as a random oracle or leaving it fixed. The latter introduces pseudorandomness terms for SHAKE256 and terms for the bounds on the samplers' loops. A [further result](../../proofs/exact-tests.md) (Corollary 3) takes $`\mathbf{t}_0`$ out of the public key once more, and in exchange needs more signing queries and a second assumption about SHAKE256.

## Related approach: noisy commitments

[Quorus](../../references.md#quorus) and [Beskar](../../references.md#beskar), threshold signers published earlier, use a different method to make rejected high bits safe. Both set $`\mathbf{w} = \mathbf{A}\mathbf{y} + \mathbf{e}_w`$ with a small error $`\mathbf{e}_w`$, which makes $`\mathbf{w}`$ an MLWE sample that a simulator may sample uniformly. Two additional MLWE instances are required (Quorus, Theorem 1), and the resulting distribution departs slightly from the standard one.

[Trilithium](../../references.md#trilithium) leaves the signer unmodified and opens $`\mathbf{w}_1`$ under a rounding assumption. It additionally offers a variant that uses Quorus's noise. Quorus 2.0 and the simulation above show that neither the noise nor that assumption is needed to open $`\mathbf{w}_1`$.

The situation differs for designs that [open all of <b>w</b>](open-commitment.md). Since all of $`\mathbf{w}`$ carries more bits than the nonce, the argument does not extend to it, and such designs add a second nonce.

## Cost of the online test

At first sight, secret tests after the challenge are costly, because every one of the 2,816 coefficients has to be compared with a bound, either the end of the response's range or the edge of a rounding cell. Yet the MPC holds the nonce before the message arrives, and $`c\mathbf{s}`$ shifts no coefficient by more than 196. Hence the norm test of a coefficient is in doubt only when the coefficient lies at most 196 from its bound. This makes the post-challenge test a *narrow test*, one that depends on a single small unknown.

Among published signers, [Beskar](../../references.md#beskar) stores the narrow test as a masked table prepared in advance, and [Triptych](../../references.md#triptych) garbles one short comparison instead.

One proposal for [a circuit that costs less](../../code/calc/gyre/exact_small_runs.py) shapes the nonce so that its few coefficients that approach a bound occupy secret positions chosen before the message. Following the challenge, the circuit opens the low part of $`\mathbf{w} - c\mathbf{s}_2`$ under a 14-bit mask set aside for that opening and no other. It does so only after every honest party agrees on the message, the earlier openings and the masks. Were a mask used for two values, the openings would betray the key or bits of that mask. An opening makes each value known up to a *window*, no more precisely, and the circuit runs a comparison only when a bound falls inside that window. Opening the low part up to a window in this way conveys more than the ideal attempt does. For that reason the circuit needs a bound specific to it, and no proof of that bound is known. [A script](../../code/calc/gyre/exact_window.py) computes the three statistical terms the bound would contain, the largest being about $`2^{-158}`$ per attempt. [The single-scalar test](one-scalar-test.md) also trims the work after the challenge, but it achieves this by changing the distribution of the nonce.

In addition, the number of hints has to be tested before $`\mathbf{z}`$ is opened. If a signer opened an attempt that needed more than 55 hints, it would reveal a triple $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ of hash, response and hints that a standard signer never outputs ([the bound](../walls/rung-one-costs.md#statistical-closeness-to-the-standard-signer)).

## Comparison with Gyre

The obvious point of comparison is [Gyre](../test-opened/gyre.md), which runs its test on the response [in public](../test-opened/wrapped-response.md) behind short masks. Relative to Gyre, secret tests achieve the standard distribution and need no MLWE term for the masks of each attempt.

Their pass rate is also slightly higher, because Gyre's public test is conservative: [its filter](../test-opened/gyre-reduction.md#the-acceptance-condition) rejects some attempts that would produce a signature.

Secret tests do, however, add rounds. Comparisons and hints now follow the challenge, and every multiplication after the challenge uses up a preprocessed value together with one more opening. A mechanism that executes attempts sequentially incurs these rounds on each attempt. [Yedoma](yedoma.md) runs the standard's tests on a seed-based mechanism in which each gate costs one bit. The published [SHIELD](../../references.md#shield) goes further by also evaluating the hash inside the MPC, so that nothing but the verdicts is opened before acceptance.

## Public tests and the standard distribution

An intermediate design retains public tests while eliminating Gyre's MLWE term. [Gyre with band opening](../test-opened/band-opening.md) uses wide masks, which hide a rejected attempt statistically, and relies only on the standard signer and a typical matrix. Its responses never take the outer 511 values at each end of the standard's range, however, and so its distribution is not the standard one.

For a class of public tests this cannot be avoided. A public test cannot tell on which side of a bound a masked value close to that bound lies, and it must either thin out the edge of the distribution or let some values cross the bound. [The bound](../walls/rung-one-costs.md#statistical-closeness-to-the-standard-signer) makes this precise. It covers public tests on wrapped values, with hidden masks uniform on at least nine consecutive integers and a pass rate of at least 0.13. Under these conditions it shows that signatures within $`2^{-11.5}`$ of the standard distribution must sometimes contain a triple $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ that no standard signer outputs.

For black-box reductions that do not program the hash, the only other approach to the exact distribution known to us is [three parties on cells](../test-opened/exact-on-cells.md). It opens a mask completely wherever a test remains undecided.

## Limitations

- The reduction ends in a standard-signer game that reveals $`\mathbf{t}_0`$, and removing it requires one more premise. The simulation is close only for a typical matrix, which for SHAKE128 must be assumed. No party may choose $`\rho`$, and the message has to be fixed before $`\mathbf{w}_1`$ is opened.
- The argument considers static corruption and a classical forger, and in it every attempt is one step. [Two lemmas that are not machine-checked](../../proofs/gyre-programs.md#3-the-textbook-circuit-is-good) widen it to attempts that a party aborts and to quantum forgers. For the textbook circuit on Gyre's mechanism, [Theorem B in that document](../../proofs/gyre-programs.md#4-secret-tests-on-the-engine) also reaches adaptive corruption. The deterministic signer, an externally supplied $`\mu`$ and other parameter sets are out of this argument's scope. In Lean and for one signer, [note 000007](../../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) takes in all three parameter sets, for a view with none of our hint bits and by a reduction that programs the hash.
- Against actively malicious parties, the textbook circuit is [proved](../../proofs/gyre-programs.md#4-secret-tests-on-the-engine) on Gyre's mechanism and on no other. On that mechanism, multiplication triples are prepared beforehand. The forgery bound survives a corrupt coordinator. For false shares sent after the message to be discarded and the attempt to complete, there must be an honest coordinator and $`T`$ honest members that hold approvals and answer on time. The proof covers neither garbled variants nor circuits with inner products. With other mechanisms, [the textbook circuit](../../specs/exact-circuit.md#3-the-circuit-over-an-arithmetic-black-box) sets out the duties in outline. Each opening and each product after the message must wait for agreement and a check, and openings ahead of it need one view and tested dealings. Eight attacks recover the key, each targeting the absence of one duty ([attacks](../../code/calc/security/attacks-exact-tests-duties.py)).

Bienstock, de Castro, Polychroniadou, Shah and Takahashi prove the statistical simulation of rejected attempts in Quorus 2.0. [The textbook circuit](../../specs/exact-circuit.md) specifies the exact signer under generic MPC and credits its other sources. See also [Gyre's reduction](../test-opened/gyre-reduction.md) and [Yedoma](yedoma.md).
