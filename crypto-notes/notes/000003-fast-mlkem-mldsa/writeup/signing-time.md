# Timing of signing

The addresses that ML-DSA key generation and signing access and the branches they take depend on a small number of values derived from secrets. Here we argue that these values leak nothing beyond $t=As_1+s_2$, a value that the security proof of the scheme already takes to be public, including $t_0$, even though $t_0$ is stored in the private key. For the theorems that the code leaks nothing else, see [SOUNDNESS.md](../SOUNDNESS.md#permitted-leakage). Apart from $\rho$, lengths and the placement of the buffers, the leakage is the following.

- Each attempt leaks its commitment hash $\tilde c$, and thereby its challenge $c$, via the challenge sampler and via the addresses of the loads that feed the products with $c$.
- Every attempt leaks which polynomial of $z$ or $r_0$ is the first to fail its check, and, if the attempt is accepted, the signature. An attempt that passes these checks thus leaks whether it also passes those on $ct_0$ and on the number of hints.
- Parsing an encoded key leaks which polynomials of $s_1$ and $s_2$ are in range. For a generated key, every one of them is.
- Key generation leaks which half-bytes the sampler for $s_1$ and $s_2$ rejects.

The [Dilithium specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf) (version 3.1, §5.5) takes the same position on the first two items. Its code leaks which condition failed, and even the coefficient at which it did. The specification argues that, provided $H$ is a random oracle and $w_1$ has high min-entropy, the challenges of rejected attempts carry no information about the key.

For a generated key, we show that an observer who chooses the messages has a view that can be simulated from $\rho$ and $t$. We model the SHAKE functions as random oracles to which the observer makes classical queries, and take $w_1$ to have min-entropy $\alpha$. The simulation can fail to be exact only if the observer queries an oracle at one of the secret inputs named below, or two of these inputs coincide. The argument is on paper, and [signing.py](../code/tools/signing.py) checks its identities and counts numerically.

The argument is direct and keeps $w_1$ of rejected attempts hidden. Note 000007 of this repository has a Lean proof of a wider result, covering a signer that also shows $w_1$ and the failing positions; [a later section](#relation-to-note-000007) relates the two.

## The masks

Masks are expanded from $\rho''=H(K\|rnd\|\mu)$ and a counter that takes no value twice within a call. As long as the observer guesses none of $K$, $\rho''$ and the seed $\xi$ of the key, the coefficients of $y$ are uniform and independent, across attempts and calls alike. A call that reuses $\mu$ and $rnd$ reproduces the view of the earlier call.

## The challenge

The challenge is expanded from $\tilde c=H(\mu\|w_1)$. Each query to $H$ made before an attempt is at $\mu\|w_1$ with probability at most $2^{-\alpha}$. Barring such a query, $\tilde c$ is a fresh uniform string, independent of $y$ and of the key, and we are free to draw it first and program $H$ afterwards. In what follows, $c$ is fixed before $y$.

The entry of $H$ belonging to a rejected attempt can now be dropped, provided the observer does not query it later. All that the observer has seen of $y$ is one of $k+\ell+1\le16$ reasons for rejection, and a query thus hits the entry with probability at most $16\cdot2^{-\alpha}$. Both steps follow the proof of [Barbosa et al.](https://eprint.iacr.org/2023/246), and [Devevey et al.](https://eprint.iacr.org/2023/245) also analyse the entries of rejected attempts.

## The check on $z$

Fix $c$ and $s_1$. Every coefficient of $cs_1$ lies in $[-\beta,\beta]$, and a coefficient of $y$ is uniformly distributed over the $2\gamma_1$ values in $(-\gamma_1,\gamma_1]$. Of the values a coefficient of $z=y+cs_1$ can take, $2(\gamma_1-\beta)-1$ are accepted, and each of these arises from exactly one value of $y$. It follows that, for any $cs_1$, the coefficients pass independently with probability $p=(2(\gamma_1-\beta)-1)/2\gamma_1$, and a $z$ that passes is uniformly distributed over the accepted values. This is exact. It presupposes that $s_1$ is in range, and that is why keys out of range are refused.

## The check on the low bits

Let $w_0=\mathrm{LowBits}(w)$. The code tests $`|w_0-cs_2|<\gamma_2-\beta`$ on every coefficient. Provided $`|cs_2|\le\beta`$, this test is equivalent to the FIPS 204 test on $r_0=\mathrm{LowBits}(w-cs_2)$, and if it passes, the high bits of $w-cs_2$ are $w_1$.

The code reaches this check only after $z$ has passed. Since $w-cs_2=Az-ct$, the outcomes of the check depend only on $z$, $c$, $A$ and $t$, as do the bound on $ct_0$, the hints and, if the check passes, $w_1$.

## The simulation

The simulator computes $A$ from $\rho$, and $\mu$ from the public key and the message. Fresh randomness $rnd$ makes each call new. In the deterministic variant the simulator replays its output if $\mu$ repeats. It handles a new call by making at most 1,024 attempts, each proceeding through the steps below.

1. Sample $\tilde c$ uniformly, output it and derive $c$ with the oracle. If the challenge sampler reaches its bound, the call ends.
2. Let each of the $\ell$ polynomials of $z$ pass with probability $p^{256}$. If one fails, output the index of the first and start the next attempt.
3. Sample $z$ uniformly from the accepted values and compute $r=Az-ct$. If a polynomial of $\mathrm{LowBits}(r)$ fails, output the index of the first and start the next attempt.
4. Compute $ct_0$ and the hints $h=\mathrm{MakeHint}(-ct_0,\,r+ct_0)$. If either check on them fails, start the next attempt.
5. Program $H(\mu\|w_1)=\tilde c$ for $w_1=\mathrm{HighBits}(r)$, as the security proof does (appendix B of the specification), and output the signature $(\tilde c,z,h)$.

The two preceding sections imply that $\tilde c$, the outcome of an attempt and, if it is accepted, $z$, $h$ and $w_1$ are jointly distributed as in the signer.

## Order of the checks

The simulation relies on $z$ being checked first. In ML-DSA-65 a polynomial of low bits fails approximately twice as often as a polynomial of $z$ (0.175 versus 0.092). [Zheng et al.](https://arxiv.org/abs/2306.01989) propose checking the low bits first, a change that would save 2 to 4% of the signing time ([data](../bench/results/ideas.tsv)). The outcome of each such check would then be visible even in attempts where $z$ fails. If $w$ is uniform modulo $q$ and independent of $y$, the counting argument carries over: each coefficient passes with probability $m(2(\gamma_2-\beta)-1)/q$ for $m=(q-1)/2\gamma_2$, regardless of the value of $cs_2$.

In the signer $w=Ay$, and replacing it by such a $w$ in what these checks show takes a statistical lemma. Note 000007 compares the distribution of $w_1$ and the failing positions with its counterpart under such a $w$, and bounds the statistical distance by a quantity whose mean over a uniform $A$ is at most $2^{-426}$, $2^{-551}$, and $2^{-551}$ for the three parameter sets respectively; [note 000001](../../000001-threshold-ml-dsa/proofs/exact-tests.md#4-one-view) proves a bound of this kind for ML-DSA-65 (Lemmas 6 and 7, with the mean in Theorem 2). The index of the first failing polynomial is a function of the failing positions under either order, and hence the unforgeability theorem of note 000007 applies to both. The order is therefore a choice. Checking $z$ first forgoes the 2 to 4% but keeps the simulation exact without needing this lemma.

## The samplers

The entries of $s_1$ and $s_2$ are read from streams expanded from the secret seed $\rho'$, and these streams are used for nothing else. The half-bytes of these streams are independent and uniform. The 15 values accepted for $\eta=2$ represent each of the five coefficients three times, and the nine accepted for $\eta=4$ represent each coefficient once. The coefficients are therefore uniform given the pattern of rejections, so the pattern is independent of $s_1$ and $s_2$. The simulator samples it directly.

## From the leakage to the trace

For the fixed Keccak permutation, $\tilde c$ and $z$ all but determine the mask and $s_1$. In that setting, it is of limited value that the trace of a call, meaning its branches, addresses and operands of variable-time instructions, is a function of the leakage. Hence the theorems are [stated for every function](../SOUNDNESS.md#assembly-targets) $f$ on states in place of the permutation. In them, one trace function, fixed before $f$, gives the trace from the arguments, the leakage, and the sponge states of the hashes that expand $\rho$ and each $\tilde c$. The samplers consume a few blocks of each, and an observer who has access to $f$ can derive these states from the leakage. If $f$ is a random permutation, the sponge is indifferentiable from a random oracle ([Bertoni et al.](https://doi.org/10.1007/978-3-540-78967-3_11)), the padding keeps sponges of different rates independent ([Theorem 3 of their later paper](https://eprint.iacr.org/2011/499)), and the simulation of the leakage extends to a simulation of the trace.

The trace function receives every state of each such sponge, namely $f^n$ of the absorbed state for every $n$, and under a random permutation these orbits are long enough to pass through states of secret hashes. Nothing is lost, because $f$ need not be a permutation. A run, with the precomputation of its key, permutes few states, so it is equally a run under the function that agrees with the permutation on these states and is constant on all other states. Under that function the orbits contain only the states squeezed by the run and the constant, and the secret hashes can be reprogrammed. This step is not proved in Lean. The claims do not state that the trace function is efficiently computable, a property that a reduction requires. For the [version in portable C](../SOUNDNESS.md#the-portable-target), no theorem relates the traces under every $f$ to the traces of its files linked into one program.

## Relation to note 000007

[Note 000007](../../000007-verified-ml-dsa/README.md#simulating-rejected-attempts) proves unforgeability for its transcription of FIPS 204, which bounds the loops and refuses the empty $M'$ for ML-DSA-87. With SHAKE as a random oracle under classical or quantum queries, the transcription is unforgeable under MLWE and SelfTargetMSIS, with MSIS for the strong form, for all three parameter sets, many keys and $rnd$ chosen by the adversary. This holds when key generation shows $t_0$ and which half-bytes are accepted, and every attempt shows $\tilde c$, $w_1$, the positions of all failing coefficients of $z$ and $r_0$ and, if there are none, $z$ and $h$ (for ML-DSA-44, the result of the checks on $ct_0$ and the hints, and $z$ and $h$ only if they pass). The simulation of rejected attempts is statistical, on average over $A$. The game covers keys generated from fresh uniform seeds and used by nothing else, and leaves out HashML-DSA and verification on $\mu$.

A [second theorem](../../000007-verified-ml-dsa/lean/bridge/Reveals.lean) computes, from this view and the streams that expand each $\tilde c$, the leakage that our [Lean specifications of the functions](../SOUNDNESS.md#contracts) permit for key generation and for signing with generated, encoded keys. It applies to these specifications, with Keccak's round function held fixed, and has two exceptions: the final 32 of the 544 bytes in every stream for $s_1$ and $s_2$ and, for ML-DSA-44 and -65, the calls where a challenge needs between 257 and 272 bytes. The remaining steps to our code are argued there on paper, one of them for classical adversaries only.

## Limits of the argument

The identity $w-cs_2=Az-ct$ presupposes $t=As_1+s_2$. Generated keys satisfy it, but the code does not check it for encoded keys.

The argument protects the key and not the message: the leakage includes the accepted signature, against which a holder of the public key can test a guess of the message.

The argument assumes that a rejected attempt leaks nothing else. Key recovery follows quickly from many rejected $z$, each paired with its $c$ ([Zhou, Wang, Sun and Yu](https://eprint.iacr.org/2025/214)), and also from noisy information on $cs$ collected over many signatures ([Bronchain, Azouaoui, ElGhamrawy, Renes and Schneider](https://eprint.iacr.org/2023/1545)). The first attack draws on power traces, the second on simulated leakage or faults. [Karabulut, Alkim and Aysu](https://eprint.iacr.org/2022/494) recover the signs of rejected challenges from single power traces. This removes $\tau$ bits from the entropy of $c$, but the authors do not go on to recover a key from the signs. Where such traces can be recorded, an attacker who knows $c$ has one step fewer to take, and our approach to computing $cs$, by [adding shifted bytes of $s$](arithmetic.md#windows), is as exposed as any other method of multiplying by $s$. Devices in such a setting need masking, and [Azouaoui et al.](https://eprint.iacr.org/2022/1406) classify the intermediate values of signing according to whether they must be kept secret.

Physical probes are not the only way data can leak. Data-dependent prefetchers ([GoFetch](https://gofetch.fail/)) and frequency scaling ([Hertzbleed](https://www.hertzbleed.com/)) allow software on servers and laptops to observe values, and here, as with physical probes, a known $c$ tells the attacker what to look for. The secret values from rejected attempts reside in the signer's scratch memory, in registers and in the stack frames of routines. These are [cleared](../code/README.md#clearing) before the call returns, within the limits stated on that page, and nothing but an accepted signature is written to the caller's buffer.
