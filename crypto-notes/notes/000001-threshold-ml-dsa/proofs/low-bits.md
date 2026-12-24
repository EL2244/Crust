# Publishing the low bits of an ML-DSA key

An ML-DSA public key contains only the high part $`\mathbf{t}_1`$ of $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2 = 2^d\mathbf{t}_1 + \mathbf{t}_0`$, whereas a threshold signer typically publishes $`\mathbf{t}`$ in full. Consequently, a reduction from such a signer to ML-DSA arrives at a game in which the forger knows $`\mathbf{t}_0`$ as well, which is not the standard's game. We show below that a forger in this game gives a forger in the standard's game, at the price of extra signing queries on random messages and the time of a solver, under the premises listed below. The reduction gathers signatures, derives $`\mathbf{t}_0`$ from them and invokes the forger a single time. The forger can be classical or quantum, and its target can be either ordinary or strong unforgeability. The result forms one step of [the ladder of assumptions](../ideas/ground/assumptions.md).

The inequalities on $`\mathbf{t}_0`$ that a signature yields, together with the idea of solving them by linear programming, come from [Azevedo Oliveira, Calle Viera, Cogliati and Goubin, 2025](https://eprint.iacr.org/2024/1373). Here we bound the number of signatures needed:

- For ML-DSA-65 with the key generation and signer specified in FIPS 204, $`10^7`$ extra queries are enough, modelling SHAKE either as a random oracle (Theorem 1) or as pseudorandom under a secret prefix (Corollary 2). This count relies on the sharper estimates in Lemmas 10–12.
- For any fixed hash function and ideal nonces, $`2^{33.2}`$ suffice, given two named premises (Theorem 3).
- Lean checks a proof of the step with $`2^{38}`$ extra queries, for keys and nonces sampled at random <sup>[Lean](../lean/Common/LowBits/Statement.lean)</sup>.

Both Theorem 3 and the Lean proof model keys and nonces as random draws. The further step, to the seeds from which FIPS 204 derives them, is [Lemma 13](#from-drawn-values-to-the-standards-seeds).

## The idea

Define $`B = \gamma_2 - \beta - 1 = 261{,}691`$ and $`W = 2B + 1 = 523{,}383`$. Every signature makes $`\mathbf{u} = \mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d - 2\gamma_2\mathbf{w}_1`$ publicly computable. Over the integers this vector equals $`c\mathbf{t}_0 + \mathbf{r}_0`$, with $`\mathbf{r}_0`$ holding the low bits tested by the signer, so that $`\lVert\mathbf{r}_0\rVert_\infty \le B`$ (Lemma 2). Hence each coefficient of $`\mathbf{u}`$ restricts a polynomial of $`\mathbf{t}_0`$ to a slab in $`\mathbb{R}^{256}`$, and for any hash function every slab contains the true value.

We say that a coefficient of $`\mathbf{r}_0`$ is *tight* when it equals $`\pm B`$, in which case a boundary of its slab passes through the true value. For a given polynomial, this occurs in about one signature in a thousand. When tight boundaries surround the true value, the intersection of the slabs contains no other point, and a linear program returns it.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../figures/security-low-bits-dark.svg">
  <img src="../figures/security-low-bits.svg" width="640" alt="Each signature confines the low part of the key to a slab. With few signatures the slabs meet in a polygon. Once the slabs whose edge passes through the true point surround it, only that point is left.">
</picture>

**Figure 1.** Slabs shrink the set of candidates, and tight edges on all sides leave one point. The picture has two unknowns in place of 256.

The proof proceeds in three steps. Because $`\mathbb{Q}[X]/(X^{256}+1)`$ is a field, a nonzero challenge moves every direction, which gives each signature some chance of cutting away any given direction (Lemma 5). A Fourier bound together with a bound on the number of hints shows that this chance, taken jointly with acceptance, is at least of order $`1/W`$ (Lemmas 6–9). If a direction survived, one such direction would be determined by 255 tight boundaries, and a union bound over these choices finishes the argument (Lemmas 3 and 4).

## Earlier work

FIPS 204 already says, in section 6.1, that the low-order bits of $`\mathbf{t}`$ "can be reconstructed from a small number of signatures and, therefore, need not be regarded as secret". Dilithium's security proofs let the adversary see all of $`\mathbf{t}`$ ([Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916), section 4.2; [Barbosa et al., 2023](https://eprint.iacr.org/2023/246), Lemma 6; the [round 3 specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf), appendix B), which is the conservative choice when proving the scheme itself. In experiments, Azevedo Oliveira et al. recover $`\mathbf{t}_0`$ from between 200,000 and 500,000 signatures, and they show that one of their algorithms outputs the correct value (Proposition 4 of the first version), but give no count of signatures. [Wang, Gärtner and Dubrova, 2024](https://eprint.iacr.org/2024/2046) use power traces to cut roughly in half the number of signatures that an earlier version of that method needs, from around two million to one million for Dilithium-2.

Statistics has a related result. The exact solver here is the Chebyshev ($`\ell_\infty`$) estimator. When the noise is uniform and independent of the design, [Yi and Neykov, 2021](https://arxiv.org/abs/2108.07630) (Theorem 2.2) bound its error by a constant divided by the number of samples, relying on almost tight inequalities whose normals surround the true value. The equation $`\mathbf{u} = c\mathbf{t}_0 + \mathbf{r}_0`$ is a case of integer LWE, and for that problem [Bootle et al., 2018](https://eprint.iacr.org/2018/822) bound how many samples least squares requires. By our count, which applies a subgaussian tail to noise that is uniform and independent of $`c`$, least squares would need $`2^{39.3}`$ signatures for a failure probability of $`2^{-256}`$ ($`2^{38.4}`$ at $`2^{-128}`$, and $`2^{34.4}`$ for $`1/2`$ using the normal tail) <sup>[computed](../code/calc/security/ladder-t0-time.py)</sup>. In addition, the limit on hints biases the noise. Where decision MLWE can be assumed and the forger has no need of a signing oracle, $`\mathbf{t}_0`$ can be hidden without this lemma by two MLWE steps ([Celi et al., 2026](https://eprint.iacr.org/2026/013), hybrids 12 and 13; [lowPart](ladder-lemmas.md)).

## Games and results

In the game $`\mathsf{G}_1`$ the adversary gets $`\mathsf{pk} = (\rho, \mathbf{t}_1)`$ and a signing oracle with classical queries. It wins by a forgery that FIPS 204's Verify accepts, in the ordinary (EUF-CMA) or the strong (SUF-CMA) sense. In $`\mathsf{G}_{\mathbf{t}}`$ it also gets $`\mathbf{t}_0`$. The signer makes at most $`L`$ attempts in a call, and a call with no accepted attempt has no answer.

**The reduction** $`\mathcal{B}`$ draws $`Q_0`$ messages uniformly from a set $`\mathcal{M}`$ and has them signed. From each signature $`(\tilde{c}, \mathbf{z}, \mathbf{h})`$ it computes, as a verifier does, $`c`$, $`\mathbf{w}' = \mathbf{A}\mathbf{z} - c\mathbf{t}_1 2^d`$ and $`\mathbf{w}_1 = \mathsf{UseHint}(\mathbf{h}, \mathbf{w}')`$, and then $`\mathbf{u} = (\mathbf{w}' - 2\gamma_2\mathbf{w}_1) \bmod^{\pm} q`$. A *solver* turns these pairs $`(c, \mathbf{u})`$ into a guess of $`\mathbf{t}_0`$. Then $`\mathcal{B}`$ runs $`\mathcal{A}`$ once on that guess and passes on its queries and its forgery. Let $`\mathsf{fail}`$ be the chance that a call of $`\mathcal{B}`$ does not end or that the guess is not $`\mathbf{t}_0`$. The *exact solver* returns, for each $`i \le 6`$, some point of the polytope

```math
P_i = \lbrace x \in \mathbb{R}^{256} : \lVert \mathbf{u}_i - c x \rVert_\infty \le B \text{ for every signature} \rbrace ,
```

with products in $`\mathbb{R}[X]/(X^{256}+1)`$. The *streaming solver* makes one projection for each signature (Theorem 4).

**Lemma 1 (the game step).** For all functions $`H`$ and ExpandA, every way of deriving keys and nonces that keeps no state between calls, every solver and every $`\mathcal{A}`$, classical or quantum,

```math
\Pr[\mathsf{G}_{\mathbf{t}}(\mathcal{A})] \le \Pr[\mathsf{G}_1(\mathcal{B})] + Q_0/\lvert\mathcal{M}\rvert + \mathsf{fail}.
```

*Proof.* Run the calls of $`\mathcal{B}`$ and then $`\mathcal{A}`$ on the true $`\mathbf{t}_0`$. The view of $`\mathcal{A}`$ does not depend on the messages of $`\mathcal{B}`$, so its forged message is one of them with chance at most $`Q_0/\lvert\mathcal{M}\rvert`$. Otherwise its forgery is new for $`\mathcal{B}`$ too, in both senses. Outside $`\mathsf{fail}`$ this run is that of $`\mathcal{B}`$. ∎

The event $`\mathsf{fail}`$ involves the honest signer but no adversary, so no number of hash queries appears in its bound. For ML-DSA-65 and messages of 64 random bytes, the four results below bound it.

**Theorem 1 (random oracles).** Let SHAKE256 and SHAKE128 be random oracles, and take FIPS 204's own key generation and signer, hedged or deterministic, with a loop bound $`L \ge 814`$ or none. With the exact solver and $`Q_0 = 10^7`$, $`\mathsf{fail} \lt 2^{-255}`$. <sup>[proof](#proof-of-theorem-1), [computed](../code/calc/security/ladder-t0-counts.py)</sup>

**Corollary 2 (the real functions).** Take the same key generation, signer, solver and $`Q_0`$, with SHAKE256 and SHAKE128 themselves. Then $`\mathsf{fail} \lt 2^{-255} + \sum_{j=1}^{8}\mathsf{Adv}_j`$. Here $`\mathsf{Adv}_j`$ is the advantage of one fixed classical program, given in the proof, in telling the map $`x \mapsto \mathrm{SHAKE}(\mathit{key} \Vert x)`$ under uniform secret keys from random functions, at the sizes of Table 3. Each program runs in under $`2^{75}`$ bit operations <sup>[estimated](../code/calc/security/ladder-t0-time.py)</sup>. <sup>[proof](#proof-of-corollary-2)</sup>

Provided SHAKE is pseudorandom under a secret prefix, it follows that unforgeability of ML-DSA-65 as specified implies unforgeability with $`\mathbf{t}_0`$ public. In Table 3 the shortest keys are 32 bytes long, and if key search is the best attack on SHAKE under a secret prefix, the eight terms add up to less than $`2^{-175}`$, since $`8 \cdot 2^{75}/2^{256} = 2^{-178}`$ and the steps with many keys have keys of 48 bytes or more <sup>estimated</sup>.

**Theorem 3 (every fixed hash).** Let $`\rho`$, $`\mathbf{s}_1`$, $`\mathbf{s}_2`$ and the nonces be uniform and independent, ExpandA any function, and $`1 \le L \le 13{,}107`$. Let $`H`$ be any function, and let SampleInBall return an integer $`c`$ with $`1 \le \lVert c\rVert_1 \le 49`$ or end the call with no answer. Let $`\mathsf{ans}`$ be the chance, for a given key, that a call on a random message is answered. With the exact solver, $`Q_0 = 2^{33.2}`$ and the function $`\varepsilon^\star`$ of Lemma 6,

```math
\mathsf{fail} \le \Pr_{\mathrm{key}}[\mathsf{ans} \lt 1/2] + \Pr_\rho[L\varepsilon^\star(\mathbf{A}) \gt 2^{-20}] + 2^{-256}.
```

<sup>[proof](#proof-of-theorem-3), [computed](../code/calc/security/ladder-t0-counts.py)</sup> Theorem 3 asks nothing of the distribution of the challenges. It takes the signer's nonces as ideal, and its first two terms are premises. The first is the share of keys whose signer answers under half of the messages. The second, on the regularity of the matrix, is under $`2^{-345}`$ for a uniform $`\mathbf{A}`$; for SHAKE128 it is a premise that no known method tests, which makes Corollary 2 the better statement for the real functions.

**Theorem 4 (streaming solver).** Keep a point $`x`$ for each polynomial, starting at 0. On each signature take the most violated inequality and project $`x`$ onto its half-space. At the end, round. The mean squared distance to $`\mathbf{t}_0`$ shrinks by a factor $`1 - g/W`$ per call, for a *rate* $`g`$. In the setting of Theorem 1, $`\mathsf{fail} \lt 2^{-255}`$ at $`Q_0 = 2^{33.2}`$. Corollary 2 holds for this solver too, with this $`Q_0`$ in Table 3. <sup>[proof](#proof-of-theorem-4), [computed](../code/calc/security/ladder-t0-counts.py)</sup>

**Table 1.** Extra signing queries $`\log_2 Q_0`$, for a last term of $`2^{-128}`$, $`2^{-192}`$ or $`2^{-256}`$, with Lemma 12 at the same level <sup>[computed](../code/calc/security/ladder-t0-counts.py)</sup>

| Setting | 128 | 192 | 256 |
|-|-|-|-|
| random oracles, exact solver (Theorem 1) | 22.7 | 23.0 | 23.2 |
| every hash, $`\mathsf{ans} \ge 0.99`$ | 32.0 | 32.1 | 32.1 |
| every hash, $`\mathsf{ans} \ge 1/2`$ (Theorem 3) | 33.1 | 33.2 | 33.2 |
| the same at $`L = 2^{64}`$, where the matrix term is $`2^{-295}`$ | 33.8 | 33.8 | 33.8 |
| every hash, the plain union bound of the Lean proof | 37.6 | 37.6 | 37.6 |
| streaming solver, at the proved rate $`g = 0.0111`$ to $`0.0133`$ (Theorem 4) | 32.1 | 32.7 | 33.2 |
| streaming solver at $`g = 1`$, near the measured rate | 25.9 | 26.4 | 26.7 |
| below this, some $`\mathbf{t}_{0,i} \pm X^j`$ stays feasible too often (a typical key; estimated) | 19.9 | 20.5 | 20.9 |

Every count lies well below the $`2^{64}`$ signatures of NIST's security definition. The final row equals $`W\ln(3072 \cdot 2^{\lambda})/49`$, because a signature cuts each of the 3,072 neighbours with probability close to $`49/W`$. At 256 bits the first row is within a factor of five of the final row. For uniform keys no exact method does much better. The twin key obtained by adding $`X^j`$ to both $`\mathbf{s}_2`$ and $`\mathbf{t}_0`$ has the same public key, and a signing attempt accepted under both keys produces the same signature: $`c`$ and $`\mathbf{z}`$ do not read $`\mathbf{s}_2`$, and the hint compares $`\mathbf{w}_1`$ with the high bits of $`\mathbf{w} - c\mathbf{s}_2 + c\mathbf{t}_0`$, which is the same vector under both keys <sup>sketch</sup>. Since the reduction requires millions of signatures, it tells us nothing about keys that sign just a few messages. For such keys, keeping $`\mathbf{t}_0`$ hidden may make forgery harder, an advantage that a design publishing $`\mathbf{t}`$ forgoes.

$`\mathcal{B}`$ runs in the time of $`\mathcal{A}`$ plus the solver's time and, for each signature, one verification ($`2^{24.4}`$ bit operations). As the table shows, the two solvers trade off queries and time. Its worst-case figures are estimates based on textbook operation counts <sup>[estimated](../code/calc/security/ladder-t0-time.py)</sup>. This running time matters more than the term $`2^{-255}`$. If a forger doing work $`Y`$ succeeds with probability at most $`Y/2^{\lambda}`$, then the bound for $`\mathcal{A}`$ cannot drop below the solver's time divided by $`2^{\lambda}`$. At the level of ML-DSA-65 in gates, $`\lambda = 203.8`$ in [the margins](../security/margins.md#five-cost-models), this floor is $`2^{-102}`$ with the exact solver at $`10^7`$ queries and $`2^{-143}`$ with the streaming one. On ML-DSA-44 it is [about 55 bits higher](other-sets-machinery.md#5-to-the-standards-own-game).<sup>estimated, [computed](../code/calc/terms/low_bits.py)</sup> The streaming solver is cheaper than the $`2^{64}`$ signatures that the definition already permits. The solvers differ in memory too. The exact solver reads all inequalities again in each round, so it keeps each pair $`(c, \mathbf{u})`$ and the weights of its 512 inequalities on one polynomial, about 4.9 kB a signature: $`2^{35.5}`$ bytes at $`10^7`$ queries and $`2^{45.5}`$ at $`2^{33.2}`$. The streaming solver keeps its six points (38 kB), the expanded public key and one signature.<sup>estimated, [computed](../code/calc/terms/low_bits.py)</sup>

| Solver | Queries | Bit operations, worst case | In practice |
|-|-|-|-|
| exact | $`10^7`$ | about $`2^{99}`$ ($`2^{99.0}`$ bit operations, $`2^{101.6}`$ gates; $`2^{99.5}`$ at the $`2^{33.2}`$ queries of Theorem 3) | a certified heuristic search: about 65 core-seconds per key until all six polynomials are pinned, on four keys, beside 18 core-seconds to open the signatures <sup>[measured](../benchmarks/designs/t0-recovery.md#cpu-solver-program), [open](../benchmarks/designs/t0-recovery.md#open-time)</sup> |
| streaming | $`2^{33.2}`$ | about $`2^{58}`$ ($`2^{57.0}`$ for the solver, $`2^{58.3}`$ with the forming of the pairs; $`2^{59.4}`$ and $`2^{60.7}`$ gates) | about 20 core-seconds per million signatures, beside 30 to open them <sup>[measured](../benchmarks/designs/t0-recovery.md#cpu-solver-projection), [open](../benchmarks/designs/t0-recovery.md#open-time)</sup> |

For the exact solver, minimize $`B'`$ subject to $`\lVert\mathbf{u}_i - cx\rVert_\infty \le B'`$ and $`\lVert x\rVert_\infty \le 2^{12}`$. This program has 257 variables, $`512 Q_0`$ inequalities and an obvious interior point, and outside $`\mathsf{fail}`$ its optimum is $`\mathbf{t}_{0,i}`$. The iterative algorithm of [Clarkson, 1995](https://doi.org/10.1145/201019.201036) (Lemma 3.3, Theorem 3.4) ends after 9,252 good rounds, and a round is good with chance $`1/2`$ or more. So a cut-off at $`2^{14.8}`$ rounds adds $`2^{-2225}`$ to $`\mathsf{fail}`$. A round solves a program of $`2^{19.2}`$ inequalities, up to 257 times to break ties. Subdeterminants are under $`2^{725.3}`$ by Hadamard's bound. With one more row, $`B' \le 2^{20}`$, path following ([Renegar, 1988](https://doi.org/10.1007/BF01580724)) in short steps on the logarithmic barrier ([Renegar, 2001](https://doi.org/10.1137/1.9780898718812), section 2.4.2), each raising the barrier parameter $`t`$ by $`1 + 1/(8\sqrt{m})`$ for $`m`$ inequalities, takes $`2^{23.6}`$ Newton steps on numbers of 6,128 bits, at $`(5/3) \cdot 257^3`$ products a step. That is $`2^{73.6}`$ bit operations ($`2^{76.2}`$ gates) for one program, which then names the optimal face and moves onto it. A bit operation is one cell of an adder or of a schoolbook product. <sup>[computed](../code/calc/security/ladder-t0-time.py)</sup> The streaming solver makes $`6 \cdot 49 \cdot 256`$ additions of 200-bit numbers per signature.

Whenever $`\mathsf{fail}`$ does not occur, every point of $`P_i`$ is correct, which means $`\mathcal{B}`$ can also run a fast heuristic first and check its answer.

## A run on real signatures

Both solvers are implemented in the crate [t0-recovery](../code/experiments/t0-recovery/README.md), and their only inputs are a public key and signatures. The table reports results for 18 ML-DSA-65 keys from two independent signers, aws-lc-rs (14 keys) and fips204 (two keys hedged, two deterministic), as [the measurement](../code/experiments/t0-recovery/examples/measure.rs) calls them. The runs use 655,360 signatures per key for the exact solver and between 1.3 and 8.4 million for the streaming solver. For the measurement, $`\mathbf{t}_0`$ is taken from the secret key in order to verify the result and to count tight coefficients and hints. <sup>[measured](../code/calc/security/ladder-t0-run.py)</sup>

| Quantity | Measured | Predicted |
|-|-|-|
| signatures until the search has *pinned* all six polynomials (shown each to be the only point of $`P_i`$, by a certificate in integers), tested every 16,384 signatures | 541,000 to 639,000 | |
| least count at which the six certificates exist, found with $`\mathbf{t}_0`$ known | 528,000 to 623,000 | |
| tight coefficients that one polynomial needs | $`509.7 \pm 2.3`$, deviation 23.6 | 513 and 22.6, by Wendel's theorem |
| tight coefficients at $`+B`$ and at $`-B`$ | 34,619 and 34,605 | 34,620 each |
| least ratio $`\Pr[X \le 54]/\Pr[X \le 55]`$ for the number $`X`$ of hints, given $`c\mathbf{t}_0`$ (Lemma 8) | 0.9875 | at least $`1/17.4`$ |
| streaming solver: signatures until rounding is right | 754,000 to 934,000 | |
| streaming solver: rate $`g`$ from $`2^{21}`$ signatures on, over the 14 keys, all of one hedged signer, whose runs pass that count | $`1.004 \pm 0.007`$ | at least 0.0111 |

A floating-point heuristic finds the exact point, and its answer is certified afterwards.

## Variants

- **Strong unforgeability, quantum adversaries.** Lemma 1 covers both. $`\mathcal{B}`$ runs $`\mathcal{A}`$ once, reads none of its hash queries and programs nothing.
- **Hedged and deterministic signing.** Theorem 1 and Corollary 2 cover both, since the messages are fresh. The faster equivalent checks of [Dilithium's round 3 specification](../references.md#dilithium-r3) (section 5.1) accept the same attempts.
- **Context strings and HashML-DSA.** Any context serves. For Theorem 1, $`\mathcal{B}`$ picks message lengths so that the input for $`\mu`$ has a length of its own. With a pre-hash the length is fixed by the format, at most 396 bytes. Where it is 128 bytes, a meeting needs $`tr`$ to begin with $`K`$, which adds $`2^{-256}`$, and the sum stays under $`2^{-255}`$. $`\mathcal{B}`$ skips messages whose digest repeats, which the pre-hash must make rare. Corollary 2 needs no care on lengths.
- **External $`\mu`$.** If the oracle signs a given $`\mu`$, $`\mathcal{B}`$ draws $`\mu`$ uniformly and $`\lvert\mathcal{M}\rvert = 2^{512}`$.
- **Bounded samplers.** The limits of FIPS 204, appendix C, end a call with chance at most $`2^{-256}`$ per use, which the slack of $`2^{-10}`$ in the count of Theorem 1 absorbs. In key generation they only remove keys.
- **Many keys.** $`\mathcal{B}`$ spends $`Q_0`$ calls on each key, and the added terms are summed over keys. It also runs the solver once for each key, so at $`2^{30}`$ keys its added time is about $`2^{129}`$ bit operations with the exact solver and $`2^{88}`$ with the streaming one.<sup>estimated, [computed](../code/calc/terms/low_bits.py)</sup> A reduction to the game on one key guesses the key, draws the others itself and runs the solver once.
- **Key-only forgers.** The reduction requires a signing oracle. From a forger that has $`\mathbf{t}_0`$ but no signing oracle, it obtains a chosen-message forger making $`Q_0`$ queries, all on random messages. This is where the proofs that [simulate signing from the public vector](key-only.md) end. The reduction yields no key-only forger without $`\mathbf{t}_0`$, and the known step to one takes two MLWE terms.
- **Other parameter sets.** The proofs carry over with each set's $`k, \ell, \eta, \tau, \beta, \gamma_1, \gamma_2, \omega`$ and length of $`\tilde{c}`$, and with constants of their own.

**Table 2.** The three parameter sets <sup>[computed](../code/calc/security/ladder-t0-counts.py)</sup>

| | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|-|-|-|-|
| Theorem 1: $`Q_0`$; $`\mathsf{fail}`$ under | $`2^{24}`$; $`2^{-127}`$ | $`10^7`$; $`2^{-255}`$ | $`10^7`$; $`2^{-255}`$ |
| Theorem 3: $`Q_0`$ for a last term of $`2^{-256}`$ | $`2^{31.9}`$ | $`2^{33.2}`$ | $`2^{33.3}`$ |
| Theorem 4: $`g`$; $`Q_0`$; $`\mathsf{fail}`$ under | 0.0045; $`2^{32.2}`$; $`2^{-127}`$ | 0.0111; $`2^{33.2}`$; $`2^{-255}`$ | 0.0076; $`2^{33.8}`$; $`2^{-255}`$ |

This table is computed from the constants in Table 4, in [the last section](#constants-for-the-three-parameter-sets).

## From drawn values to the standard's seeds

Proofs of designs that query a stock signer take its key and nonces as uniform draws. FIPS 204 instead derives them from seeds, and Lemma 13 connects the two settings. Define $`\mathsf{G}^{\circ}_{\mathbf{t}}`$ as the game $`\mathsf{G}_{\mathbf{t}}`$ in which $`\rho`$, $`\mathbf{s}_1`$, $`\mathbf{s}_2`$ and all nonces are drawn uniformly and independently.

**Lemma 13 (seeds).** Take the hedged signer with $`L \le 13{,}107`$, any functions in place of SHAKE256 and SHAKE128, and samplers that read as far as they need. Each $`\mathcal{A}`$ with $`Q_s`$ signing queries has

```math
\Pr[\mathsf{G}^{\circ}_{\mathbf{t}}(\mathcal{A})] \le \Pr[\mathsf{G}_{\mathbf{t}}(\mathcal{A})] + \mathsf{Adv}_{\xi} + \mathsf{Adv}_{\rho'} + \mathsf{Adv}_{K} + \mathsf{Adv}_{\rho''} + Q_s^2/2^{257},
```

in the ordinary and the strong sense. Each $`\mathsf{Adv}`$ is the advantage of a program that runs $`\mathcal{A}`$ once in telling $`x \mapsto \mathrm{SHAKE256}(\mathit{key} \Vert x)`$ from random functions with classical queries: under one key of 32 bytes and 1 query, one key of 64 bytes and 11 queries, one key of 32 bytes and $`Q_s`$ queries, and $`Q_s`$ keys of 64 bytes with $`5L`$ queries each. A run that does not end counts as lost. Each program takes the time of the game and is quantum if $`\mathcal{A}`$ is. Equal keys count in $`\mathsf{Adv}_{\rho''}`$. Appendix C's limit on ExpandS adds $`11/2^{256}`$. <sup>proof</sup>

*Proof.* Start from $`\mathsf{G}_{\mathbf{t}}`$ and change four things in turn. (1) Replace $`(\rho, \rho', K) = H(\xi \Vert k \Vert \ell)`$ by uniform bytes. (2) Replace the eleven streams of ExpandS under $`\rho'`$ by uniform streams, which rejection turns into uniform coefficients. (3) Replace $`\rho'' = H(K \Vert \mathit{rnd} \Vert \mu)`$ by a random function of $`\mathit{rnd} \Vert \mu`$. Its inputs are distinct unless two calls draw one $`\mathit{rnd}`$, so the values $`\rho''`$ become independent at a cost of $`Q_s^2/2^{257}`$. (4) Replace the streams of ExpandMask under each $`\rho''`$ by uniform streams. The two-byte counter does not repeat within $`L`$ attempts, and 20 uniform bits give a uniform coefficient. In each step the key is uniform by the steps before and is read nowhere else, so a program that lacks it plays the rest of the game, computes all other values of SHAKE itself and tests the forgery. ∎

If SHAKE256 is a random oracle and $`Q_h`$ is the total number of classical calls, with at most $`(7L+2)Q_s + 16`$ of them made by the game itself, the four advantages add up to at most $`Q_h(2^{-255} + (Q_s + 1)2^{-512}) + Q_s^2/2^{513}`$. The dominant term comes from searching for $`\xi`$ or $`K`$. Grover's algorithm speeds this search up, but at the same cost a search for $`\xi`$ breaks ML-DSA outright. With $`2^{64}`$ signatures the last term of the lemma equals $`2^{-129}`$, and with fewer signatures it is at most $`Q_s/2^{193}`$.

A small change to $`\mathcal{A}`$ makes that term smaller, as the following sketch shows. Because a repeated pair $`\mathit{rnd} \Vert \mu`$ repeats an earlier answer, the modified adversary asks again the first time that any signature comes twice, and only then, and step 4 is run with one key for each distinct pair. If two messages have the same $`\mu`$, it asks only on the first of them and transfers a forgery under that $`\mu`$ to the second, on which no query was made. A fresh call returns a particular signature with chance at most $`L/2^{25600}`$, because the key and the signature together determine the nonce. For $`Q = Q_s + 1`$ queries the term is $`\pi Q^2/2^{257} + Q^4/2^{515} + LQ^2/2^{25600}`$, with $`\pi`$ the largest chance in $`\mathsf{G}^{\circ}_{\mathbf{t}}(\mathcal{A})`$ that a given call has no answer. If the functions are random oracles and $`L \ge 814`$, then $`\pi \lt 2^{-76}`$ and the sum is below $`2^{-205}`$. For the real functions, $`\pi`$ enters as a premise. <sup>sketch</sup> Because the deterministic signer repeats its answer, the lemma covers it, without the last term, only for an $`\mathcal{A}`$ that never asks twice about the same $`\mu`$.

Lemma 13 is applied before Lemma 1, and in that order the solver's extra queries do not count in $`Q_s`$. Together with Corollary 2, the two lemmas reduce a forger in $`\mathsf{G}^{\circ}_{\mathbf{t}}`$ to one in $`\mathsf{G}_1`$ for the hedged signer with $`814 \le L \le 13{,}107`$. The reduction contributes twelve terms for SHAKE under secret prefixes, four of which run $`\mathcal{A}`$. Theorem 3 needs a loop bound and bounds $`\mathsf{fail}`$ on drawn values, so with it the order turns. Lemma 1 is applied in the games on drawn values, and then Lemma 13, whose proof holds as well with $`\mathbf{t}_0`$ withheld, is applied to $`\mathcal{B}`$, with appendix C's limit on SampleInBall so that each call ends. This gives four terms at $`Q_s + Q_0`$ queries, and a last term of $`Q_0^2/2^{257} = 2^{-190.6}`$ or more. The four programs then run the exact solver too, whose $`2^{99.5}`$ bit operations add about $`2^{-155}`$ under key search.<sup>estimated, [computed](../code/calc/terms/low_bits.py)</sup> If there is no loop bound (appendix C), the programs stop at 13,107 attempts. The cutoff adds the chance, in $`\mathsf{G}^{\circ}_{\mathbf{t}}`$, that a call runs past that many attempts, which is below $`2^{-257}`$ with random oracles. For the solver's calls this chance is covered by the count in the proof of Theorem 1, and for messages that the forger picks it is covered by [the lemma on a signer with no bound on its loop](gyre-joins.md#4-a-signer-with-no-bound-on-its-loop). The same step for a random $`H`$, on bytes, is [Lemma 12 of the lemmas between the problems](ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard).

## Lean formalization

[Common/LowBits](../lean/Common/LowBits/Statement.lean) contains proofs of Lemma 1 and of the basic form of the count. They are stated for ML-DSA-65 in algebraic form, with sampled keys and nonces and at most $`L`$ attempts per call. The reduction is given as an explicit program. The solver is a parameter subject to one requirement: if the challenges are short and exactly one real point fits, and that point has integer coordinates, the solver returns that point. An exact linear-programming solver meets this requirement, and so does a solver that works to a tolerance of $`2^{-724}`$ and then rounds. The theorems, for EUF-CMA and for SUF-CMA, have the form $`\mathsf{Adv}^{\mathbf{t}}(\mathcal{A}) \le \mathsf{Adv}^{\mathbf{t}_1}(\mathcal{B}) + \varepsilon + \mathrm{cone}(Q_0) + Q_0/2^{512}`$, where $`\mathrm{cone}(Q_0) = 12(256Q_0+1)^{255}(1 - 4 \cdot 10^{-8})^{Q_0-255}`$ and $`\mathrm{cone}(2^{38}) \le 2^{-256}`$. A key counts as *unusual* when $`\lVert\mathbf{t}_0\rVert_2^2 \gt 1.34 \cdot 10^{10}`$ or when the irregularity of its matrix (the Fourier sum `Regularity.fine`) exceeds $`2^{-190}`$. Under a uniform matrix, the fraction of stock keys that are unusual is at most $`2^{-204}`$ <sup>[Lean](../lean/Common/LowBits/Main.lean "rare")</sup>.

| Theorem | Hash and matrix | Keys | $`\varepsilon`$ |
|-|-|-|-|
| forStockKeys <sup>[Lean](../lean/Common/LowBits/Main.lean "forStockKeys")</sup> | random oracle, uniform $`\mathbf{A}`$ | stock, $`814 \le L \le 2^{64}`$ | $`2^{-200}`$ |
| forQuantum <sup>[Lean](../lean/Quantum/LowBits/Main.lean "forQuantum")</sup> | the same, with the hash queried in superposition | the same | $`2^{-200}`$, with the forger's own queries and layers and $`Q_0`$ more classical calls and signing queries |
| forAnyMatrix <sup>[Lean](../lean/Common/LowBits/Main.lean "forAnyMatrix")</sup> | random oracle, any distribution of $`(\rho, \mathbf{A})`$, such as a fixed ExpandA | coefficients in $`[-4,4]`$, $`814 \le L \le 2^{64}`$ | the share of unusual keys, and $`2^{-205}`$ |
| forTypicalKeys <sup>[Lean](../lean/Common/LowBits/Main.lean "forTypicalKeys")</sup> | any fixed $`H`$ and ExpandA | coefficients in $`[-4,4]`$ | the share of keys whose signer gives up, or signs with a zero challenge, on over half of the messages, or whose matrix has irregularity above $`2^{-27}/L`$ |
| forAnyKeys <sup>[Lean](../lean/Common/LowBits/Main.lean "forAnyKeys")</sup> | fixed functions, or a random oracle | coefficients in $`[-4,4]`$, drawn together with $`\rho`$ and $`\mathbf{A}`$, as after a test that reads $`\mathbf{t}`$; $`814 \le L \le 2^{64}`$ under the oracle | as in the two rows above |

In the last three rows, the fractions of keys for the functions that the standard actually specifies are premises that no theorem bounds. The theorems forAnyMatrix and forAnyKeys go through for quantum forgers with the same terms <sup>[Lean](../lean/Quantum/LowBits/Statement.lean "AnyMatrix, AnyKeys")</sup>. With the functions fixed, such a forger evaluates $`H`$ and ExpandA directly, uncounted; its queries are those to further random oracles. The Lean development stops short of the finer counts (Lemmas 10, 11 and 12 in the form below), Corollary 2, the streaming solver, running times, deterministic signing, HashML-DSA and an unbounded loop. How FIPS 204 derives seeds and nonces is treated as a separate step <sup>[Lean](../lean/Fips204/Main.lean "derived, fixedForward")</sup>. Within this step the model of SampleInBall never reads more than 256 bytes of its stream, the same limit as the code, and outputs no challenge if it would need more. The bounds on bytes in that step all list this limit among their premises ([bounds in Lean](../lean/BOUNDS.md#s4)). For fixed functions the step has $`Q_s + 3`$ terms, compared with four in Lemma 13 ([Lemma 12 of the ladder](ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard)). A run with $`2^{38}`$ queries has the reduction read $`2^{49.7}`$ bytes of signatures and the solver process $`2^{47}`$ inequalities per polynomial.

## Signatures as inequalities

**Lemma 2.** For an accepted attempt, $`\mathbf{u} = \mathbf{r}_0 + c\mathbf{t}_0`$ over the integers, with $`\mathbf{r}_0 = \mathsf{LowBits}(\mathbf{w} - c\mathbf{s}_2)`$ and $`\lVert\mathbf{r}_0\rVert_\infty \le B`$.

*Proof.* We have $`\mathbf{A}\mathbf{z} - c\mathbf{t} = \mathbf{w} - c\mathbf{s}_2 \equiv 2\gamma_2\,\mathsf{HighBits}(\mathbf{w} - c\mathbf{s}_2) + \mathbf{r}_0`$, also where Decompose wraps at $`q - 1`$. UseHint returns these high bits, since $`\lVert c\mathbf{t}_0\rVert_\infty \le \gamma_2`$. Add $`c\mathbf{t}_0`$, and note $`B + 49 \cdot 2^{12} \lt q/2`$. ∎

So $`\mathbf{t}_{0,i} + a \in P_i`$ exactly when $`\lVert \mathbf{r}_{0,i} - ca \rVert_\infty \le B`$ for all signatures. A tight coefficient $`j`$ forces $`\pm(ca)_j \ge 0`$, with the sign of $`(\mathbf{r}_{0,i})_j`$. In the proof, a call *gives a row* if it is answered and exactly one coefficient of polynomial $`i`$ is tight. The row is the integer linear form $`a \mapsto \pm(ca)_j`$, and it *cuts* $`a`$ if it is negative there. So $`P_i`$ is one point once every $`a \ne 0`$ is cut.

**Lemma 3 (a few rows name a surviving direction).** If some $`a \ne 0`$ is cut by no row, there are a set $`J`$ of $`s \ge 1`$ positions and a set $`I`$ of at most $`s - 1`$ rows such that $`a_{J,I}`$ or $`-a_{J,I}`$ is cut by no row and has support exactly $`J`$. Here $`a_{J,I}`$ is a nonzero rational vector in $`\mathbb{R}^J`$ on which the rows of $`I`$ vanish, fixed as a function of $`J`$ and those rows.

*Proof.* Take an uncut $`a \ne 0`$ of least support $`J`$, and work in $`\mathbb{R}^J`$. If all rows vanish on some nonzero vector, let $`I`$ be a basis of them. Otherwise choose $`a`$ so that the rows that vanish on it have the largest rank. Suppose that rank is under $`s - 1`$. Then some $`a'`$ not parallel to $`a`$ is killed by these rows, and some row is negative on $`a'`$ or $`-a'`$, say on $`a'`$. Move from $`a`$ along $`a'`$ until a first further row vanishes. The point is nonzero and uncut, and the new row is independent of the old ones, since it is positive on $`a`$. So the rank is $`s - 1`$, and a basis $`I`$ leaves only the line through $`a`$. The support is $`J`$ by minimality. ∎

**Lemma 4 (union bound).** Fix the key. Let calls be independent, let each give a row with chance at most $`\pi'`$, and let each cut any given rational $`a`$ with $`s`$ nonzero coefficients with chance at least $`\pi_s`$. Then some $`P_i`$ has a second point with chance at most

```math
12 \sum_{s=1}^{256} \binom{256}{s} \sum_{r \lt s} \binom{Q_0}{r} \pi'^{r} (1 - \pi_s)^{Q_0 - r} .
```

If $`\pi_s \ge \pi`$ for all $`s`$, it is at most $`12 \sum_{r \le 255} \binom{Q_0}{r} \pi'^{r} (1 - \pi)^{Q_0 - r}`$.

*Proof.* Fix $`i`$, a sign, $`J`$ and the $`r`$ calls that give $`I`$. They all give rows with chance at most $`\pi'^{r}`$, and the other calls are independent of $`a_{J,I}`$. The second form skips the choice of $`J`$ and works in $`\mathbb{R}^{256}`$. ∎

For symmetric rows in general position [Wendel, 1962](https://eudml.org/doc/165817) gives the chance exactly, and the median is 512 rows. Lemma 4 needs neither symmetry nor general position.

**Lemma 5 (every challenge moves every direction).** If $`c \ne 0`$ has integer coefficients and $`a \ne 0`$ is rational, then $`ca \ne 0`$, since $`\mathbb{Q}[X]/(X^{256}+1)`$ is a field. ∎

## One attempt, with a uniform commitment

The chance that a coefficient is tight is about $`2/W`$, and the bound is needed for tightness and acceptance together. Because the event depends on far fewer bits of $`\mathbf{w} = \mathbf{A}\mathbf{y}`$ than the 25,600 bits of the nonce, a Fourier bound lets us treat $`\mathbf{w}`$ as uniform and independent of $`\mathbf{y}`$. We refer to this as the *ideal* distribution. The same method appears in the page on [exact tests](../ideas/test-hidden/exact-tests.md). [Devevey, Fallahpour, Passelègue and Stehlé, 2023](https://eprint.iacr.org/2023/245) use the leftover hash lemma to replace a rejected commitment by a uniform one. [Coron et al., 2024](https://eprint.iacr.org/2024/1149) (section 4.4) explain why this does not give a useful bound for ML-DSA's split ring, and [Bienstock et al., 2026](https://eprint.iacr.org/2026/3044) report a statistical simulation for ML-DSA.

Fix the key, $`\mu`$ and any map from $`\mathbf{w}_1`$ to $`c`$. Given $`\mathbf{w}_1`$, each test reads one coefficient. A coefficient of $`\mathbf{z}`$ passes on one interval of $`1{,}048{,}183`$ values of $`\mathbf{y}`$. A coefficient of $`\mathbf{r}_0`$ passes on an interval of $`W`$ values of $`\mathbf{w}`$ inside the cell that $`\mathbf{w}_1`$ names (523,776 or 523,777 values). There a hint is set on $`n_j`$ values at one end, with $`\bar{n}_j - 1 \le n_j \le \bar{n}_j = \max(\lvert (c\mathbf{t}_0)_j \rvert - 196, 0) \le 200{,}508`$. The test $`\lVert c\mathbf{t}_0\rVert_\infty \lt \gamma_2`$ always passes. Put $`p_0 = 200{,}508/W`$, and let $`p_{\mathrm{n}} = (1{,}048{,}183/2^{20})^{1280}(16W/q)^{1536} = 0.19535\ldots`$ be the ideal chance that both norm tests pass.

An interval of $`n'`$ values has Fourier modulus $`\lvert \sin(n'\alpha)/\sin\alpha \rvert`$ at frequency $`x \in \mathbb{Z}_q`$, with $`\alpha = \pi\lvert x\rvert/q`$, wherever it lies. By concavity, $`j`$ intervals of total length at most $`n'`$ have moduli that sum to at most $`\mathcal{E}(n', j; x) = \min(n', j\sin(\min(n'\alpha/j, \pi/2))/\sin\alpha)`$, which does not rise with $`\lvert x\rvert`$. Cover passing and failing values alike by $`\varphi_y = \min(1, (\mathcal{E}(1{,}048{,}183, 1) + \mathcal{E}(393, 2))/2^{20})`$ and $`\varphi_w = \min(1, (\mathcal{E}(W, 2) + \mathcal{E}(394, 2))/523{,}776)`$. For each of the 1,536 coefficients $`j`$ of $`\mathbf{w}`$ put

```math
\varepsilon_j(\mathbf{A}) = \sum_{\mathbf{v} \ne 0} \prod_{l \ne j} \varphi_w(\mathbf{v}_l) \prod_{l} \varphi_y((\mathbf{A}^{\top}\mathbf{v})_l), \qquad \varepsilon^\star = \max_j \varepsilon_j ,
```

with $`\mathbf{v}`$ over $`\mathbb{Z}_q^{1536}`$ and $`\mathbf{A}^\top`$ the transpose of the map on coefficients.

**Lemma 6 (real against ideal).** Let $`\mathbf{w}_1`$ have ideal mass $`\iota(\mathbf{w}_1)`$. (a) The real and ideal masses of $`\mathbf{w}_1`$, and those of acceptance at $`\mathbf{w}_1`$, differ by at most $`\iota(\mathbf{w}_1)\varepsilon^\star`$. (b) Those of acceptance with coefficient $`j`$ of $`\mathbf{r}_0`$ at a given value, with or without the demand that other coefficients are not tight, differ by at most $`\iota(\mathbf{w}_1)\varepsilon^\star/W`$. Here $`j`$ and the value may depend on $`\mathbf{w}_1`$.

*Proof.* The event is a disjoint union of products of intervals, one choice (hint or no hint) for each coefficient of $`\mathbf{w}`$. Expand the indicators on $`\mathbf{w}`$ in characters and average over $`\mathbf{y}`$, whose coefficients are independent. The term $`\mathbf{v} = 0`$ is the ideal mass. Bound the others by moduli and sum over all choices, which splits by coefficient. Each coefficient of $`\mathbf{w}`$ gives at most $`(\text{cell}/q)\varphi_w`$, and these factors multiply to $`\iota(\mathbf{w}_1)`$. A single value has modulus 1, so in (b) coefficient $`j`$ gives $`1/q`$. In (a) use $`\varphi_w \le 1`$ at $`j`$. ∎

**Lemma 7 (most matrices are good).** For uniform $`\mathbf{A}`$ and each $`j`$, $`\mathbb{E}[\varepsilon_j(\mathbf{A})] \lt 2^{-390}`$. So $`L\varepsilon^\star \gt 2^{-20}`$ with chance under $`2^{-345}`$ for $`L \le 13{,}107`$. <sup>[computed](../code/calc/security/ladder-t0-fourier.py)</sup>

*Proof.* $`R_q`$ splits into 256 *slots*, one for each root of $`X^{256}+1`$ mod $`q`$. If $`\mathbf{v}`$ is nonzero at exactly the slots $`J`$, the five polynomials of $`\mathbf{A}^\top\mathbf{v}`$ are independent and uniform on the ideal $`I_J`$ of elements that vanish off $`J`$ (up to the conjugation $`X \mapsto X^{-1}`$). Put $`\mathcal{T}_\varphi(J) = \sum_{x \in I_J}\prod_l \varphi(x_l)`$, and let $`\mathcal{T}'`$ be the same sum without the factor at $`j`$. The mean is at most $`\sum_J q^{-5\lvert J\rvert} \mathcal{T}_{\varphi_y}^5 (\mathcal{T}_{\varphi_w}^5 \mathcal{T}'_{\varphi_w} - 1)`$. Let $`\lvert J \rvert = s`$ and $`\Sigma_\varphi(e) = \sum_{x \in \mathbb{Z}_q} \varphi(x)^e`$.

*Hölder.* Any $`s`$ cyclically consecutive coefficients take each value once on $`I_J`$ (Vandermonde), and each coefficient lies in $`s`$ of the 256 such runs. So $`\mathcal{T}_\varphi \le \Sigma_\varphi(256/s)^s`$ and $`\mathcal{T}'_\varphi \le \Sigma_\varphi(256/s)^{s - s/256} q^{s/256}`$.

*Norms, for $`s \le 4`$.* Take $`e = 2, 4, 8, 8`$ and write a nonzero $`x \in I_J`$ as $`\sum_{i \lt 256/e} X^i x^{(i)}(X^{256/e})`$ with blocks $`x^{(i)}`$ in $`\mathbb{Z}_q[Y]/(Y^e+1)`$. Over each root of $`Y^e + 1`$ lie $`256/e`$ slots, and the values of $`x`$ there are a Vandermonde image of the blocks' values at that root. At least $`e - s`$ roots carry no slot of $`J`$, so every block vanishes at them. Lift a nonzero block to centred integers. Its algebraic norm is a nonzero multiple of $`q^{e-s}`$, and is at most the $`e`$-th power of its Euclidean length, by the inequality of means over the embeddings. So one of its coefficients has size at least $`q^{1-s/e}/\sqrt{e}`$, that is 2,047, 1,448, 7,508 or 1,024. No $`s`$ cyclically consecutive blocks vanish, or $`s`$ consecutive coefficients would. So at least $`\lceil 256/(es) \rceil = 128, 32, 11, 8`$ coefficients have that size. Bound the $`7/8`$-th power of $`\prod_l\varphi(x_l)`$ by these coefficients alone (one fewer in $`\mathcal{T}'`$), and apply Hölder's bound to the eighth root that is left.

The sum is $`2^{-390.1}`$, decided at $`s = 3`$. With exact sums for one slot in place of the norm argument it is $`2^{-190.2}`$. Markov's inequality and a union over $`j`$ end the proof. ∎

Double precision is used for the sums of Lemma 7 and for step 3 of the proof of Lemma 12. All other figures on this page are computed with 60 digits or in interval arithmetic.

**Lemma 8 (one hint fewer).** Let $`Y`$ be a sum of independent bits with chances $`p_l \le p_0`$ and odds $`o_l = p_l/(1-p_l)`$ that sum to at most $`O`$. Then $`\Pr[Y \le 54] \ge R(O)\Pr[Y \le 55]`$, where $`R(O)`$ is the same ratio for a Poisson variable of mean $`O`$. If the odds sum to $`O`$ or more, $`\Pr[Y \le 55] \le \bar{h}(O) = \min_{z \le 1} z^{-55}\left((1 + z o_0)/(1 + o_0)\right)^{O/o_0}`$ with $`o_0 = p_0/(1-p_0)`$.

*Proof.* Write $`Y^{l}`$ for $`Y`$ without bit $`l`$. Then $`m\Pr[Y = m] = \sum_l p_l \Pr[Y^{l} = m-1]`$ and $`\Pr[Y = m-1] \ge (1-p_l)\Pr[Y^{l} = m-1]`$, so $`\Pr[Y = m-1] \ge (m/O)\Pr[Y = m]`$. Chain this down from 55. A Poisson variable meets it with equality. For the second claim, $`\mathbb{E}[z^Y] = \prod_l (1 + z o_l)/(1 + o_l)`$, whose logarithm is convex in each $`o_l`$ and so lies under its chord from 0 to $`o_0`$. ∎

Always $`O \le 1536 o_0`$, where $`1/R(O) = 17.4`$.

**Lemma 9 (cuts and rows in one attempt).** Fix $`a \ne 0`$ rational and a polynomial $`i`$. Let $`X`$ be the ideal number of hints given $`\mathbf{w}_1`$ and that the norm tests pass, and $`O`$ its sum of odds. Put $`\vartheta = (1 - 2/W)^{255} \gt 0.999`$. The ideal chance that an attempt is accepted and gives a row that cuts $`a`$ is at least

```math
\frac{p_{\mathrm{n}}\vartheta}{W}\mathbb{E}\left[\mathrm{wt}(ca)\Pr[X \le 54]\right] \ge \frac{p_{\mathrm{n}}\vartheta}{W}\mathbb{E}\left[\mathrm{wt}(ca) R(O) \Pr[X \le 55]\right],
```

with $`\mathbf{w}_1`$ uniform and $`\mathrm{wt}`$ the number of nonzero coefficients. The ideal chance that it is accepted with a tight coefficient in polynomial $`i`$ is at most $`512/(W(1 - p_0))`$ times the ideal chance of acceptance, $`p_{\mathrm{n}}\mathbb{E}[\Pr[X \le 55]]`$.

*Proof.* Given that the norm tests pass, $`\mathbf{w}_1`$ is uniform and the coefficients of $`\mathbf{r}_0`$ are independent and uniform on $`[-B, B]`$. For each $`j`$ with $`(ca)_j \ne 0`$, one end of the interval cuts $`a`$. Ask that coefficient $`j`$ is there and the other 255 are not tight. These events are disjoint, and each has chance $`\vartheta/W`$. Leaving out the two ends does not raise a hint's chance, since $`(n_l - 1)/(W - 2) \le n_l/W`$ when $`2n_l \le W`$. So the other hints are at most $`X`$ in the stochastic order, and at most 54 of them suffice. For the upper bound, with $`Y`$ the hints off $`j`$, $`\Pr[X \le 55] \ge (1 - p_0)\Pr[Y \le 55]`$. ∎

**From attempts to calls.** Let attempts in a call be independent. Each is accepted with chance $`p`$ and ends the call with no answer with chance $`p_\bot`$ (zero outside Theorem 3). With $`\Sigma = \sum_{l \lt L}(1 - p - p_\bot)^l \le L`$, the call is answered with chance $`p\Sigma`$, and an event inside acceptance of chance $`p'`$ per attempt shows with chance $`p'\Sigma`$. By Lemma 6, on a matrix with $`L\varepsilon^\star \le 2^{-20}`$ the passage from ideal to real moves $`W\pi_s`$ by at most $`512 \cdot 2^{-20} = 2^{-11}`$ and $`W\pi'`$ by less than $`2^{-9}`$. So $`\pi' \le (1 + 2^{-10})512/(W(1-p_0)) \lt 831/W`$.

## Proof of Theorem 3

Means over $`\mathbf{w}_1`$ run over the values at which SampleInBall returns. By Lemma 5, $`\mathrm{wt}(ca) \ge 1`$. For any $`O^\star`$, Lemma 8 gives $`\mathbb{E}[R(O)\Pr[X \le 55]] \ge R(O^\star)(\mathbb{E}[\Pr[X \le 55]] - \bar{h}(O^\star))`$. Multiply by $`p_{\mathrm{n}}\Sigma`$ and average over messages. A call cuts $`a`$ with chance

```math
\pi \ge \left(\vartheta R(O^\star)(\mathsf{ans} - L p_{\mathrm{n}} \bar{h}(O^\star)) - 2^{-11}\right)/W .
```

At $`O^\star = 150`$, $`L \le 13{,}107`$ and $`\mathsf{ans} \ge 1/2`$ this is $`0.179/W`$. The second form of Lemma 4 is then under $`2^{-256}`$ at $`Q_0 = 2^{33.2}`$. ∎

## Proof of Theorem 1

**The oracles give fresh values.** FIPS 204 calls SHAKE256 on inputs of 34 bytes (the seed), 66 (ExpandS, ExpandMask), 1,952 ($`tr`$), 130 ($`\mu`$, for an empty context and 64-byte messages), 128 (the nonce seed $`\rho''`$), 832 ($`\tilde{c}`$) and 48 (SampleInBall). Only the signer calls it while $`\mathcal{B}`$ collects signatures. Count the first $`L' = \min(L, 13{,}107)`$ attempts of a call, on which the two-byte counter of ExpandMask does not repeat. Later attempts only add valid inequalities.

In the *ideal run* $`\mathbf{A}`$, $`\mathbf{s}_1`$, $`\mathbf{s}_2`$, each $`\mathbf{y}`$ and each $`c`$ are independent and uniform on their sets. The real run is identical to it until two inputs meet, since the samplers reject and shuffle without bias. Distinct $`\mu`$ give distinct inputs for $`\rho''`$, with or without $`rnd`$. Inputs meet if two messages, two $`\mu`$, or two of $`\rho'`$ and the $`\rho''`$ are equal ($`3(Q_0+1)^2/2^{513}`$), if $`\mathbf{w}_1`$ repeats in a call ($`Q_0L'^2 2^{-6143}`$, by Lemma 6 (a)), or if two $`\tilde{c}`$ are equal ($`(Q_0L')^2/2^{385} \lt 2^{-311}`$).

Now $`c`$ is uniform on the $`\binom{256}{49}2^{49} = 2^{225.35}`$ challenges, and $`ca`$ has many nonzero coefficients.

**Lemma 10 (the weight of $`ca`$).** Let $`a`$ be rational with $`s \ge 1`$ nonzero coefficients. (a) $`\Pr[(ca)_j = 0] \le e_s = \sum_r \mathrm{Hyp}_s(r)\ell_r`$, where $`\mathrm{Hyp}_s(r) = \binom{s}{r}\binom{256-s}{49-r}/\binom{256}{49}`$, $`\ell_0 = 1`$, $`\ell_1 = 0`$ and $`\ell_r = \binom{r}{\lfloor r/2\rfloor}2^{-r}`$ for $`r \ge 2`$. (b) $`\Pr[\mathrm{wt}(ca) \le i] \le \Theta(i) = \binom{256}{i}3^i/(\binom{256}{49}2^{49})`$. (c) $`\mathrm{wt}(ca) \le \min(256, 49s)`$.

*Proof.* (a) $`(ca)_j`$ is a sum of $`r`$ nonzero terms with independent signs, and $`r`$ is hypergeometric. One term is never 0. For more terms, the Littlewood–Offord lemma in the form of [Erdős, 1945](https://static.renyi.hu/~p_erdos/1945-04.pdf) bounds the chance of any value by $`\ell_r`$. (b) For a set $`J`$ of $`i`$ positions, the rational $`c`$ with $`ca`$ supported in $`J`$ form a space of dimension $`i`$ over $`\mathbb{Q}`$, since $`a`$ is invertible. Some $`i`$ coordinates fix a vector of that space, so it holds at most $`3^i`$ ternary vectors, as in [Odlyzko, 1988](https://www-users.cse.umn.edu/~odlyzko/doc/arch/random.vectors.pdf). ∎

For example $`e_1 = 0.809`$, $`e_{45} = 0.264`$, $`e_{256} = 0.112`$ and $`\Theta(36) = 2^{-22}`$, $`\Theta(40) = 2^{-5.7}`$.

The limit on hints reweights the challenges, in a way that depends on the key. Let $`\bar{X}`$ count hints with the symmetric chances $`\bar{n}_l/W`$, so that it reads only $`c`$ and $`\mathbf{t}_0`$ and lies above $`X`$. Put $`h(c) = \Pr[\bar{X} \le 54 \mid c]`$ and $`\chi(\mathbf{t}_0) = \mathbb{E}_c[h(c)]`$.

**Lemma 11 (cuts, given $`\chi`$).** An answered call cuts $`a`$ with ideal chance at least $`\vartheta\Omega_s(\chi)/(W(\chi + 0.0817))`$, where

```math
\Omega_s(\chi) = \max\left(256\chi - \min\Big(256 e_s, \sum_{i=0}^{255}\min(\chi, \Theta(i))\Big),\ 256(1 - e_s) - \min(256, 49s)(1 - \chi)\right).
```

This bound does not fall as $`\chi`$ rises, and an attempt is accepted with ideal chance between $`p_{\mathrm{n}}\chi`$ and $`p_{\mathrm{n}}(\chi + 0.0817)`$.

*Proof.* By Lemma 9 we need $`\mathbb{E}[\mathrm{wt}(ca)h(c)] \ge \Omega_s(\chi)`$. With $`Z = 256 - \mathrm{wt}(ca)`$ and $`0 \le h \le 1`$, $`\mathbb{E}[Zh] \le \mathbb{E}[Z] \le 256e_s`$, and $`\mathbb{E}[Zh] = \sum_i \mathbb{E}[h;\ \mathrm{wt} \le i] \le \sum_i\min(\chi, \Theta(i))`$. Also $`\mathbb{E}[\mathrm{wt}\cdot(1-h)] \le \min(256, 49s)(1-\chi)`$.

For the chance of acceptance, $`X`$ and $`\bar{X}`$ can be coupled to differ with chance at most $`1536/W \lt 0.002935`$, and $`\Pr[\bar{X} = 55] \le 0.078762`$ whenever all chances are at most $`p_0`$. If the mean is at most 42, compare with a Poisson variable in the convex order, on the function $`\max(x - m, 0)/(55 - m)`$ for the best $`m \lt 55`$, which gives 0.0672. If it is larger, the variance $`V`$ is at least $`42(1-p_0)`$, and Fourier inversion bounds each point mass by $`e^{-V}I_0(V) \le 0.078762`$, with $`I_0`$ the modified Bessel function. The two parts sum to under 0.0817. Each branch of $`\Omega_s`$ is convex in $`\chi`$ and at most 0 at 0, so $`\Omega_s(\chi)/\chi`$ does not fall. ∎

**Lemma 12 (most keys sign often).** For uniform $`\mathbf{A}, \mathbf{s}_1, \mathbf{s}_2`$, $`\chi(\mathbf{t}_0) \ge 0.322`$ except with chance $`2^{-258}`$ (0.337 at $`2^{-192}`$, 0.354 at $`2^{-128}`$). A typical key has 0.99. No MLWE assumption is used. <sup>[proof](#proof-of-lemma-12), [computed](../code/calc/security/ladder-t0-chi.py)</sup>

**The count.** On a good key and matrix an attempt is accepted with chance over 0.0629. So a call is answered within 814 attempts but for $`2^{-76}`$, and with no bound on the loop some call passes 13,107 attempts with chance under $`Q_0 2^{-1228}`$. Lemma 4 with $`\pi_s = (\vartheta\Omega_s/(\chi + 0.0817) - 2^{-10})/W`$ gives $`2^{-322}`$ at $`Q_0 = 10^7`$, decided near $`s = 43`$, where $`W\pi_s \approx 33`$. The terms for keys ($`2^{-258}`$), matrices ($`2^{-345}`$) and meetings ($`2^{-310}`$) sum with it to under $`2^{-257}`$. ∎

A sharper Lemma 12 would win less than a factor of 3 at 192 bits. With $`\chi \ge 0.6`$ the figure would be $`2^{21.8}`$, and with $`\chi \ge 0.99`$ it would be $`2^{21.5}`$, compared with $`2^{23.0}`$.

## Proof of Lemma 12

**Step 1: from $`\chi`$ to a mean.** A bit of chance $`p_l \le p_0`$ lies under a Poisson variable of mean $`-\ln(1-p_l) \le p_l + 0.6811p_l^2`$. Let $`\Lambda(c)`$ sum these means. For all $`y \gt 0`$, $`\Pr[\mathrm{Poisson}(y) \ge 55] \le 0.014042y`$. So $`1 - \chi \le 0.014042\,\mathbb{E}[\Lambda]`$, and $`\mathbb{E}[\sum p_l^2] \le 49\lVert\mathbf{t}_0\rVert^2/W^2`$.

**Step 2: the mean is at most a sum over coefficients of $`\mathbf{t}_0`$.** Let $`x`$ be one coefficient of $`c\mathbf{t}_{0,i}`$, a signed sum over a uniform set $`Z`$ of 49 of the 256 coefficients $`t_l`$. From $`\lvert x\rvert = \frac{2}{\pi}\int_0^\infty (1 - \cos \alpha x)\alpha^{-2}d\alpha`$,

```math
\mathbb{E}[\max(\lvert x\rvert - 196, 0)] = \frac{2}{\pi}\int_0^\infty \frac{1 - \Phi(\alpha)\cos 196\alpha}{\alpha^2}d\alpha - 196, \qquad \Phi(\alpha) = \mathbb{E}_Z\prod_{l\in Z}\cos(\alpha t_l).
```

Fix $`\varsigma \gt 0`$, $`\alpha_0 = 1/4000`$ and $`\kappa = 0.03305`$. On $`[0, 1.024]`$ we have $`\ln\cos x \ge -x^2/2 - x^4/12 - \kappa x^6`$, since the series of $`-\ln\cos`$ has positive coefficients and the bound holds at the end. For $`\alpha \le \alpha_0`$, Jensen's inequality over $`Z`$ gives $`\Phi \ge e^{-y}`$ with $`y = \frac{49}{256}\sum_l(\alpha^2t_l^2/2 + \alpha^4t_l^4/12 + \kappa\alpha^6t_l^6)`$. Use the tangent $`e^{-y} \ge e^{-y_0}(1 + y_0 - y)`$ at $`y_0 = \varsigma^2\alpha^2/2`$, and $`\cos 196\alpha \ge 1 - (196\alpha)^2/2 \ge 0`$. Up to $`\pi/8192`$ both $`\Phi`$ and the cosine are nonnegative. Beyond, $`\lvert\Phi\rvert \le \frac{1}{256}\sum_l\lvert\cos\alpha t_l\rvert^{49}`$ by Maclaurin's inequality. Gaussian integrals then give, with $`\omega_0 = \sqrt{2/\pi}`$,

```math
\mathbb{E}[\Lambda] \le \frac{1536\,C_0}{W} + \sum_{t \in \mathbf{t}_0} G(t), \qquad W G(t) = 49\omega_0\left(\frac{t^2}{2\varsigma} + \frac{t^4}{12\varsigma^3} + \frac{3\kappa t^6}{\varsigma^5}\right) + \frac{2}{\pi}\int_{\pi/8192}^\infty \frac{\lvert\cos\alpha t\rvert^{49}}{\alpha^2}d\alpha + \frac{0.6811\cdot 49\,t^2}{W},
```

where $`C_0 = \frac{\omega_0}{2}\left(\varsigma + \frac{3\cdot 196^2}{2\varsigma}\right) - 196 + \frac{2}{\pi}\left(\alpha_0^{-2} + \varsigma^2/2\right)e^{-\varsigma^2\alpha_0^2/2}/(\varsigma^2\alpha_0)`$. For a typical key the bound comes out at 39.9, compared with a sampled value of 39.1. <sup>[computed](../code/calc/security/ladder-t0-checks.py)</sup>

**Step 3: the distribution of $`\mathbf{t}_0`$.** Let the five polynomials of $`\mathbf{s}_1`$ vanish together at exactly $`\nu`$ slots. Over a uniform row of $`\mathbf{A}`$, $`(\mathbf{A}\mathbf{s}_1)_i`$ is uniform on the multiples of a monic polynomial of degree $`\nu`$. So the top $`256 - \nu`$ coefficients of each $`\mathbf{t}_i`$ are uniform on $`\mathbb{Z}_q`$ and independent across rows, and $`\mathbf{s}_2`$ only shifts them. The low part of such a coefficient has mass $`1024/q`$ at 0 and $`1023/q`$ at each other value of $`(-2^{12}, 2^{12}]`$. One polynomial with coefficients uniform on $`[-4,4]`$ vanishes at $`\nu`$ given slots with chance at most $`q^{-\nu}\mathcal{T}_\varphi(J)`$ for $`\varphi(x) = \lvert\sin 9\alpha/(9\sin\alpha)\rvert`$. For one slot the sum over the 16,368 cosets of the 512th roots of unity gives $`\mathcal{T}_\varphi \le 1 + 2^{-695}`$. So $`\nu \ge 1`$ has chance at most $`2^{-106.9}`$, which also serves for $`\nu = 2`$ to 5. Hölder's bound of Lemma 7 gives at most $`2^{-123.7}`$, $`2^{-141.8}`$, …, $`2^{-261}`$ for $`\nu \ge 6, 7, …, 14`$.

**Step 4: the tail.** For each $`\nu \le 13`$, bound $`G`$ by its largest value on the $`6\nu`$ other coefficients, and apply Chernoff's bound to the independent rest, at a level of $`2^{-262}`$ over the chance of $`\nu`$. The cases sum to $`14 \cdot 2^{-262} + 2^{-261} = 2^{-258}`$. The worst is $`\nu = 0`$, with $`\mathbb{E}[\Lambda] \le 48.22`$ at $`\varsigma = 20{,}196`$, and $`1 - 0.014042 \cdot 48.22 \gt 0.322`$. The other two levels take $`2^{-198}`$ and $`2^{-134}`$ per case, with $`\nu \le 10`$ and $`\nu \le 6`$, and give 47.18 at $`\varsigma = 19{,}533`$ and 45.94 at $`\varsigma = 18{,}871`$. ∎

## Proof of Corollary 2

Whether each $`P_i`$ is a single point is a function only of $`\mathbf{A}`$, $`\mathbf{s}_1`$, $`\mathbf{s}_2`$ and the values $`\mathbf{y}`$ and $`c`$ in each attempt. Apart from that, it does not depend on $`\rho`$, $`tr`$, $`\mu`$ or $`\tilde{c}`$, and no adversary is involved. This lets the analysis treat these strings as secret keys, even though they are public in use.

Define a test $`F`$ on those values. It is true if the calls take more than $`20Q_0`$ attempts in all, if a polynomial has more than $`2^{15}`$ rows, if a call passes 13,107 attempts, if a sampler reads twice the limit of FIPS 204's appendix C, or if the rows of a polynomial leave a direction uncut. If $`F`$ is false, all calls end and each $`P_i`$ is one point, so $`\mathsf{fail} \le \Pr[F]`$. The test knows $`\mathbf{t}_0`$, so it finds the rows, and a rank test with one linear program of at most $`2^{15}`$ rows per polynomial decides the last clause. Replace the outputs of SHAKE by those of random functions in the order of Table 3.

**Table 3.** The eight steps. Each input is the key followed by the rest.

| Step | Output | Key, bytes | Keys | Inputs under a key |
|-|-|-|-|-|
| 1 | $`(\rho, \rho', K)`$ | the seed, 32 | 1 | 1 |
| 2 | streams of ExpandS | $`\rho'`$, 64 | 1 | 11 |
| 3 | streams of ExpandA, then $`tr`$ | $`\rho`$, 32 | 1 | 30 under SHAKE128, then 1 under SHAKE256, chosen adaptively |
| 4 | $`\mu`$ | $`tr`$, 64 | 1 | $`Q_0`$ |
| 5 | $`\rho''`$ | $`K`$, 32 | 1 | $`Q_0`$ |
| 6 | streams of ExpandMask | $`\rho''`$, 64 | $`Q_0`$ | 5 an attempt |
| 7 | $`\tilde{c}`$ | $`\mu`$, 64 | $`Q_0`$ | 1 an attempt, chosen adaptively |
| 8 | stream of SampleInBall | $`\tilde{c}`$, 48 | $`20Q_0`$ | 1 |

Before step $`j`$ its keys are uniform and independent, as outputs of random functions at distinct inputs, and the rest of the run uses them only as keys of this step. In step 3 the public key is $`\rho`$ followed by the packed $`\mathbf{t}_1`$, so $`tr`$ is one more output under $`\rho`$, and the premise is a joint one on both functions. The string $`\mu`$ is also an input in step 5, which therefore comes before step 7, and after it $`\rho''`$ is independent of $`\mu`$. So a program with oracle access to the functions of step $`j`$ draws the earlier outputs itself, computes the later ones with SHAKE, stops at the limits of $`F`$ and outputs $`F`$. Its advantage is $`\mathsf{Adv}_j`$. Inputs are distinct unless two messages or two $`\mu`$ are equal or $`\mathbf{w}_1`$ repeats in a call. The bounds of Theorem 1 apply, since $`\mu`$, $`\mathbf{A}`$ and $`\mathbf{y}`$ are ideal before steps 5 and 7 read them. Equal keys within a step count in $`\mathsf{Adv}_j`$.

After step 8 the run is the ideal run of Theorem 1. There, on a good key and matrix, the first two clauses of $`F`$ have chance under $`2^{-9000}`$, by Chernoff's bound at the rates 0.0629 and $`831/W`$. A sampler passes twice its limit only if both halves of the stream fall short, with chance at most $`2^{-512}`$ per use. The other clauses were bounded above. For the streaming solver, let $`F`$ run that solver in place of the clauses on rows. ∎

Steps 1, 2, 5 and 6 involve keys that ML-DSA already keeps secret. In steps 3, 4, 7 and 8, all the premise says is that outputs on random inputs pass one fixed statistical test. No step depends on the inputs of different uses having different lengths.

## Proof of Theorem 4

For the streaming solver we use the relaxation method of [Agmon, 1954](https://doi.org/10.4153/CJM-1954-037-2) and [Motzkin and Schoenberg, 1954](https://doi.org/10.4153/CJM-1954-038-x), applied to fresh inequalities. The key is held fixed, and calls are independent. Here $`g`$ is such that for all real $`a`$ a call gives a row with $`\mathbb{E}[(ca)_j^2;\ \text{the row cuts } a] \ge 49g\lVert a\rVert^2/W`$.

*The contraction.* Put $`a = x - \mathbf{t}_{0,i}`$. Each half-space holds $`\mathbf{t}_{0,i}`$ and its normal has squared length 49, so a projection lowers $`\lVert a\rVert^2`$ by at least the squared violation over 49. A row that cuts $`a`$ is violated by $`\lvert(ca)_j\rvert`$. The call is independent of $`a`$, so $`\mathbb{E}\lVert a\rVert^2`$ shrinks by $`1 - g/W`$ per call, from at most $`2^{32}`$. Rounding is right once $`\lVert a\rVert^2 \lt 1/4`$. By Markov's inequality all six rounded points are right except with chance $`6\cdot 2^{34}e^{-gQ_0/W}`$.

*The rate.* Lemma 9 holds with $`\lVert ca\rVert^2`$ in place of $`\mathrm{wt}(ca)`$, and $`\lVert ca\rVert^2 = \frac{1}{256}\sum_\zeta\lvert c(\zeta)\rvert^2\lvert a(\zeta)\rvert^2`$ over the complex roots of $`X^{256}+1`$. So we bound $`\mathbb{E}[h(c)\lvert c(\zeta)\rvert^2] = \int_0^\infty\mathbb{E}[h;\ \lvert c(\zeta)\rvert^2 \gt y]dy`$ from below. The value $`c(\zeta)`$ is a signed sum of 49 unit vectors in the plane. By [Kleitman, 1965](https://eudml.org/doc/170482) it lies in the open unit disc with chance at most $`\binom{49}{24}2^{-49} \lt 0.1123`$. At least 25 of the vectors have a real part, or 25 an imaginary part, of size $`1/\sqrt2`$ or more. So by Erdős's theorem $`\lvert c(\zeta)\rvert^2 \lt 2`$ has chance at most $`2\binom{25}{12}2^{-25} \lt 0.3100`$. The integral is at least $`(\chi - 0.1123) + (\chi - 0.3100)`$, with a negative part left out (as in the other parameter sets), and in the ideal distribution an answered call has the rate $`\vartheta(2\chi - 0.4223)/(49(\chi + 0.0817))`$, which rises with $`\chi`$. Lemma 6 (b), weighted by $`(ca)_j^2`$ with $`\lVert ca\rVert \le 49\lVert a\rVert`$, lowers $`g`$ by at most $`49 \cdot 2^{-20}`$. With the smaller shifts of the count above this is under $`2^{-14}`$, so $`g \ge 0.0111`$ at $`\chi \ge 0.322`$.

*The sum.* Fixed-point numbers with 170 fractional bits serve. A rounding error of squared length at most $`256\cdot 4^{-170}`$ per update lowers the rate by a hundredth and adds under $`2^{-270}`$ to the mean. At $`Q_0 = 2^{33.2}`$ the terms are $`2^{-262}`$ (contraction), $`2^{-265}`$ (rounding), $`2^{-258}`$ (keys), $`2^{-345}`$ (matrices) and $`2^{-291}`$ (meetings of inputs, as in Theorem 1). ∎

The proved rate is much lower than the measured one, which is about 1. A measurement follows one path on a few keys, but $`g`$ is a minimum over all directions and almost all keys, and for that reason the measurement is no substitute for the bound.

## Constants for the three parameter sets

**Table 4.** The constants of the proofs <sup>[computed](../code/calc/security/ladder-t0-counts.py), the rows on matrices and zero slots [here](../code/calc/security/ladder-t0-fourier.py) and those on Lemma 12 [here](../code/calc/security/ladder-t0-chi.py)</sup>

| | ML-DSA-44 | ML-DSA-65 | ML-DSA-87 |
|-|-|-|-|
| $`W = 2(\gamma_2 - \beta) - 1`$ | 190,307 | 523,383 | 523,535 |
| $`p_0`$; $`p_{\mathrm{n}}`$ | 0.5; 0.2327 | 0.3831; 0.1953 | 0.4692; 0.2580 |
| attempts before the counter repeats | 16,384 | 13,107 | 9,362 |
| mean of $`\varepsilon_j`$; bad matrices at that $`L`$ | $`2^{-292}`$; $`2^{-248}`$ | $`2^{-390}`$; $`2^{-345}`$ | $`2^{-491}`$; $`2^{-447}`$ |
| $`W\pi'`$ at most | 1,025 | 831 | 966 |
| $`O^\star`$; $`W\pi`$ in Theorem 3 | 240; 0.163 | 150; 0.179 | 215; 0.170 |
| constant of Lemma 11 | 0.0762 | 0.0817 | 0.0755 |
| constants of Lemma 12, step 1 | 0.7726; 0.009977 | 0.6811; 0.014042 | 0.7458; 0.010584 |
| $`\varsigma`$; $`\mathbb{E}[\Lambda]`$ at most | 17,427; 82.27 | 20,196; 48.22 | 21,615; 70.22 |
| a common zero slot of $`\mathbf{s}_1`$ | $`2^{-83.9}`$ | $`2^{-106.9}`$ | $`2^{-152.9}`$ |
| $`\chi`$ at least; but for this share of keys | 0.170; $`2^{-129}`$ | 0.322; $`2^{-258}`$ | 0.256; $`2^{-258}`$ |
| the bound of Lemma 4 at that $`Q_0`$ | $`2^{-755}`$ | $`2^{-322}`$ | $`2^{-265}`$ |
| collisions of $`\tilde{c}`$ in Theorem 1 | $`2^{-181}`$ | $`2^{-311}`$ | $`2^{-440}`$ |
| small discs in Theorem 4 | 0.1254; 0.3364 | 0.1123; 0.3100 | 0.1026; 0.2799 |

For ML-DSA-44 the test $`\lVert c\mathbf{t}_0\rVert_\infty \lt \gamma_2`$ can fail. As a function of $`c`$ and $`\mathbf{t}_0`$ only, the test enters $`h(c)`$ as a factor. It further guarantees $`2n_l \le W`$, with a margin of one, as needed for Lemma 9. In step 1 of Lemma 12 the chance that the test fails is then added, and by Maclaurin's inequality this chance is at most $`2048e^{-\alpha\gamma_2}(1 + (\cosh 4096\alpha - 1)m_2)^{39}`$ for any $`\alpha \gt 0`$. Here $`m_2 = 0.603`$ is an upper bound on the mean of $`t^2/2^{24}`$ in each polynomial, obtained from a separate Chernoff bound, and the term is below 0.0086.
