# Simulating the honest signers in unforgeability proofs

Here we describe how our unforgeability proofs answer for the honest signers without the key. The designs are introduced in the [tour](../../tour.md). A reduction must simulate the honest parties without knowing the key, and then convert a forgery into a solution of a hard problem. For ML-DSA the second half involves only the verifier and the key distribution. Consequently one argument covers every design, and simulating signing is the only design-specific step. Most of our proofs proceed in three steps (simulate signing, replace the key, extract a solution) and differ in the four respects set out below. A few proofs instead get their signatures from a standard signer, one that runs unmodified FIPS 204.

## The forgery game and the lattice problems

In the [forgery game](definitions.md) the adversary controls the coordinator, the network and the corrupt parties, and observes every message. A *simulator* takes the place of the honest parties without knowing the key. Anything the simulator can produce may be revealed by the protocol without loss of security. Hence each capability that an assumption grants the simulator lets the protocol open more values and compute less in secret.

Ordinary unforgeability relies on the two lattice problems used in the proof for ML-DSA itself, and the [strong form](definitions.md#strong-unforgeability-and-uniqueness-of-the-response) needs MSIS in addition. *MLWE* states that $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ with short secrets is indistinguishable from a uniform vector. *SelfTargetMSIS* states that no adversary can forge under a uniform $`\mathbf{t}`$, a key with no secret. Precisely, the task is to find a digest $`\mu`$, high bits $`\mathbf{w}_1`$ and short $`(\mathbf{z}, \mathbf{e})`$ satisfying the equation below, where $`c`$ is the hash of $`\mu \Vert \mathbf{w}_1`$:

```math
\mathbf{A}\mathbf{z} + \mathbf{e} - c\mathbf{t} = 2\gamma_2\mathbf{w}_1
```

Here $`2\gamma_2\mathbf{w}_1`$ gives the centres of the rounding cells named by $`\mathbf{w}_1`$. It follows that $`\mathbf{A}\mathbf{z} - c\mathbf{t}`$ has to lie near those centres, with $`\mathbf{e}`$ the difference from them. A standard public key omits the low bits $`\mathbf{t}_0`$ of $`\mathbf{t}`$, and the hint in the signature corrects the error $`c\mathbf{t}_0`$ (details in [ML-DSA](mldsa.md)). In our games the adversary receives all of $`\mathbf{t}`$. Figure 1 shows the structure of the proofs.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/methods-recipe-dark.svg">
  <img src="../../figures/methods-recipe.svg" width="640" alt="Four games in a column, with two exits to ML-DSA itself.">
</picture>

**Figure 1.** How the proofs are structured. Step 1 depends on the design, while steps 2 and 3 together form one lemma. The dashed exits lead to the unforgeability of ML-DSA itself, with $`\mathbf{t}_0`$ public.

## Step 1: simulating signing from the public key

We begin with a single standard signer. Its tests read only $`\mathbf{z}`$, $`\mathbf{A}\mathbf{z} - c\mathbf{t} = \mathbf{w} - c\mathbf{s}_2`$ and $`c\mathbf{t}_0`$, and any party that knows all of $`\mathbf{t}`$ can compute these from $`c`$ and $`\mathbf{z}`$. Hence the simulator works backwards: it draws the hash value $`\tilde{c}`$, which determines $`c`$, then draws $`\mathbf{z}`$ and runs the tests. When they pass, it computes $`\mathbf{w}_1`$ and the hint and sets $`H(\mu \Vert \mathbf{w}_1) = \tilde{c}`$.

In other words, the random oracle is programmed at the challenge. An *attempt* means one nonce used with one challenge, and $`\mu \Vert \mathbf{w}_1`$ is its hash input. A simulation is *key-independent*, or *key-free*, if it draws accepted responses from public values only. The adversary can notice the programming only if it had already queried that hash input, and $`\mathbf{w}_1`$ has far too much entropy for that. The argument is the published proof ([Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916)); its treatment of rejected attempts was corrected by [Barbosa et al., 2023](https://eprint.iacr.org/2023/246) and [Devevey et al., 2023](https://eprint.iacr.org/2023/245) <sup>[Lean](../../lean/Common/Ladder/Statement/Stock.lean "ChosenMessage")</sup>.

With several signers the simulation must cover only the honest part, while the corrupt parties see every attempt and pick their inputs adversarially. Threshold Raccoon ([del Pino et al., 2024](https://eprint.iacr.org/2024/184)) follows the same outline with a verifier of its own. In a threshold simulation, four points need settling.

1. *Binding the hash input.* The simulator must know the final $`\mathbf{w}_1`$ before the adversary is able to compute it. Hence the corrupt contributions are bound first, through a commitment or an MPC input that the simulator can read, and an honest contribution comes last. Without this ordering the adversary picks its part after seeing the others, and a birthday search produces a forgery within a single session <sup>measured, scaled: [unaided Moulin](../../code/calc/security/attacks-moulin-unaided-online.py), [a late sum](../../code/calc/security/attacks-rime-late-sum.py)</sup>; across many concurrent sessions the adversary can follow the approach of the [ROS attacks](https://eprint.iacr.org/2020/945) on two-round Schnorr schemes.
2. *Accepted responses.* An accepted response must not depend on the key. This is ensured either by a rejection test or by wide noise that hides the key until a budget of leaked values runs out.
3. *Rejected attempts.* For a single signer, a rejected attempt reveals nothing. In a threshold protocol the commitment and the challenge are public already, so their distribution must be the same in accepted and rejected attempts, and the response must [stay hidden](../across/conditional-release.md) even if the coordinator misreports the verdict.
4. *Embedding the instance.* Key generation must be under the simulator's control, so that the group's $`\mathbf{t}`$, or one honest piece of it, is the instance the reduction receives.

Differences between real and simulated sessions accumulate, and they can be bounded in two ways. Because statistical distance is additive, a security level of $`\lambda`$ bits over $`Q_s`$ sessions requires each session's distance to be about $`2^{-\lambda}/Q_s`$.

The *Rényi divergence* $`R_a`$ of order $`a`$ is a power mean of the ratio of real to simulated probabilities, and it multiplies across sessions. If every session has divergence $`R_a`$, a success probability $`\varepsilon`$ in the simulated game corresponds to at most $`(R_a^{Q_s}\varepsilon)^{1-1/a}`$ in the real one ([Bai et al., 2018](https://eprint.iacr.org/2015/483)). The bound also holds for adaptive, interleaved sessions, provided they share no state or coins <sup>[Lean](../../lean/Common/Ladder/Statement/Interleave.lean "Interleaved")</sup>. A divergence of $`1 + 1/Q_s`$ per session is then sufficient, because $`R_a^{Q_s}`$ remains below $`e`$; this permits much less noise ([Prest, 2017](https://eprint.iacr.org/2017/480), section 3.3). The exponent $`1 - 1/a`$ loses about $`\lambda/a`$ bits, which is below half a bit for $`a = 512`$ and $`\lambda = 192`$.

Table 1 shows how each design handles the four points. Every mechanism is explained on the page for that design; the *cover* of unaided Moulin (a mask built from MAC check values that vanishes on a true pass) and Graupel's *lock* are explained under [conditional release](../across/conditional-release.md).

| Design | 1. Bound first by | 2. Accepted response | 3. Rejected attempt | 4. Instance embedded in |
|-|-|-|-|-|
| [Rime](../test-split/rime.md) | commitments under hashed pads, opened once message, signer set and sum are fixed | local Gaussian rejection, Rényi | $`\mathbf{w}^{(i)}`$ is statistically uniform; the party withholds its response | the one piece that the corrupt parties lack |
| [Unaided Moulin](../test-hidden/moulin-unaided.md) | MPC inputs, read by trapdoors | one joint Gaussian test, Rényi | local noise makes $`\mathbf{w}`$ uniform; a cover hides $`\mathbf{z}`$ | the MPC's output |
| [Majority Moulin](../test-hidden/moulin-majority.md) | Shamir shares that the honest majority holds | the same test | shared noise makes $`\mathbf{w}`$ uniform; the accept bit opens first, and $`\mathbf{z}`$ only if it is 1 | the MPC's output |
| [Graupel](../test-hidden/graupel.md) | hash commitments to masked shares of $`\mathbf{w}`$; the honest part opens last | the same test, under FHE | noise makes $`\mathbf{w}`$ uniform; a lock hides $`\mathbf{z}`$ | the output of key generation, once the encrypted table is made uniform |
| [Nilas](../test-skipped/nilas.md) | hash commitments one round ahead | no test; all leaks follow from one noisy copy of the share | none is rejected in secret | one honest party's share (in [Flurry](../test-skipped/flurry.md), where the key is dealt in short pieces, the piece of an honest dealer that signed for the key) |

**Table 1.** How each proof simulates signing. Each design's page states how far its proof is carried.

## Steps 2 and 3: replacing the key and extracting a solution

Once step 1 is done, no code reads the secret. Its only way in is through $`\mathbf{t}`$. Taken together, the adversary and the simulator make up a forger that is given a public key but no signatures. When the key follows the standard's distribution, the argument is complete at this point, since a forger of this kind breaks the *no-message unforgeability* of ML-DSA in the variant that reveals all of $`\mathbf{t}`$. In every other case, step 2 invokes MLWE to swap $`\mathbf{t}`$ for a uniform vector. This happens at the key's distribution or, when the corrupt parties hold pieces of the key, at the distribution of the embedded piece (for Nilas and Flurry, given its noisy copy).

At this point a forgery amounts to a solution obtained purely via the hash function, and step 3 extracts a SelfTargetMSIS solution from it. For this, the hash input of the forgery must be one that the simulator never programmed. Provided no attempt on the forged message opened a commitment, that is guaranteed unless two messages have the same digest $`\mu`$. Suppose some attempt did open one and an honest signer never released its response. Then the forgery may reuse the hash input of that attempt, and how the argument continues is specific to the design.

- In designs where the [accept bit stays hidden](../across/conditional-release.md) until the response, the proof has programmed the hash input only for a bit of 1, and the loss from guessing on a 0 is a bit or two.
- When the bit is opened first, as in majority Moulin, an opened pass is treated as the release.
- Nilas lacks such a bit and absorbs the loss of a guess among the nonces of one key.

With that settled, the forged $`\tilde{c}`$ is a genuine hash value. Bounding the gap $`\mathbf{e} = 2\gamma_2\mathbf{w}_1 - (\mathbf{A}\mathbf{z} - c\mathbf{t})`$ makes the forgery a SelfTargetMSIS solution, and the verifier's slack supplies this bound. The hint can move a coefficient only into the adjacent cell on its nearer side, so the centre is at distance at most $`2\gamma_2 + 1`$ from the verifier's value. Restoring $`\mathbf{t}_0`$ then shifts that value by $`c\mathbf{t}_0`$, of size at most $`49 \cdot 2^{12}`$:

```math
\lVert(\mathbf{z}, \mathbf{e})\rVert_\infty \le 2\gamma_2 + 1 + 49 \cdot 2^{12} = 724{,}481
```

The same bound appears in the security proof of ML-DSA-65 itself. There the hash is [called twice](../../proofs/ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard) in the way the verifier calls it, first for $`\tilde{c}`$ and then to expand $`\tilde{c}`$ into $`c`$. Hence no-message forgery reduces losslessly to SelfTargetMSIS and to MLWE at the key's distribution, for any key distribution, provided the secret is drawn independently of $`\mathbf{A}`$ <sup>[Lean](../../lean/Common/Ladder/Statement/Forgery.lean "KeyOnlyForgery")</sup>.

The theorems obtained this way follow one template. A typical instance is

```math
\Pr[\text{forgery}] \le \varepsilon_{\text{machinery}} + G \cdot F \cdot \big(\mathsf{Adv}^{\mathrm{mlwe}} + \mathsf{Adv}^{\mathrm{stmsis}} + \varepsilon_{\text{prog}}\big)^{1 - 1/a} + G \cdot \varepsilon_{\text{cut}}
```

with the following terms.

- $`\varepsilon_{\text{machinery}}`$ is a separate bound for the mechanism computing the signature, namely the channels, MPC and encryption.
- $`G`$ counts the key generations that were started, covering the guess of which key comes under attack. Runs that abort are included, because a cheater may keep aborting until it gets a key it likes. Fixing $`b`$ chosen bits of the key needs roughly $`2^b`$ runs <sup>computed: [unaided Moulin](../../code/calc/security/attacks-moulin-unaided-keys.py), [Rime](../../code/calc/security/attacks-rime-runs.py)</sup>. In key generation for [Rime on a ramp key](../test-split/rime-wider.md#a-ramp-key-under-an-honest-majority), a single cheater ended 37 of 40 runs by staying silent without being named, thereby fixing four bits of $`\rho`$ <sup>[measured](../../code/experiments/attacks-earned/tests/ramp_keys.rs)</sup>. [Runs that end on a failed test in view](../../proofs/many-keys-runs.md#2-failed-tests) can be accounted for by one small factor overall. This needs assumptions about when coins are drawn and what the tests read. Those assumptions rule out tests like Rime's key check, and unaided Moulin is handled by [a separate proof](../../proofs/moulin-unaided-restarts.md#2-results).
- $`F`$ denotes a small constant, and the Rényi steps are the source of the exponent $`1 - 1/a`$. The term $`\varepsilon_{\text{cut}}`$ covers both bad matrices and the tail removed by a rejection test. In [unaided Moulin](../../proofs/moulin-signing.md#2-the-theorem), [majority Moulin](../../proofs/moulin-majority.md#4-the-reduction-for-one-key) and [Graupel](../../proofs/graupel.md#4-the-proof-in-one-page) it amounts to between $`2^{-139}`$ and $`2^{-133}`$ per key.
- $`\varepsilon_{\text{prog}}`$ denotes the probability that a programmed hash input was queried early or that two messages share a single $`\mu`$.

A single theorem captures this template under four conditions <sup>[Lean](../../lean/Common/KeyOnly/Statement/Lattices.lean "ToLattices")</sup>:

- the ideal signer is simulated from $`\mathbf{t}`$ in statistical or Rényi steps, whatever function stands for the hash that SampleInBall reads (an error that depends on the key and the challenge, such as a cut on $`c\mathbf{s}`$, enters [by its mean over the key](../../lean/Common/KeyOnly/Statement/Challenge.lean "OrdinaryReading"), with the ending at no-message, or key-only, forgery);
- one key is drawn before the adversary acts;
- the adversary adds no term to the key;
- the forgery is on a message on which no attempt opened.

Across the designs the steps come in different orders, and the terms shift accordingly. In Graupel the lattice terms for the mechanism sit inside the power. In unaided Moulin the preprocessing term is multiplied by $`G`$. Nilas and Flurry need no power, but they count every share or piece drawn in place of $`G`$.

For every design in Table 1 the main reduction is *straight-line*. It executes the adversary a single time, with no rewinding, which spares it the square-root loss that forking incurs. Straight-line execution is also the first requirement of a [quantum proof](../methods/quantum.md). Such a proof must, in addition, replace every step that reads the adversary's queries. A handful of our arguments do use rewinding. The [lattice aggregate](../aggregate/lattice-aggregate.md) proof and the [one open session](../test-split/one-open-session.md) sketch keep roughly half the security level or less. The [two nonces](../test-hidden/two-nonces.md) sketch establishes no security level.

## Reduction to a standard signer

Programming the challenge is possible only in the random oracle model. Consider instead a standard key, where every accepted attempt is one pass of the standard's signing loop. In that case the reduction simulates the rejected attempts directly, queries a signing oracle for each accepted one, and presents the combination as a protocol transcript (Figure 2).

The reduction needs a rule for when to query the oracle. The true pass rate varies with the key. Yet the standard's tests pass at close to the same rate when a uniform vector takes the place of $`\mathbf{w} - c\mathbf{s}_2`$.<sup>[proof](../../proofs/gyre.md#4-proof-of-theorem-1)</sup> The decision is therefore left to a biased coin, and no secret is needed to set the bias. For a design that tests beyond the standard, an oracle answer that fails the further test is presented as a rejected attempt.

The bound obtained this way holds for any fixed hash function, SHAKE256 among them <sup>[proof](../../proofs/key-only-routes.md#1-a-fixed-hash)</sup>. Its endpoint is the unforgeability of a standard signer with fresh nonces and a public $`\mathbf{t}_0`$, plus a statistical term on the matrix. The statistical term is an assumption about SHAKE128, which is used to expand $`\mathbf{A}`$ from its seed. Under [Gyre's short masks](../test-opened/gyre-reduction.md), each attempt adds one MLWE term.

A reduction of this kind passes the challenger's key to the adversary unchanged, and at every hash that the verifier reads it answers with the true hash function. This class is what we mean by *key-preserving black-box reductions*. They are allowed to rewind and to set oracles that the verifier never reads. For Schnorr signatures, there are known limits on reductions of this class ([Fischlin and Fleischhacker, 2013](https://eprint.iacr.org/2013/140); [Kiltz, Masny and Pan, 2016](https://eprint.iacr.org/2016/191)).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/exact-splice-dark.svg">
  <img src="../../figures/exact-splice.svg" width="640" alt="A strip of real attempts above a strip of simulated ones, with the accepted frame taken from a standard signer.">
</picture>

**Figure 2.** Reduction to a standard signer. Without the key, the simulator constructs the rejected attempts and hashes them with the true hash function. The accepted attempt is the output of a standard signer. A marked dot is a coefficient that fails a test, and $`\varepsilon/2`$ is the statistical term on the matrix.

The choice between the two kinds of proof is weighed against what the protocol costs. For a reduction to a standard signer, the response must fill the standard's box, the tests must be those of the standard, and any test beyond them must be of a kind that can be checked on a standard signature. In MPC this is expensive. The exact tests may be [run in secret](../test-hidden/exact-tests.md) or, as [Gyre](../test-opened/gyre-reduction.md) does, made public. Programming the challenge places no constraint on the distributions. With a Gaussian nonce, [one scalar test](../test-hidden/one-scalar-test.md) replaces the 2,816 comparisons of the standard's tests.

Reducing to a single signer is well established. Threshold DSS ([Canetti et al., 1999](https://doi.org/10.1007/3-540-48405-1_7)), three-round Schnorr ([Lindell, 2024](https://eprint.iacr.org/2022/374)) and signing under threshold FHE ([Boneh et al., 2018](https://eprint.iacr.org/2017/956)) are each proved by a reduction to the single signer. For two-round FROST the proofs lead instead to one-more discrete logarithms ([Bellare, Tessaro and Zhu, 2022](https://eprint.iacr.org/2022/833), section 5) or, through a heuristic step, to the usual discrete-logarithm problem ([Komlo and Goldberg, 2020](https://eprint.iacr.org/2020/852)). In neither case is the target a single Schnorr signer.

## Scope of the argument

- The argument is about the signature distribution. The mechanism that computes it has [assumptions particular to it](assumptions.md).
- Both exits to ML-DSA disclose $`\mathbf{t}_0`$, which is absent from a standard key, and [one further step](assumptions.md#the-low-bits-of-the-public-key) gets rid of it. In these games the signer also samples its key and nonces. The standard instead [derives them from seeds](../../proofs/ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard).
- The games fix an honest party in advance. [Adaptive corruption](../across/adaptive.md) would need either a guess of the corrupt set or a further idea.
- The argument handles one committee. Each hop has to be checked again for [committees named during the game](../../proofs/late-committees.md), because with them the adversary picks labels, members and thresholds after seeing hash values and earlier messages.
- A lower bound limits the reduction to a standard signer. If ML-DSA is strongly unforgeable, a classical key-preserving black-box reduction that does not program the hash [reveals only its signer's answers](../walls/rung-one-costs.md), which means designs with narrow Gaussian responses cannot use it <sup>[Lean](../../lean/LowerBounds/Reductions/Main.lean "shownSignatures, narrowResponses")</sup>.
- The argument is silent on progress and blame. The reductions' running time includes all honest work, which [we count](../methods/formal-methods.md) only for some designs.

Further sources for the Rényi steps are in [the lemmas between the problems](../../proofs/ladder-lemmas.md).

## Further material

- [The problems, and the lemmas between them](../../proofs/ladder-lemmas.md): exact statements and their proofs.
- [Key-only forgery](../../proofs/key-only.md): step 1, as one theorem about any signer simulated from $`\mathbf{t}`$.
- [The ladder of assumptions](assumptions.md): the point where the proof of each design ends.
