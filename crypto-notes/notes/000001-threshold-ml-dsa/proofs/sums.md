# Keys that are sums of pieces

In Rime, Nilas and Flurry the key is a sum $`\mathbf{s} = \sum_j \mathbf{s}^{(j)}`$ of short pieces drawn by the parties themselves. A forgery under such a key is not a forgery of ML-DSA, as such a key is not distributed like an ML-DSA key. The proofs of all three designs need to know what such a forgery reduces to, and this page settles that question. We model hashes as random oracles and take queries to be classical unless a result states otherwise. We rank assumptions as [the ladder of assumptions](../ideas/ground/assumptions.md) does, and [ladder-lemmas.md](ladder-lemmas.md) collects the generic lemmas. The commitment in section 1 is the one protocol component this page specifies. Its principal results are these.

1. Provided one hidden piece is distributed as a stock secret plus independent noise, there are two tight reductions, and both are valid for quantum queries wherever a design's own steps to its core game are. The first targets the MLWE and SelfTargetMSIS instances of ML-DSA-65 (rung 2). The second targets key-only forgery against stock ML-DSA-65, with two invocations of its MLWE instance. A third reduction involves no decision problem. Its targets are stock unforgeability and MSIS, and it loses a square root if the reduction knows the other pieces, a fourth root if it does not (section 2).
2. Up to a multiplicative factor, a discrete Gaussian centred anywhere has that form, and at widths of 6 in $`\mathbf{s}_2`$ and 13 in $`\mathbf{s}_1`$ the factor is smaller than 2. That puts the cores of Nilas and Flurry on rung 2, with a factor that accounts for the number of keys (section 3).
3. Assuming one particular MSIS instance is hard, no reduction in a natural class reaches stock unforgeability with no further premise while losing less than about 50 bits (section 4).
4. Sharing a stock key, made by a dealer or by MPC, escapes that bound. If nonces are local, the corrupt parties then see noisy images of the key. When the noise is Gaussian and the challenges are drawn independently of the key, a simulation blind to the key loses at most $`2\sqrt{\lambda C} - C`$ of $`\lambda`$ bits when the leak is $`C \lt \lambda`$ ([proof](key-only-routes.md#3-noisy-products-of-a-stock-key)). Such signers are put forward as ideas.

We set $`\bar{\mathbf{A}} = [\mathbf{A} \mid \mathbf{I}]`$ and $`\zeta = 2\gamma_2 + 1 + \tau 2^{d-1} = 724{,}481`$, and write $`\mathcal{U}`$ for the uniform distribution on $`[-4,4]^{2816}`$, which is the distribution of a stock secret $`(\mathbf{s}_1, \mathbf{s}_2)`$. Inputs $`\mu \Vert \mathbf{w}_1`$ to $`H`$ are called *points*. The hashes are all random oracles, and $`Q_h`$ is the number of queries made to them by anyone.

## 1. The core game

The proof of each design begins by taking the hidden piece out of signing, through steps particular to that design: Rényi steps for rejection, or one noisy copy where no party rejects. The resulting game is of this form.

**Definition (core game).** A finite family of joint distributions $`P`$ of a hidden piece $`\mathbf{s}^\ast \in \mathbb{Z}^{2816}`$ and a side value $`\mathsf{aux}`$ is fixed. An efficient program $`\mathsf{Core}`$ holds the adversary and all honest code. It gets a seed $`\rho`$, names a member $`P`$ of the family, and then gets $`\mathsf{aux}`$ and a vector $`\mathbf{t}^\ast`$.

- (C1) *Order.* It fixes and learns a vector $`\mathbf{t}'`$ before it reads $`\mathbf{t}^\ast`$, and the key vector is $`\mathbf{t} = \mathbf{t}^\ast + \mathbf{t}'`$. A public rotation $`X^r`$ of a piece, fixed with $`\mathbf{t}'`$, changes nothing below.
- (C2) *Programming.* It may set oracles at inputs that were unread until then, to uniform values.
- (C3) *Win.* It outputs a message and a signature that Verify accepts under $`(\rho, \mathbf{t}_1)`$, and Verify reads no input that it set.

$`\varepsilon_{\mathsf{core}}`$ is its chance to win when $`\rho`$ is uniform, $`\mathbf{A} = \mathsf{ExpandA}(\rho)`$, $`(\mathbf{s}^\ast, \mathsf{aux}) \leftarrow P`$ and $`\mathbf{t}^\ast = \bar{\mathbf{A}}\mathbf{s}^\ast`$. We call $`P`$ *liftable* if $`\mathbf{s}^\ast = \mathbf{u} + \pmb{\nu}`$ with $`\mathbf{u} \leftarrow \mathcal{U}`$ independent of an efficiently sampled pair $`(\pmb{\nu}, \mathsf{aux})`$.

Rime with stock pieces and Mithril are both liftable, with $`\pmb{\nu} = 0`$ and no side value. In Nilas and Flurry the noisy copy plays the role of side value and the family is indexed by the rows of parameters; section 3 shows $`P`$ to be liftable at a small factor. Going from a design to its core game entails guessing the object in which the challenge is planted (a run of key generation in Rime, an honest offer of a piece in Nilas and Flurry) and adding a collision term for (C3), since $`tr \Vert M'`$ can have the same length as a point. If $`\rho`$ is the outcome of a coin toss, the reduction programs the hash whose output it is.

**How (C1) is met.** All images are committed before the hidden one opens, and the reduction must both read the others and commit to its own before it knows it. A commitment is $`(\mathsf{cm}, \mathbf{t}^{(j)} + \mathsf{pad})`$, where digest and pad are outputs of a hash on a label and a 48-byte opening. The label names the place of the party that commits. Each party forms it from the place at which a commitment stands and finds its own commitment at its own place, so a copy of the hidden one opens nowhere else. A classical reduction reads the other pads from the table of that hash, sends a uniform body of its own, and sets its pad when it opens. This costs collisions, late preimages and guesses of an opening. For quantum queries, online extraction can read the table ([Don, Fehr, Majenz and Schaffner, 2022](https://eprint.iacr.org/2021/280), Corollary 4.8). Or the reduction defines each pad as a private function of label and digest, and reads every committed vector off the wire. Hiding its own opening then costs a square root. [Nilas's proof](nilas.md) (sections 5 and 7) gives the terms. Both ways yield images and no preimages, which matters for route (c).

**Table A.** The commitment, as a [table of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). The base is a design's own key generation, which keeps all its tests. [Nilas](../specs/nilas.md#4-key-generation) and [Flurry](../specs/flurry.md) have this form. Rime's commitment has another, which its own proof treats, and a design that departs from a row bears the departure in its proof. Each *commit* begins a new run on fresh draws. A refusal reads only public values and the record. It changes nothing, and a design may end the run there.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| load | list, own place, number of makers or its range; $`\rho`$ | trusted; as the base | its record; a run keeps its list, place and $`\rho`$ |
| each step | further fields, such as names, terms and tags | as the base | those of *open* are kept with the rest before the opening leaves; those of *finish*, such as Flurry's tags and padded points, meet the tests of the base there and enter neither $`\mathbf{t}`$, places nor rotations |
| commit | none | formed | the piece and the 48 bytes of the opening are fresh draws; the label names purpose, list and own place, each in a fixed width; the digest has 64 bytes, and the pad is uniform modulo $`q`$ in each value of the image |
| open | run | picked | committed in this process, and not opened |
| | places | picked | places of the list, in rising order, its own among them |
| | digests | free | one for each place; its own stands at its own place |
| | bodies or their sum; salt | free | values below $`q`$; it keeps them, with places and digests, before the opening leaves |
| | rotations | formed | from list, places, digests, salt and kept fields of the base |
| finish | run | picked | opened, and not finished |
| | openings | tested | one of 48 bytes for each kept place; under the label that it forms for this place, each gives the kept digest |
| | $`\mathbf{t}`$ | formed | the kept sum, or the sum of the kept rotated bodies, less the rotated pads |
| vouch; take a key | all fields | as the base | in Nilas, [Finish](../specs/nilas.md#4-key-generation) and [CheckCertificate](../specs/nilas.md#6-verification), and in Flurry [the same](../specs/flurry.md#4-key-generation) [steps](../specs/flurry.md#7-verification) |
| coordinator | commitments, openings | as the base | it holds no secret, and no claim on blame is made here |
| restart | all that it loads | trusted | its own store; it holds no run that has not finished, and finished keys are as the base |

*Free fields.* A digest at another place opens only under the label of that place. Either its input stands in the table when the digests are kept, and the reduction reads the pad, or *finish* never passes. A party that finishes holds $`\mathbf{t} = X^r\mathbf{t}^\ast + \mathbf{t}'`$, where $`\mathbf{t}'`$ is the kept sum less its own rotated body and the other rotated pads. All these were fixed before its opening left, whatever the sum holds.<sup>proof</sup>

**Table B.** What a lying coordinator gains against one honest maker when one rule of a row is dropped; "with" joins two rules that are dropped together. In a *forgery* the honest maker finishes on the image of the cheaters' piece, and the stock verifier accepts their signature. These attacks are taken with no vouches. Each of the 16 plays (14 forgeries and two on rotations) fails under all rules and works with the rules of its row dropped, at the size of ML-DSA-65. With vouches and $`T - 1`$ cheaters, 12 of the 14 forgeries come with a certificate that passes, and four honest runs of two or three makers each give one key that signs.<sup>[measured](../code/calc/variants/keys_sums_inputs.py)</sup> In these runs vouches are ideal signatures on list, kept places and key, pieces are uniform on [-4, 4], and a short opening has two bytes.

| Step | Rule that is dropped | What follows |
|-|-|-|
| commit | a fresh piece; a fresh opening; its 48 bytes; the pad; the place in the label | a forgery |
| open | one opening for a run; the own digest | a forgery |
| | distinct places; the own place | a forgery with no vouches only, since the check of a certificate stops both |
| finish | kept digests; the kept sum; places from its record; the test of digests; the length of openings with the width of the place | a forgery |
| | rotations from the kept fields | a choice among 512 rotations at each place, after the opening; at the honest place these gave 512 distinct keys, each the image of the summed pieces on kept bodies, and one of them on a kept sum |

## 2. Three routes

$`\mathsf{MLWE}`$ tells $`(\mathbf{A}, \bar{\mathbf{A}}\mathbf{u})`$ from uniform. $`\mathsf{ST}`$ is SelfTargetMSIS at norm $`\zeta`$, with $`c`$ derived in FIPS 204's two steps. It reduces to the published form with one oracle at a collision on 48 bytes ([Lemma 10](ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard), classical queries). $`\mathsf{KO}`$ is forgery of stock ML-DSA-65 given $`(\rho, \mathbf{t}_1)`$ and no signature (key-only.md's game of this name gives all of $`\mathbf{t}`$), so it is at most the EUF-CMA advantage. $`\mathsf{KR}`$ is recovery of some $`\mathbf{u} \in [-4,4]^{2816}`$ with $`\bar{\mathbf{A}}\mathbf{u} = \mathbf{t}`$, given a stock key with all of $`\mathbf{t}`$. A recovered key signs, so by [the lemma on the low bits](low-bits.md) $`\mathsf{KR}`$ is at most EUF-CMA with that lemma's extra queries and added terms, plus the chance that the signer gives no answer. $`\mathsf{MSIS}(\beta_1, \beta_2)`$ asks for $`\mathbf{x} \ne 0`$ with $`\bar{\mathbf{A}}\mathbf{x} = 0`$ and $`\lVert \mathbf{x}_i \rVert_\infty \le \beta_i`$. The stock games draw $`\rho`$ and $`\mathbf{u}`$ independently. FIPS 204 derives them from a 32-byte seed, which adds $`Q_h 2^{-255}`$ for each run of $`\mathsf{Core}`$, or $`O(Q_h 2^{-128})`$ for quantum queries.

**Theorem 1.** Let each $`P`$ of the family be liftable.

- (a) $`\varepsilon_{\mathsf{core}} \le \mathsf{Adv}^{\mathsf{MLWE}} + \mathsf{Adv}^{\mathsf{ST}}`$.
- (b) $`\varepsilon_{\mathsf{core}} \le 2 \mathsf{Adv}^{\mathsf{MLWE}} + \mathsf{Adv}^{\mathsf{KO}}`$.
- (c) Suppose also that $`\mathsf{Core}`$ learns with $`\mathbf{t}'`$ an integer vector $`\mathbf{s}'`$ with $`\mathbf{t}' = \bar{\mathbf{A}}\mathbf{s}'`$, and that a win counts only if $`\mathbf{s} = \mathbf{s}^\ast + \mathbf{s}'`$ has $`\lVert \mathbf{s}_i \rVert_\infty \le B_i \le 27{,}971`$. Put $`\varepsilon = \varepsilon_{\mathsf{core}} - 2 Q_h^2 2^{-512} - Q_h 2^{-2000}`$, and let $`p_c \approx 2^{-225.3}`$ be the mass of one challenge. For classical adversaries and $`\varepsilon \ge 0`$,

```math
\varepsilon \left( \frac{\varepsilon}{Q_h} - p_c - \frac{Q_h}{2^{384}} \right) \le \mathsf{Adv}^{\mathsf{KR}} + \mathsf{Adv}^{\mathsf{MSIS}(\beta_1, \beta_2)}, \qquad \beta_1 = 1{,}048{,}182 + 98 B_1, \quad \beta_2 = 1{,}448{,}962 + 98 B_2 .
```

The reductions of (a) and (b) run $`\mathsf{Core}`$ once, read no query and rewind nothing, so they hold for quantum access to $`H`$ wherever the design reaches its core game. Those of (c) run it twice. <sup>proof</sup> The steps of (a) and (b) are also in <sup>[Lean](../lean/Common/Ladder/Statement/Forgery.lean "Planting, LowPart")</sup>, for one piece with no side value.

*Proof.* Verify's acceptance gives $`\lVert \mathbf{z} \rVert_\infty \le \gamma_1 - \beta - 1 = 524{,}091`$ and $`\mathbf{A}\mathbf{z} + \mathbf{z}^+ - 2^d c \mathbf{t}_1 = 2\gamma_2 \mathbf{w}_1`$ for some $`\lVert \mathbf{z}^+ \rVert_\infty \le 2\gamma_2 + 1`$. With $`\mathbf{x} = (\mathbf{z}, \mathbf{z}^+ + c \mathbf{t}_0)`$ this reads $`\bar{\mathbf{A}}\mathbf{x} - c \mathbf{t} = 2\gamma_2 \mathbf{w}_1`$, and $`\lVert \mathbf{x} \rVert_\infty \le \zeta`$.

(a) This is the key simulation of [Damgård, Orlandi, Takahashi and Tibouchi, 2021](https://eprint.iacr.org/2020/1110), section 3.3. Given $`(\mathbf{A}, \mathbf{b})`$, plant $`\mathbf{A}`$ in $`\mathsf{ExpandA}(\rho)`$, draw $`(\pmb{\nu}, \mathsf{aux})`$ and run $`\mathsf{Core}`$ on $`\mathbf{t}^\ast = \mathbf{b} + \bar{\mathbf{A}}\pmb{\nu}`$. A real $`\mathbf{b}`$ gives the core game, and a uniform one gives a uniform $`\mathbf{t}^\ast`$ that is independent of $`\mathsf{aux}`$. The win is tested efficiently. By (C1) a uniform $`\mathbf{t}^\ast`$ can be drawn as $`\mathbf{t}^\circ - \mathbf{t}'`$ for a uniform $`\mathbf{t}^\circ`$, so that $`\mathbf{t} = \mathbf{t}^\circ`$. Take $`\mathbf{t}^\circ`$ from $`\mathsf{ST}`$ and relay $`H`$ except at set inputs. By (C3) the winning point and its challenge have the challenger's values, and $`\mathbf{x}`$ solves $`\mathsf{ST}`$.

(b) This step is Mithril's ([Celi et al., 2026](https://eprint.iacr.org/2026/013), Games 12 and 13). Let $`\mathsf{Res}(\mathbf{t})`$ keep $`\mathbf{t}_1`$ and draw each coefficient uniformly among the residues with that high part (8,192 of them; 4,097 and 4,096 at the two ends). It maps the uniform distribution to itself exactly. So after the first step of (a), $`\mathbf{t}^\circ = \mathsf{Res}(\text{uniform})`$, and a second use of $`\mathsf{MLWE}`$ makes it $`\mathsf{Res}(\bar{\mathbf{A}}\mathbf{u})`$, a function of a stock public key and fresh coins. By (C3) the forgery verifies under that key and the challenger's oracles as it is.

(c) Let one experiment draw $`\mathbf{u}`$ and put $`\mathbf{t}^\ast = \bar{\mathbf{A}}(\mathbf{u} + \pmb{\nu})`$. Run the forking algorithm of [Bellare and Neven, 2006](https://doi.org/10.1145/1180405.1180453) (Lemma 3.1 of the full version) on the answers at points that are not set. All other oracles, SampleInBall's among them, are fixed functions among the coins, the same in both runs. Discard wins in which $`tr`$ or $`\mu`$ collides or was not queried before the winning point, and wins in which the key was hashed before $`\mathbf{t}^\ast`$ was read. These are the two terms in $`\varepsilon`$. The second holds since two draws of $`\mathbf{u}`$ give one $`\mathbf{t}_1`$ with chance under $`2^{-4000}`$ over $`\mathbf{A}`$. <sup>[computed](../code/calc/security/ladder-sums-small.py)</sup> In the lemma's proof, replace the event $`h_I = h'_I`$ by $`c = c'`$. The string $`h'_I`$ is fresh, so it is new to SampleInBall but for $`Q_h 2^{-384}`$, and then $`c' = c`$ has chance $`p_c`$.

A fork gives two wins at one point. The key was hashed before that point and after $`\mathbf{t}^\ast`$ was read, so both runs have the same $`\mathbf{t}`$ and $`\mathbf{s}'`$. With $`\bar{c} = c - c' \ne 0`$, the difference $`\mathbf{x}_\Delta`$ of the two vectors has $`\bar{\mathbf{A}}\mathbf{x}_\Delta = \bar{c} \mathbf{t} = \bar{\mathbf{A}} \bar{c} \mathbf{s}`$. Suppose $`\mathbf{x}_\Delta = \bar{c} \mathbf{s}`$ over the integers. Then a solver that is given only $`\mathbf{t}^\ast - \bar{\mathbf{A}}\pmb{\nu}`$ divides by $`\bar{c}`$, a unit of the field $`\mathbb{Q}[X]/(X^{256}+1)`$, and subtracts $`\pmb{\nu} + \mathbf{s}'`$ to get $`\mathbf{u}`$. Otherwise a solver that drew $`\mathbf{u}`$ itself outputs $`\mathbf{x}_\Delta - \bar{c} \mathbf{s}`$. It is nonzero, under $`q/2`$ in size and within $`(\beta_1, \beta_2)`$, since $`\lVert \bar{c} \rVert_1 \le 98`$. $`\square`$

Theorem 1 starts at the core game. It therefore inherits each design's own steps to that game, and its quantum form holds only where those steps do. All of this sets $`H`$, so it speaks of the random oracle model and not of SHAKE256 as a fixed function.

**Images with no known preimage.** In Rime with $`N \ge 2T - 1`$ every piece has an honest holder, who checks its seed against a digest and against the image, so the reduction reads $`\mathbf{s}'`$ from the table of that hash. These are four of Rime's ten sizes up to five parties. In its other sizes, in Nilas and in Flurry, a corrupt party may commit to any vector, and route (c) takes four runs. For classical adversaries and every liftable family, let $`\varepsilon`$ and $`p_c`$ be as in Theorem 1 (c), where now each win of the core game counts. If $`\varepsilon \ge Q_h(p_c + Q_h2^{-384})`$, then

```math
\frac{\phi^2}{Q_h} \le \mathsf{Adv}^{\mathsf{KR}} + \mathsf{Adv}^{\mathsf{MSIS}(2{,}097{,}148;\ 2{,}898{,}708)}, \qquad \phi = \varepsilon \left( \frac{\varepsilon}{Q_h} - p_c - \frac{Q_h}{2^{384}} \right).
```

The left side is about $`\varepsilon^4 / Q_h^3`$. The bound needs neither $`\mathbf{s}'`$ nor a bound on the size of the key. <sup>proof</sup>

*Proof.* Draw $`(\pmb{\nu}, \mathsf{aux})`$ and run $`\mathsf{Core}`$ to the moment when $`\mathbf{t}'`$ is fixed. Let $`\sigma`$ hold its state there, with the answers at points so far, its coins, $`\pmb{\nu}`$, and all other oracles, as fixed functions that both branches share. By (C1), and since $`P`$ is liftable, $`\sigma`$ is independent of $`\mathbf{u}`$. From $`\sigma`$, go on in two branches:

- the first with $`\mathbf{t}^\ast = \bar{\mathbf{A}}(\mathbf{u} + \pmb{\nu})`$, for the challenge $`\bar{\mathbf{A}}\mathbf{u}`$;
- the second with $`\mathbf{t}^\ast = \bar{\mathbf{A}}(\mathbf{u}' + \pmb{\nu})`$, for a secret $`\mathbf{u}' \leftarrow \mathcal{U}`$ of the solver's own.

Given $`\sigma`$, a branch draws only its secret and its answers at later points, so the two branches are independent and alike.

*Terms.* In each branch, discard the same wins as in (c):

- wins in which $`tr`$ or $`\mu`$ collides, or was not queried before the winning point;
- wins in which the key was hashed before $`\mathbf{t}^\ast`$ was read.

These give the two terms in $`\varepsilon`$. A win that remains stands at a point queried after the key was hashed, and so after $`\sigma`$ was fixed. So both wins of a fork within one branch have the same $`\mathbf{t}`$.

*The index.* Fork the first branch as in (c). It runs twice, with the answer $`h`$ and then $`h'`$ at the index $`I`$ of its winning point. It succeeds when both runs win at $`I`$ with $`c \ne c'`$. In the second branch, guess that the winning point stands at that same index $`I`$, and give it the same two answers $`h`$ and $`h'`$. All other oracles are fixed functions among the coins. So the second branch's two runs have the same challenges $`c`$ and $`c'`$.

*Jensen's step.* For an index $`i`$ and answers $`h, h'`$, let $`f_i(\sigma, h, h')`$ be the chance, over the rest of one branch, that both of its runs win at $`i`$. Multiply it by the indicator of $`c \ne c'`$. In the forking lemma, replace the event $`h_I = h'_I`$ by $`c = c'`$, as in (c). It then gives $`\sum_i \mathbb{E}[f_i] \ge \phi`$. The branches are independent given $`(\sigma, h, h')`$. So both forks succeed at one index with chance

```math
\sum_i \mathbb{E}\big[f_i^2\big] \ \ge\ \sum_i \mathbb{E}[f_i]^2 \ \ge\ \frac{1}{Q_h} \Big( \sum_i \mathbb{E}[f_i] \Big)^2 \ \ge\ \frac{\phi^2}{Q_h}.
```

The first step is Jensen's inequality for each $`i`$. The second applies it again over the at most $`Q_h`$ indices.

*The two cases.* Let branch $`b`$ have key vector $`\mathbf{t}^{[b]}`$. The two branches share $`\mathbf{t}'`$ and $`\pmb{\nu}`$, so $`\mathbf{t}^{[1]} - \mathbf{t}^{[2]} = \bar{\mathbf{A}}(\mathbf{u} - \mathbf{u}')`$. Put $`\bar{c} = c - c' \ne 0`$. As in (c), the fork in branch $`b`$ gives a difference $`\mathbf{x}_\Delta^{(b)}`$ with $`\bar{\mathbf{A}}\mathbf{x}_\Delta^{(b)} = \bar{c}\, \mathbf{t}^{[b]}`$. Hence

```math
\bar{\mathbf{A}}\big(\mathbf{x}_\Delta^{(1)} - \mathbf{x}_\Delta^{(2)}\big) = \bar{c}\, \bar{\mathbf{A}}(\mathbf{u} - \mathbf{u}'),
```

and $`\mathbf{t}'`$ and $`\pmb{\nu}`$ have cancelled.

Suppose $`\mathbf{x}_\Delta^{(1)} - \mathbf{x}_\Delta^{(2)} = \bar{c}(\mathbf{u} - \mathbf{u}')`$ over the integers. Then a solver given only the stock key $`\bar{\mathbf{A}}\mathbf{u}`$ finds $`\mathbf{u}`$. It divides by $`\bar{c}`$, a unit of the field $`\mathbb{Q}[X]/(X^{256}+1)`$, and adds $`\mathbf{u}'`$.

Otherwise, a solver that drew both $`\mathbf{u}`$ and $`\mathbf{u}'`$ itself outputs $`\mathbf{x}_\Delta^{(1)} - \mathbf{x}_\Delta^{(2)} - \bar{c}(\mathbf{u} - \mathbf{u}')`$. This vector is nonzero and lies in the kernel of $`\bar{\mathbf{A}}`$. Each $`\mathbf{x}_\Delta^{(b)}`$ lies within $`(1{,}048{,}182;\ 1{,}448{,}962)`$, and $`\lVert \bar{c}(\mathbf{u} - \mathbf{u}') \rVert_\infty \le 98 \cdot 8`$. So the output lies within $`(2{,}097{,}148;\ 2{,}898{,}708)`$, which is under $`q/2`$. $`\square`$

Both forms of route (c) rewind the forger, and they hold for classical queries only.

**Comparison of the routes.**

| Route | Ends in | Loss | Quantum queries | What it says |
|-|-|-|-|-|
| (a) | MLWE and SelfTargetMSIS of ML-DSA-65 | none | yes | the bound that ML-DSA's own proof gives for a key-only forger |
| (b) | stock key-only forgery, MLWE twice | the second MLWE term | yes | secure if ML-DSA-65 is unforgeable and its public keys look random |
| (c), two runs | stock EUF-CMA, MSIS near $`2\zeta`$ | a square root | open | no decision problem, at half the level; Rime with $`N \ge 2T - 1`$ |
| (c), four runs | stock EUF-CMA, MSIS near $`4\zeta`$ | a fourth root | open | the same at a quarter of the level; every liftable key |

Of the tight routes, route (b) assumes the least, since $`\mathsf{KO} \le \mathsf{MLWE} + \mathsf{ST}`$; once both of those premises are granted, route (a) gives the smaller bound. In the two-run route, the MSIS instance is the one obtained by applying the forking lemma to SelfTargetMSIS itself (norm $`2\zeta`$), but without the column $`\mathbf{t}`$ and with $`98 B_2`$ added. The [Dilithium specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf) calls that reduction a sanity check that is "not particularly useful for setting parameters" (section 6.2.1), and the remark is equally true here.

**Table 1.** Prices in bits by published cost models. The core-SVP figures of the first two rows are the specification's (Table 1), at its norms; the second norm is two above the bound in our proofs. The gate counts, the last two rows and the prices under Theorem 3 are our runs of [these models](../security/margins.md#five-cost-models), rounded down. <sup>[estimated](../code/calc/margins/quoted.py)</sup>

| Instance | Norm | Core-SVP, classical | Core-SVP, quantum | lattice-estimator, gates |
|-|-|-|-|-|
| SelfTargetMSIS of ML-DSA-65 | 724,481 | 186 | 169 | 211 |
| MSIS of its strong form | 1,048,184 | 176 | 159 | 201 |
| route (c), two runs ($`B_i = 40`$) | 1,452,882 | 167 | 151 | 193 |
| route (c), four runs | 2,898,708 | 150 | 136 | 177 |

For a closely related instance the specification reports 172 bits (section 6.4). We use our own, lower figure. Hard as the instances are, the roots bring the level down to about 83 bits of classical core-SVP for two runs and to 37 for four. The step from $`\mathsf{KR}`$ to EUF-CMA adds the time of [a solver for the low bits](low-bits.md#games-and-results), and this fixed work falls under the roots too. At the 203.8 bits of a stock key in gates it is [a plateau](../security/margins.md#the-work-of-the-reductions) of $`2^{-143}`$ with the streaming solver ($`2^{33.2}`$ signing queries), and of $`2^{-102}`$ with the worst case of the exact one. The first makes the two bounds void from $`Q_h = 2^{143}`$ and $`2^{47.7}`$, above both levels. The second makes them void from $`2^{102}`$ and $`2^{34}`$, so the level for four runs needs the streaming solver.<sup>[computed](../code/calc/terms/sums.py)</sup> <sup>estimated</sup>

## 3. From a Gaussian piece to ML-DSA-65's own instance

Neither Nilas nor Flurry rejects. Their proofs establish that all the responses under one key together tell nothing beyond the image of the hidden piece and one noisy copy $`\mathsf{aux} = \mathbf{s}^\ast + \mathcal{N}(0, v)`$. Hint-MLWE ([Kim, Lee, Seo and Song, 2023](https://eprint.iacr.org/2023/623)) captures this idea, and its definition draws all the challenges in one batch, independently of the instance. Both proofs work with the form given next.

**One noisy copy.** Let $`c_1, c_2, \dots`$ have $`\sum_k \lvert c_k(\zeta_j) \rvert^2 \le B`$ at every complex root $`\zeta_j`$ of $`X^{256}+1`$, let the nonces have width $`\sigma_y`$, and put $`v = (\sigma_y^2 - 4)/B`$. Then the values $`c_k \mathbf{s}^\ast + \bar{\mathbf{y}}_k`$ can be drawn from $`\mathsf{aux}`$ alone, with masses within a factor $`e^{2^{-100.4}}`$ for each. [Nilas's proof](nilas.md) shows it with all challenges drawn ahead (Lemma 4). [Flurry's proof](flurry.md) shows it for challenges and weights $`1/k`$ that are picked as the run goes, where $`k`$ honest nonces add up (Lemma 7). For uniform challenges the whole step to ML-DSA-65's MLWE is in <sup>[Lean](../lean/Common/Ladder/Statement/Hint.lean "HintDirect")</sup>.

Conditioned on the copy, each coefficient of a piece drawn from $`D_{\sigma_s}`$ is exactly a discrete Gaussian on $`\mathbb{Z}`$ with real centre $`a^2 \mathsf{aux}/v`$, where $`1/a^2 = 1/\sigma_s^2 + 1/v`$. We refer to $`a`$ as the *posterior width*. We ask whether such a distribution is a stock secret plus independent noise. There is one obvious obstacle: a uniform value on nine consecutive integers plus any independent value is uniform modulo 9. Lemma 1 proves there is no other.

**Lemma 1 (deconvolution).** Let $`D`$ be a distribution on $`\mathbb{Z}`$ that is log-concave, that is $`D(y+1) D(y') \le D(y) D(y'+1)`$ for all $`y' \le y`$. Let each class $`r`$ modulo 9 have mass $`p_r \gt 0`$, and put $`W(x) = D(x) / (9 p_{x \bmod 9})`$. Then $`W = U[-4,4] \ast \nu`$ for a distribution $`\nu`$. Among all distributions of that form $`W`$ is nearest to $`D`$ in every Rényi divergence. <sup>[Lean](../lean/Common/Ladder/Statement/Convolve.lean "Deconvolution, Nearest"), the last claim for finite orders above 1; proof for the other orders</sup>

*Proof.* Let $`X_r`$ follow $`D`$ given the class $`r`$. On the class $`r - 1`$, the value $`X_r - 1`$ has weights $`D(y+1)`$ and $`X_{r-1}`$ has weights $`D(y)`$. Their ratio does not rise with $`y`$, so $`X_r - 1`$ is stochastically smaller than $`X_{r-1}`$. Let $`x_r(p)`$ be the quantile of $`X_r`$ at level $`p`$. Then $`x_r(p) \le x_{r-1}(p) + 1`$ for each $`r`$, cyclically. Start from the least of the nine quantiles. The next eight lie at most $`1, \dots, 8`$ above it and in distinct classes, so the nine are consecutive integers. Let $`\nu`$ be the distribution of their centre for a uniform $`p`$. A uniform choice among the nine has distribution $`W`$, and it is the centre plus an independent uniform value on $`[-4,4]`$. For the last claim, $`D/W`$ depends on the class alone, so the divergence of $`D`$ from $`W`$ is that of $`D \bmod 9`$ from uniform. By data processing no $`U[-4,4] \ast \nu'`$ is nearer. $`\square`$

The proof is also the sampler: draw $`p`$, compute nine quantiles, output the middle one. For a Gaussian of width $`a`$ and centre $`m`$, Poisson summation gives $`9 p_r \approx 1 + 2\kappa\cos(2\pi(r - m)/9)`$ with $`\kappa = \exp(-2\pi^2 a^2/81)`$.

**Theorem 2 (lift).** Let $`P'`$ draw $`\mathsf{aux}`$ from its exact marginal (add noise to a dummy piece), and then each coefficient of $`\mathbf{s}^\ast`$ from $`W`$ in place of its posterior $`D`$. Let $`P''`$ be the liftable distribution that a program gives when it draws $`(\pmb{\nu}, \mathsf{aux})`$ with finite precision, so that $`\mathsf{Core}`$'s input, with its draws from the copy, lies within statistical distance $`\varepsilon_{\mathrm{prec}}`$ of that under $`P'`$ with exact draws. Put $`x = \varepsilon_{\mathsf{core}}(P'') + \varepsilon_{\mathrm{prec}}`$. Then for each $`\alpha \gt 1`$, with exact draws on the left,

```math
\varepsilon_{\mathsf{core}}(P) \le \min\Big( K_\infty\, x,\ K_\alpha^{1/\alpha}\, x^{1 - 1/\alpha} \Big),
```

where $`K_\infty`$ is the product over coefficients of $`\max_{r, m} 9 p_r \approx 1 + 2\kappa`$, and $`K_\alpha`$ that of $`\max_m \frac19 \sum_r (9 p_r)^\alpha \approx \exp(\alpha(\alpha - 1) \kappa^2)`$, each at the worst member of the family. <sup>proof</sup>

*Proof.* Given $`\mathsf{aux}`$ the coefficients are independent, so Lemma 1 bounds the ratio of $`P`$ to $`P'`$ and its moments by these products. Hölder's inequality gives the second form ([Bai et al., 2018](https://eprint.iacr.org/2015/483)). $`\square`$

A win is an event, so a factor serves where a decision problem would need a statistical distance. The term $`\varepsilon_{\mathrm{prec}}`$ covers the noise, the quantile sampler and the draws from the copy. It falls exponentially with the working precision, and it is not sized here. Noise on a grid that contains $`\mathbb{Z}`$ keeps the posterior exact. Lean has both forms for fixed centres and exact draws, and for Gaussians the closed bound $`\exp(\alpha^2\kappa^2 + 4\alpha\kappa^4)`$ on each sum, for $`2\alpha\kappa \le 1`$. <sup>[Lean](../lean/Common/Ladder/Statement/Convolve.lean "AnyWidth"), [Lean](../lean/Common/Ladder/Statement/Classes.lean "SharpSum")</sup>

**Table 2.** Bits lost by the lift over the 1,536 coefficients of $`\mathbf{s}_2`$, with $`a \ge 13`$ in $`\mathbf{s}_1`$, which costs nothing. Level $`\lambda`$ puts $`x = 2^{-\lambda}`$, and the loss is $`\log_2`$ of the bound over $`x`$. An empty cell means that no level is left, and 0 means under 0.005. The worst centre is taken on a grid. <sup>[computed](../code/calc/security/ladder-sums-lift.py)</sup>

| Posterior width $`a`$ | 3.5 | 4 | 4.5 | 5 | 5.5 | 6 | 6.5 | 7 | 7.5 | 8.5 | 9.2 | 10 |
|-|-|-|-|-|-|-|-|-|-|-|-|-|
| One key, plain factor $`K_\infty`$ | 213 | 88 | 31.6 | 10.0 | 2.8 | 0.69 | 0.15 | 0.03 | 0.005 | 0 | 0 | 0 |
| One key, best order, level 128 | 47.7 | 20.5 | 7.5 | 2.4 | 0.66 | 0.16 | 0.04 | 0.01 | 0 | 0 | 0 | 0 |
| One key, best order, level 192 | 59.5 | 25.2 | 9.2 | 2.9 | 0.81 | 0.20 | 0.04 | 0.01 | 0 | 0 | 0 | 0 |
| $`2^{20}`$ keys at once, level 192 | | | | | | 151 | 42.5 | 8.6 | 1.5 | 0.03 | 0 | 0 |
| $`2^{40}`$ keys at once, level 192 | | | | | | | | | | 29.6 | 1.5 | 0.04 |

With both parts at width $`a`$ the Rényi losses are about 1.36 times larger, and $`K_\infty`$ is under 2 from $`a = 6.08`$ on. For ML-DSA-44 and ML-DSA-87 the modulus is 5 in place of 9, so widths scale by $`5/9`$, and the count of coefficients changes too.

**Optimality of the lift.** No other key distribution does much better. For an arbitrary joint distribution of the piece, the quantity to study is $`(\mathbf{s}^\ast - \mathsf{aux}) \bmod 9`$. Under $`P`$ it equals the noise reduced modulo 9, and its coefficients are mutually independent. Under any liftable $`P'`$, the integer part is uniform modulo 9 and independent of the fractional part. By the data-processing inequality, the divergence of $`P`$ from $`P'`$ is at least the minimum divergence over all distributions of the fractional part. Sibson's identity computes that minimum. The fractional part $`f`$ has density $`\phi`$ under $`P`$ and $`\phi'`$ under $`P'`$. Define $`M(f)`$ as the product over the coefficients of $`\frac19 \sum_r (9 p_r)^\alpha`$, evaluated at the centre corresponding to $`f`$. By Hölder's inequality, $`\int \phi M^{1/\alpha} \le (\int \phi^\alpha \phi'^{1 - \alpha} M)^{1/\alpha}`$, and equality holds when $`\phi'`$ is proportional to $`\phi M^{1/\alpha}`$. The left side factorises over the coefficients, and the factor in it that takes the place of $`K_\alpha^{1/\alpha}`$ is at least the product of the means over the centre of $`(\frac19 \sum_r (9 p_r)^\alpha)^{1/\alpha}`$ at width $`\sqrt{v}`$. <sup>proof</sup> At level 192, with $`\sqrt{v} = 4.5`$, 5 and 6, the bound comes to 9.2, 2.9 and 0.20 bits, as in Table 2, and at infinite order it comes to 98% of $`\log K_\infty`$. <sup>[computed](../code/calc/security/ladder-sums-lift.py)</sup> A wide Gaussian piece has $`a`$ near $`\sqrt{v}`$, and widening it has little cost, as a piece adds only $`49\sigma_s^2`$ to a variance of $`\sigma_y^2`$.

This method is of no use for narrow pieces. For Rime's Gaussian pieces at their second width, 1.5, the nearest liftable distribution is 843 bits away in Kullback–Leibler divergence. <sup>[computed](../code/calc/security/ladder-sums-quantile.py)</sup> On such pieces [Rime's proof](rime-variants.md#3-gaussian-pieces) ends at MLWE at those widths (rung 3). To reach rung 2, Rime draws its pieces from $`\mathcal{U}`$, which costs more bytes for each signature.

**One key or all keys.** Let honest parties make $`U`$ offers of a piece in all: up to $`T`$ for each key (up to $`N`$ in Flurry), and also each offer that never opens. The first proof guesses the offer and arrives at

```math
\mathsf{Adv} \le U \cdot K \cdot \big( \mathsf{Adv}^{\mathsf{MLWE}} + \mathsf{Adv}^{\mathsf{ST}} + \varepsilon_{\mathrm{prec}} \big) + \text{small terms},
```

or its form (b), where $`K`$ collects the lift and the factors for samplers and rounding. The bound is shaped like the generic bound for $`U`$ stock keys. The likeness is a comparison between two bounds, not a reduction, since stock keys do not share a matrix and these keys do. A rung does not translate into a level in bits: the factor $`U`$ is deducted from the cost of the stock instance. If solver advantage scales linearly with running time, $`U = 2^{40}`$ leaves MLWE with $`181 - 40 = 141`$ bits of classical core-SVP cost, and 124 in the quantum model. We obtained these figures by running the model with the dual attack counted; the specification reports 182 and 165, which our primal estimates reach. <sup>[estimated](../security/margins.md)</sup>

The second proof replaces all keys and spreads one target of $`\mathsf{ST}`$ over them, so that $`\mathsf{ST}`$ has no factor $`U`$. Nilas pays the number of identity keys there, in a narrower game. The spreading costs $`U`$ more MLWE terms for short shifts, or a statistical term ([many keys](many-keys.md)). On rung 2 this proof pays the lift for all keys at once and needs $`a \ge 9.2`$ at $`U = 2^{40}`$. Under the same premise on time it gains under a bit against classical attackers, since $`U \cdot \mathsf{Adv}^{\mathsf{MLWE}}`$ stays. Against quantum queries it would gain more, and both designs have the second proof for them on rung 3 alone (Nilas for lists of distinct keys). $`\mathsf{Adv}^{\mathsf{ST}}`$ holds the search among challenges, about $`4 Q_h^2 p_c`$, so the first bound is void from $`2^{91.7}`$ queries of unbounded depth while a bound with no factor $`U`$ would keep that term to $`2^{111.7}`$. <sup>[computed](../code/calc/security/ladder-sums-small.py)</sup> On rung 3 the second proof needs no lift, and estimators price MLWE at the wide posterior far enough above the stock instance to pay for $`U`$. <sup>[estimated](../security/margins.md)</sup> Both bounds hold for the same parameters.

We know no way to spread one MLWE instance across keys that share a matrix.

**Budget.** The specifications of [Nilas](../specs/nilas.md) and [Flurry](../specs/flurry.md) contain the rules. As soon as the image of a nonce opens, the simulator draws a response and spends budget; the party learns $`c`$ one round later, provided the coordinator continues. This forces a count to count openings and to take $`B`$ from a tail bound on the challenges. A *meter* tracks the 128 sums of $`\lvert c(\zeta_j) \rvert^2`$ directly and needs no tail bound; in exchange it must charge for each session that has been opened and not yet answered. Nilas charges the worst case, 2,402, and gives an answer only if none of the sums exceeds $`B`$ ([Lemma 6](nilas.md#4-lemmas)). Flurry reserves a peak of 640, turns down the rare challenge above it, and gives back the remainder when it answers. A dropped nonce tells nothing about the key, but its charge is not refunded: in Nilas each drop costs 49 sessions, and 48 drops exhaust a key at $`T = 17`$. This makes a metered figure a mean under an honest coordinator, and a counted figure a number of openings received by each key, at a tail of $`2^{-232}`$.

**Table 3.** Signatures for one key of Nilas, metered (one open session) and counted, against the second posterior width. The specification takes 7.5. Its row for $`T = 67`$ has a cheaper sampler and gives 494; 184. <sup>[computed](../code/calc/short-keys/lives.py)</sup>

| $`a`$ | 5 | 6 | 7.5 | 9.2 | 12.2 |
|-|-|-|-|-|-|
| bits lost, best order | 2.9 | 0.20 | 0 | 0 | 0 |
| $`T = 17`$ | 5,200; 4,102 | 3,560; 2,659 | 2,230; 1,530 | 1,450; 891 | 792; 389 |
| $`T = 67`$ | 1,230; 716 | 835; 419 | 513; 197 | 324; 82 | 168; 9 |

At $`T = 17`$ the meter comes within 6% of the ideal $`B/49`$, and at $`T = 128`$ within 16%. So a finer, non-spherical treatment of the posterior has little left to gain there. Flurry takes $`a = 6`$. Metered, a key of all $`N`$ parties signs 51,400, 29,800 and 26,900 times at 3 of 5, 17 of 25 and 67 of 100 with all live, and 5,570, 314 and 4 times with exactly $`T`$ live. Counted: 44,976, 21,294, 11,730 and 4,997, 262, 10. <sup>[computed](../code/calc/short-keys/lives.py)</sup> A posterior of 4.5 would give 1.8 times the budget, for 9 bits.

**No MLWE term for each session.** Flurry's proof draws the sum of the honest nonces late, and replaces each earlier image $`\bar{\mathbf{A}}\bar{\mathbf{y}}`$ by a uniform vector. The step is statistical: by Parseval's identity the $`\chi^2`$ divergence from uniform is a sum of squared Fourier moduli, in which the centre of the nonce drops out. It costs at most $`2^{-383}`$ for each honest opening ([Lemma 6](flurry.md#4-lemmas)).

## 4. Can a summed key reduce to stock unforgeability alone?

Routes (a) and (b) assume that stock public keys are indistinguishable from uniform, and route (c) assumes MSIS and uses rewinding. A tight reduction to EUF-CMA alone would have to map a forgery under $`\mathbf{t} = \mathbf{t}^\circ + \bar{\mathbf{A}}\mathbf{g}`$ to one under the challenger's key $`\mathbf{t}^\circ`$. The obvious conversion is $`\mathbf{z} \mapsto \mathbf{z} - c \mathbf{g}_1`$, with the hints recomputed. It works against a forger that has found the key and signs honestly with it, as $`\mathbf{y} + c \mathbf{s}_1`$ becomes $`\mathbf{y} + c \mathbf{u}_1`$. Against a forger whose $`\mathbf{z}`$ is at the edge of the verifier's range it fails. Tested on two stock pieces, in a model where $`\mathbf{w}`$ and $`\mathbf{t}_0`$ are uniform and there is no matrix or hash, the conversion gives a signature under $`\mathbf{t}^\circ`$ for 2,929 of 3,000 forgeries of the first kind, for none of 3,000 of the second (each of them fails the range check on $`\mathbf{z}`$), and for 1,632 of 3,000 with $`\mathbf{z}`$ uniform. <sup>[measured](../code/calc/security/ladder-sums-convert.py)</sup> Theorem 3 below shows that, against that forger, no reduction of this kind does any better.

**The class.** $`\mathcal{R}`$ plays the EUF-CMA game of stock ML-DSA-65, and is even given $`\mathbf{t}^\circ`$ in full. It runs an adversary $`\mathcal{A}`$ against the threshold scheme a single time, without rewinding $`\mathcal{A}`$ or reading the coins of $`\mathcal{A}`$, and plays the honest parties and the oracles. The scheme's key generation makes all of $`\mathbf{t}`$ public, low bits included, as in Rime, Nilas and Flurry.

- (R1) It keeps the challenger's $`\rho`$, $`\mathsf{ExpandA}`$ and $`\mathsf{SampleInBall}`$.
- (R2) *Algebraic.* When the key vector $`\mathbf{t}`$ is fixed, it names a preimage of $`\mathbf{t}`$ or of $`\mathbf{t} - \mathbf{t}^\circ`$ under $`\bar{\mathbf{A}}`$, with parts of size at most 1,024 and 9,216, or 6,144 and 2,560. Or it names none, and then never uses the second kind of answer below.
- (R3) *Relaying.* It answers a query at a new point $`\mu \Vert \mathbf{w}_1`$ by fresh coins, or by the challenger's $`H`$ at a point $`\mu' \Vert \mathbf{w}_1'`$ that nobody has read, where $`\mu'`$ is not the challenger's $`tr`$. In the second case it first names $`\pmb{\delta}`$ with $`\bar{\mathbf{A}}\pmb{\delta} = 2\gamma_2(\mathbf{w}_1' - \mathbf{w}_1)`$ and $`\lVert \pmb{\delta}_i \rVert_\infty \le D_i`$.

The class holds reductions that add pieces of their own to the challenge key, that redraw $`\mathbf{t}_0`$ as route (b) does, and that shift $`\mathbf{w}_1`$ by short public offsets. The proof is the same with $`X^k\mathbf{t}`$ and $`X^k\mathbf{w}_1`$ in (R2) and (R3).

**Theorem 3.** Call a key vector $`\mathbf{t}`$ *near-stock* if it has a preimage with parts of size at most 1,028 and 9,220, or 6,148 and 2,564, in which one polynomial of the first part lies in $`[-4,4]^{256}`$. Let $`\delta_S`$ be the chance that a key generation in which all parties follow the protocol gives a near-stock key. There is an unbounded adversary $`\mathcal{A}^\ast`$ that corrupts nobody, follows key generation, asks for no signature, queries one point and forges with chance at least $`1 - \delta_S - 2^{-94}`$, such that for every $`\mathcal{R}`$ of the class with at most $`2^{128}`$ queries and $`D_i \lt q/2`$

```math
\Pr[\mathcal{R}^{\mathcal{A}^\ast} \text{ wins}] \le 2\,\mathsf{Adv}^{\mathsf{EUF}} + \mathsf{Adv}^{\mathsf{MSIS}(\beta_1, \beta_2)} + 2^{-53},
```

with $`\beta_1 = 1{,}349{,}434 + D_1`$ and $`\beta_2 = 1{,}900{,}742 + D_2`$. The solvers run $`\mathcal{R}`$ once, and the EUF solvers get what $`\mathcal{R}`$ gets. <sup>proof</sup>

For sums of 2 to 3,000 stock pieces $`\delta_S \lt 2^{-102}`$, and for up to 128 Gaussian pieces of first width 90.5, $`\delta_S \lt 2^{-92}`$. <sup>[computed](../code/calc/security/ladder-sums-barrier.py)</sup> So a reduction of the class that loses under about 50 bits would break stock ML-DSA or MSIS outright. That MSIS instance is priced at 160 bits in classical core-SVP with no offset, and at 154 for $`D_2 = 2\gamma_2`$. <sup>[estimated](../code/calc/margins/quoted.py)</sup> The theorem binds for short offsets only. From $`D_2 = 2{,}289{,}466`$ on, $`\beta_2`$ reaches $`(q-1)/2`$, and any short $`\mathbf{x}_1 \ne 0`$ with $`\mathbf{x}_2 = -\mathbf{A}\mathbf{x}_1 \bmod^{\pm} q`$ solves the instance.<sup>[computed](../code/calc/terms/sums.py)</sup>

*Proof.* *The adversary.* By exhaustive search $`\mathcal{A}^\ast`$ decides whether $`\mathbf{t}`$ is near-stock, and refuses if it is. The *edge distribution* $`\mathcal{E}`$ splits each polynomial of $`\mathbf{z}`$ into 85 triples and a last place. In each triple one place, chosen uniformly, gets $`\pm E`$ for $`E = \gamma_1 - \beta - 1`$ with a fair sign, and the other places are uniform on $`[-E, E]`$. $`\mathcal{A}^\ast`$ draws $`\mathbf{w}_1`$ as the high bits of a uniform vector, queries the point on a random message, and draws $`\mathbf{z}`$ from $`\mathcal{E}`$ given $`\mathsf{HighBits}(\mathbf{A}\mathbf{z} - 2^d c \mathbf{t}_1) = \mathbf{w}_1`$. It uses no hint and no secret.

*It can be simulated with $`c`$ first.* Draw $`\tilde{c}`$ and $`\mathbf{z} \leftarrow \mathcal{E}`$, and compute $`\mathbf{w}_1`$. For every $`\mathbf{t}_1`$ and $`c`$, the joint distribution of the chosen places, the signs and $`\mathbf{w}_1`$ is within $`\varepsilon(\mathbf{A})/2`$ of a product. To see this, expand the indicator of each interval of $`\mathsf{HighBits}`$ in characters of $`\mathbb{Z}_q`$. The zero character gives the product, and the moduli of the others do not depend on the shift $`2^d c \mathbf{t}_1`$. The *envelope* of an interval bounds the moduli of its normalized Fourier coefficients. So $`\varepsilon(\mathbf{A})`$ sums, over $`\mathbf{v} \ne 0`$, the envelopes of the intervals at $`\mathbf{v}`$ times those of the triples at $`\mathbf{A}^\top\mathbf{v}`$. A triple has the envelope $`(\phi_1\phi_2 + \phi_1\phi_3 + \phi_2\phi_3)/3`$ for the envelopes $`\phi_i`$ of a uniform place.

If $`\mathbf{v}`$ is nonzero at exactly $`j`$ of the 256 roots of $`X^{256}+1`$ modulo $`q`$, the five polynomials of $`\mathbf{A}^\top\mathbf{v}`$ are uniform on an ideal of $`q^j`$ elements, each fixed by any $`j`$ consecutive coefficients. Hölder's inequality over cyclic runs of coefficients then bounds the mean of $`\varepsilon(\mathbf{A})`$ by $`2^{-94}`$. By (R3) the answer is a fresh uniform string either way, so a solver that runs $`\mathcal{R}`$ can put $`\tilde{c}`$ there, on $`\mathcal{R}`$'s tape or at the point $`\mu' \Vert \mathbf{w}_1'`$.

$`\mathcal{A}^\ast`$ *refuses, or $`\mathcal{R}`$ forges at another point.* One solver always refuses. The other always forges by the simulation, and sets $`H`$ at $`\mu' \Vert \mathbf{w}_1'`$ in $`\mathcal{R}`$'s view alone. The challenger's signer meets that point with negligible chance. As $`\mu' \ne tr`$, a forgery at another point is verified without that input. Each solver is an EUF adversary, and together they cover the one bit that $`\mathcal{A}^\ast`$ computes by search.

$`\mathcal{A}^\ast`$ *forges, and $`\mathcal{R}`$ forges at the relayed point.* An MSIS solver draws $`\mathbf{u}`$, plays the stock game and always forges by the simulation. By (R2) it knows $`\mathbf{g}`$ with $`\bar{\mathbf{A}}\mathbf{g} = \mathbf{t} - \mathbf{t}^\circ`$ such that $`\mathbf{g}`$ and $`\mathbf{u} + \mathbf{g}`$ lie in one of the theorem's boxes. The key is not near-stock in this case, so no polynomial of $`\mathbf{g}_1`$ is zero. The two forgeries give $`\bar{\mathbf{A}}(\mathbf{x}' - \mathbf{x} + c \mathbf{g} - \pmb{\delta}) = 0`$, in the notation of Theorem 1. If this vector is not zero, it solves MSIS. If it is zero, then $`\mathbf{z}' = \mathbf{z} + \mathbf{o}`$ for $`\mathbf{o} = \pmb{\delta}_1 - c \mathbf{g}_1`$, which is fixed before places and signs. A place with $`o_j \ne 0`$ leaves the range if it is an edge with the sign of $`o_j`$. So $`\mathbf{z}'`$ passes with chance at most $`(5/6)^{\mathrm{wt}}`$, for the number $`\mathrm{wt}`$ of such places in triples.

Take one polynomial $`g \ne 0`$ and its $`\delta`$, both fixed before $`c`$. Multiplication by $`g`$ is invertible over $`\mathbb{Q}`$, so the $`c`$ with $`\delta - cg`$ supported on $`w`$ given places lie in an affine space of dimension $`w`$, which holds at most $`3^w`$ points of $`\lbrace -1, 0, 1 \rbrace^{256}`$. Hence the weight is at most $`w`$ with chance at most $`\binom{256}{w} 3^w p_c`$. Hölder's inequality over the five polynomials and a sum over $`w`$ give $`2^{-53.3}`$.

*The chance of a near-stock key.* Either the true secret has a polynomial in range, or another preimage does. For a true $`\mathbf{s}_1`$ of size at most 12,000, group the differences by the roots modulo $`q`$ at which their first part vanishes, at most 202 by the norm. A union over these, for a uniform $`\mathbf{A}`$, gives $`2^{-146}`$. The three figures of this proof are <sup>[computed](../code/calc/security/ladder-sums-barrier.py)</sup>. $`\square`$

The figure $`2^{-53}`$ is what the proof gives for the sparsest $`\mathbf{g}`$ that a reduction could choose. For a $`\mathbf{g}`$ drawn like a piece it is near $`(5/6)^{1200} \approx 2^{-315}`$. The theorem shows no weakness of any design, since $`\mathcal{A}^\ast`$ tells MLWE samples from uniform and solves SIS. It leaves open reductions that rewind (route (c) is one), run many copies, change the matrix, relay to points with no short offset, or read many points and pick one. It says nothing of a key that is summed in $`\mathbf{s}_2`$ alone.

### A shared stock key, and its price

The bound does not apply when the key itself is a stock key, shared by a dealer or by MPC. The reduction then plants $`\mathbf{t} = \mathbf{t}^\circ`$, as in [the theorem on key-only forgery](key-only.md), and simulates what the corrupt parties see with no regard to the key. With local nonces they see noisy copies $`\mathbf{u} + \mathbf{n}`$. Given a copy the key is narrower than $`\mathcal{U}`$, so no lift applies, and such a simulation pays for the leak by a Rényi step. For Gaussian noise of variances $`v_1, v_2`$ on the two parts, the best order loses at level $`\lambda`$

```math
L \approx 2 \sqrt{\lambda C} - C \ \text{ bits}, \qquad C = \log_2(e) \cdot \tfrac{10}{3} \left( \frac{1280}{v_1} + \frac{1536}{v_2} \right),
```

and all of $`\lambda`$ once $`C \ge \lambda`$. The simulator uses a Gaussian dummy key of $`\alpha`$ times the stock variance. Its moment is at most $`2^{\alpha(\alpha-1)C}`$, where only the mean of a challenge's spectrum, 49, enters. The loss is at most $`L`$ for challenges drawn apart from the key, with each opened nonce counted. <sup>[proof](key-only-routes.md#3-noisy-products-of-a-stock-key), Lemma 3</sup>

*With local rejection* the shares must be short compared with the nonce, all shares except one form a noisy image of the key, and a signature needs a rapidly growing number of attempts. The most favourable case is 2 of 2. Each share is Gaussian around $`\mathbf{u}/2`$, which makes the variance of the image four times that of a share. The nonces are Gaussian with widths 82,000 and 14,500, similar to Rime's, and a party accepts with chance $`e^{-7.3b - b^2/2}`$, where $`b`$ is 1.3 times the typical size of $`c\mathbf{s}^{(i)}`$ measured in these widths. At $`\lambda = 192`$, keeping the loss from the formula above to 40 bits or less means, for $`2^{64}`$ signatures, that a signature needs more than $`2^{17}`$ attempts. If the rejection tail is cut at 5 deviations and not at 7.3 (a heuristic for around $`2^{20}`$ signatures), the count is still above $`2^{12}`$. <sup>[computed](../code/calc/security/ladder-sums-barrier.py)</sup> For other distributions of the nonce we have no bound.

Mithril can share an existing ML-DSA key, and takes a middle way. It treats the copy as a hint and ends in MLWE at a narrower distribution (rung 3). Its Theorem 3.3 takes Gaussian secrets. It estimates a loss of at most 7 bits at up to ten times the traffic, and of at most 12 bits for narrow pieces outside the formal reduction ([Celi et al., 2026](https://eprint.iacr.org/2026/013), the discussion after that theorem).

*With no rejection* the shares need not be short. Uniform shares modulo $`q`$ under masks, as Flurry deals them, show nothing, and they cancel in the sum of the responses. Each opened nonce, answered or not, is then one copy at variances $`\sigma_y^2/49`$, and $`C`$ grows in proportion to their number. At nonce widths $`110{,}000/\sqrt{T}`$ and $`12{,}000/\sqrt{T}`$, about the room that the verifier leaves, and at $`\lambda = 192`$, [the lemma](key-only-routes.md#3-noisy-products-of-a-stock-key) loses 10 bits once opened nonces times signers reach about 50. <sup>[computed](../code/calc/security/ladder-sums-barrier.py)</sup> The responses are longer than Nilas's, and nobody can test one of them in public.

Rung 1 with local nonces is thus available, as an idea, to short-lived keys of small groups that accept a loss of tens of bits, after key generation by a dealer or by MPC. <sup>sketch</sup> The designs that reach rung 1 with a lasting key also hide the whole nonce. The one exception is an idea, [the warded signer](../ideas/test-split/warded-signer.md): a signer whose parties and a warden each draw and open nonces of their own, on a stock key, would stay on rung 1 while no epoch is broken.

## 5. Where each design stands

**Table 4.** The core of each design. The factors and the terms for samplers are those of the linked proofs.

| Design | Hidden piece | Core | Factors on the two problems | Samplers and rounding |
|-|-|-|-|-|
| [Rime](rime.md) | $`\mathcal{U}`$ | rung 2 by (a) or (b) | runs of key generation; rejection, $`2^{0.58}`$ and exponent 0.9996 at $`2^{64}`$ sessions; up to 1.5 bits on $`\mathsf{ST}`$ where released attempts are counted, since such a win can fall on a set point | a Rényi term under $`e^{0.01}`$ at order $`2^{14}`$ for the nonces; none for the pieces |
| [Nilas](nilas.md) | Gaussian, posterior at least $`(26; 7.5)`$ | rung 2 by (a) or (b) | honest offers $`U`$; $`K \lt 1.004`$ | $`1 + 2^{-77}`$ a drawn vector and $`e^{2^{-100.4}}`$ a rounding, inside $`K`$; $`\varepsilon_{\mathrm{prec}}`$ |
| [Flurry](flurry.md) | Gaussian, posterior at least $`(25; 6)`$ | rung 2 by (a) or (b) | honest offers $`U`$; lift under 1.61 | as Nilas; $`2^{-383}`$ an honest opening |

**Strong unforgeability.** This adds $`\mathsf{MSIS}(1{,}048{,}182;\ 1{,}047{,}554)`$ for a solver that holds the key, an instance within the one ML-DSA-65 itself uses.

**Open problems.**

- A reduction that assumes only the EUF-CMA security of ML-DSA as specified and falls outside the class of Theorem 3, or a broader bound of that kind.
- A route that uses no decision problem and loses less than a fourth root when no preimage of a corrupt image is known, and route (c) in any quantum form.
- A bound for many keys that share a matrix, with a loss below $`U`$ to the stock MLWE instance.

## How the Lean model differs

The Lean development proves the steps of routes (a) and (b) for one piece with no side value ([Forgery.lean](../lean/Common/Ladder/Statement/Forgery.lean "Planting, LowPart")). It also has Lemma 1, with its last claim stated for finite orders above 1 ([Convolve.lean](../lean/Common/Ladder/Statement/Convolve.lean "Deconvolution, Nearest")), and both forms of Theorem 2 for fixed centres and exact draws. The closed bound it gives for Gaussians has $`\alpha^2`$ in place of $`\alpha(\alpha - 1)`$ in the exponent ([AnyWidth](../lean/Common/Ladder/Statement/Convolve.lean "AnyWidth"), [SharpSum](../lean/Common/Ladder/Statement/Classes.lean "SharpSum")). The step from one noisy copy to the MLWE of ML-DSA-65 is proved there for uniform challenges ([HintDirect](../lean/Common/Ladder/Statement/Hint.lean "HintDirect")). Challenges chosen during the run, the term $`\varepsilon_{\mathrm{prec}}`$, route (c) with two runs and with four, and Theorem 3 are proved by hand.

## Credit

Route (a) simulates the key by the method of [Damgård, Orlandi, Takahashi and Tibouchi, 2021](https://eprint.iacr.org/2020/1110). Route (b) redraws the low part as Mithril does ([Celi et al., 2026](https://eprint.iacr.org/2026/013)). The middle way of section 4 is Mithril's practice of treating a copy of a shared stock key as a hint. Route (c) invokes the forking lemma of [Bellare and Neven, 2006](https://doi.org/10.1145/1180405.1180453). Its form with four runs has the loss of the double forking that [Maxwell et al., 2018](https://eprint.iacr.org/2018/068) use for MuSig ([MuSig2](../references.md#musig2), section 5 and Theorem 1). Their second fork is on the hash that aggregates keys, and ours is on the hidden piece. Theorem 3 is a meta-reduction, and (R2) adapts the notion of an algebraic reduction, as stated by [Kiltz, Masny and Pan](../references.md#kmp16) (Remark 4.7). The single noisy copy borrows the idea of Hint-MLWE ([Kim, Lee, Seo and Song, 2023](https://eprint.iacr.org/2023/623)), the Rényi steps are done as in [Bai et al., 2018](https://eprint.iacr.org/2015/483), and quantum extraction from the commitment's table follows [Don, Fehr, Majenz and Schaffner, 2022](https://eprint.iacr.org/2021/280). We quote the core-SVP figures for ML-DSA-65's own instances from the [Dilithium specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf).
