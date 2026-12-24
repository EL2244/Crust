# Glaze: from the calls of the specification to the theorem

[Glaze's theorem](glaze.md#theorem) is proved for an idealised signer in which each step of a run, a pool or a block is called once, with a refusal ending it. As this page shows, the theorem holds for the calls as [the specification](../specs/glaze.md) writes them, on hosts that obey [the premise of section 1](#1-refused-calls). This is true also of its Corollaries 1, 2 (b) and 3, of Theorem N on a dealt key and of the two theorems on generated keys. Each result holds with its own terms and those of the hedge, and is still bound by the duties and set in the model it was stated under: a dealt or a generated key, and exact draws or programs that meet Table 9. The term $`\varepsilon_{\rm P}`$ of the argument is stated for both parameter sets. Lean checks a narrower case by another route and with a bound of its own, as [section 7](#7-limits) describes. The proof closes six gaps that separate the idealised signer from the specification:

- refusals that leave a step callable again add nothing to the bounds ([section 1](#1-refused-calls));
- a stream that the code reads at a fixed length is short only with negligible probability ([section 2](#2-public-streams-of-fixed-length));
- the pick loop is quick to finish for any share of admissible challenges ([section 3](#3-the-pick-loop));
- the second parameter set of the argument achieves 228 bits ([section 4](#4-the-argument-at-228-bits));
- the terms of the hedge pay for a request repeated under it, and two smaller steps change no term ([section 5](#5-three-small-steps));
- under streams that draw again, kept values have the distribution that the proof assumes ([section 6](#6-streams-that-draw-again)).

Letters, lemmas and games carry the meanings they have in [the proof](glaze.md). Section numbers with no link point to the specification.

**Theorem.** Let honest parties run the calls of sections 7 to 10 and 13, on a key with a list as [the centred row](../specs/glaze-centred.md) changes them, with either set of the argument and on hosts that keep [the premise of section 1](#1-refused-calls). Take the theorem, its Corollaries 1, 2 (b) and 3, [Theorem N](glaze-centred.md#3-theorem) on a dealt key, [the theorem on the five rounds](glaze-keygen.md#3-the-theorem) or [Theorem 1 for a key that all parties make](glaze-keygen-all.md#4-the-theorem), each in its own model (exact draws, or programs that meet Table 9) and under its own duties. Each holds for these calls with its own terms and those of the hedge, which the last one includes, in either part of Corollary 4. With no term for the hedge, all but the last hold for the same calls on uniform, independent and unseen bytes in its place, 32 at Prove too, and with no test on an own key. Here

```math
\varepsilon_{\rm P} = Q_h2^{-191.9} + 2Q_h^22^{-384} \ \text{ at 192 bits}, \qquad \varepsilon_{\rm P} = Q_h2^{-229.2} + 2Q_h^22^{-512} \ \text{ at 228 bits}.
```

Each reduction performs at most $`2^{11}Q_a + 2^{18}`$ rounds of the pick loop altogether, and the solver for ST issues at most $`Q_h + 2^{18}Q_a + 2^{25}`$ queries. The share of admissible challenges enters none of the terms.<sup>proof, from Lemmas 1 to 7; figures [computed](../code/calc/variants/glaze_calls.py)</sup>

*Words.* The *host* of a party is the machine with one store that runs it, with all parties and processes that use this store ([Table D of Glaze's proof](glaze.md#the-deal-the-reservation-and-the-coordinator)).

## 1. Refused calls

The proof works in the *once game*, which allows each step of a run, a pool or a block one call. In it a call spends its step, and a refusal ends the run, the pool or the block. Most refusals in the specification are *idle*, meaning that they change nothing and a later call of the step is allowed. The rest *spend* what the once game spends. Table 1 classifies the tests as [the signer](../code/glaze/core/src/session.rs) and [the engine](../code/glaze/engine/src/pool.rs) run them. An *act* of a host is one of the following: starting the engine with its request; the reference string accompanying each call of the engine; a taking, load, Keys, Recover or Install; a new signer; the handing of coins; a retirement, a drop or a restart; or choosing the approval attached to Reveal. A value is *public* if some program computes it with its input restricted to the description, the requests and replies up to that point, the refusals along with their kinds and names, the verdicts of Lemma 1, the approvals and the acts, where the program may call the oracles on these. Such a program is a *rule on public values*. Its work and oracle calls are included in the adversary's count, the reason being that $`\mathcal{B}`$ of Lemma 2 runs the rule. This counting is necessary, because the public key and the replies determine the secrets.

**Premise on hosts.** Each act is picked by the adversary or by a rule on public values. Section 11 and Table 1 of the proof ask this of the caller. A host that acts on a secret bit shows it at the next refusal for want of coins, a pool or a file.

| Call | Idle refusals | Refusals that spend |
|-|-|-|
| start of the engine | request, task, row, reference string and, on a key with a list, (B0): public; the tests on keys | none |
| a round of the engine, its last delivery | the session has ended | each other failure, of the reference string too, ends the session |
| Pool1 | form, set, row, (B5), (B6), names and count of the coins, the last id: public; whether coins are held; the tests on keys and of the share | an entry of $`\mathbf{a}`$ beyond 3,280: the coins are gone |
| Pool2, Pool4, Pool6 | turn, form, range, (V2), (V3b): public | none |
| Pool3, Pool5 | turn, form, (V3), (V3a): public | none |
| Pool7 | turn, form, range, (V3c): public | (V3d) ends the pool |
| Commit, Reveal, Score, a retirement | form, pool id, block, (V4) to (V9): public | none |
| Prove | form, range, pool id, (V10): public | (V11), (V12), a witness out of range: the block is used |
| Answer | under 34 bytes, pool id, block, the state in (V13): public | all other tests: the block is used |

**Table 1.** The refusals of sections 7 and 9. The *tests on keys* ask that the pair keys inside the set are not zero and differ, and that the own key is not zero and differs from each pair key. With them stands the test of the share in (V1), which an entry passes but for a zero rest on a generated key. The *test of the share* asks that the share lies below $`2^{40}`$, is the rest at $`N = T`$, and is zero if the rest is.

For some rows, Table 1 rests on reading the specification beside the crates; see [Limits](#7-limits).

Three more tests of these calls read secrets. They never refuse on an entry that passed the key check, and an honest party signs on no other. The digits of $`\kappa`$ fit by (K1). For an admissible challenge of weight $`\tau`$, (K3) gives $`\lVert\kappa c\rVert \le b`$. The prover's own leaf, block commit and link are formed again from values that the pool keeps unchanged.

**Lemma 1 (three verdicts may show).** All bounds hold in the once game that also shows (i) whether the tags of each reply of the engine passed, (ii) for each entry, at its first load, the verdicts of the tests on keys and of the share, and (iii) whether each taking, load, Keys, Recover and Install passed.<sup>proof</sup>

*Proof.* Each game must form these verdicts, and each hop must keep its price. A verdict reads a seed, root or key of key generation, and a pair key in (i), only through values of oracles. So it leaves each chance of a guess as it was up to Game 2, and each reduction there forms it by the honest code. Processes under other keys keep this code, on real values.

(i) From Game 2 on, a tag under the channel key of two parties outside $`U^\ast`$ passes at a served run just if a served run has sent it on this input, and all other keys meet $`U^\ast`$, so the game may hand them out. Then the verdict is public. Served runs keep their code for tags and echoes beside [the engine's simulator](moulin-unaided-engine.md#7-the-simulator), so Lemma C stands. A run that is not served keeps all its code, on inputs under a sid of its own.

(ii) A dealer refuses a deal that fails these tests, so on a dealt key they pass. On a generated key the paragraph on keys in Lemma F, and for the own key Game 0, abort at each failure that reads a hidden key, when the keys are fixed, before the hop that prices a query at this key, and at their prices there. The verdicts then follow from keys that meet $`U^\ast`$. At $`N = T`$ [Lemma A](glaze-keygen-all.md#3-the-key-of-a-run) (f) serves alike. There share and rest are a piece that passed Fit, so it is not zero, and it is short by [Lemma N6](glaze-centred.md#2-lemmas) (c). At $`N \gt T`$ Lemma 6 (b) gives the bound on a generated share, and Game 2 aborts at a zero rest, as in (iii).

(iii) Entries arrive and stay unchanged, by Tables 1 and D of the proof, and Install reads public values. On a key with no list, dealt or of Corollary 2 (b), one test on a secret can fail, the refusal of a zero rest, since the key check is [one integer program](glaze.md#the-key-check-over-all-sets), whose repeat gives the first verdict and $`\kappa`$. On a key of the five rounds (V1) can refuse a zero rest too, which is a verdict of (ii). Game 2 aborts at a zero rest outside $`U^\ast`$, at under $`2^{-2300}`$, as for [(G1) on requests](resets-glaze-requests.md#3-what-the-plain-game-may-show), and on a generated key beside its abort on the key check. All other tests on secrets pass: by Lemma N6 (a) and Lemma 6 (b) on a key with a list, and by Lemmas G (e), [G′](glaze-keygen.md#2-the-model-and-the-lemma) (g) and A (a) on generated keys. $`\square`$

The tests at each round of the engine are the public ones, the test of the tags, and the party's own tests, which [the crate](../code/moulin/mpc/src/error.rs) reports as one kind in a round. Own tests run last in their round, and a draw that hits its cap goes on with a fixed value and reports nothing. By (i), then, the kind of a failure is settled by whether a failure occurred.

**Lemma 2 (idle refusals are free).** Let all challenges have weight $`\tau`$, as after Lemma 3. For each adversary $`\mathcal{A}`$ against the calls of the specification there is an adversary $`\mathcal{B}`$ in the game of Lemma 1 that wins with the same chance, at the same $`Q_a`$, $`Q_s`$ and $`Q_{\rm run}`$. The second game reads the oracles only at inputs that the first one reads.<sup>proof</sup>

*Proof.* $`\mathcal{B}`$ runs $`\mathcal{A}`$ and keeps, for each honest process, its *turn*: the round of each session, the names of the coins that it holds, the last id, the step of its pool and the state of each block. On each call it makes the tests of the second column, in their order. If one fails, it returns this refusal, with its name. Otherwise it passes the call on, with the bytes that $`\mathcal{A}`$ supplies in Corollary 4 (b), and returns the reply. It passes approvals and acts on at once, forms the acts that follow a rule, and reads their verdicts by (iii).

By induction $`\mathcal{B}`$ knows the turn. A call that it passes on takes its step or spends, alike in both games. Three calls pass with no reply: $`\mathcal{B}`$ sums the check shares for (V3d), a retirement that passes its tests always acts, and (i) with public tests decides the last delivery. A pool id hashes a digest of the task and of the common parts of replies. So by the premise $`\mathcal{B}`$ knows which coins a process holds. A party has sent its root, commitments and scores before a step tests them at its place. A Pool1 that passes drops the pool before it, to which $`\mathcal{B}`$ then sends nothing more, and new coins replace old ones alike. A refusal that spends names nobody, or its name follows from sent bytes.

Each idle test comes before the first draw of its call. The crate hashes the hedge before most tests of a step, and an idle refusal reads nothing of this value, so leaving the hash out changes no reply. A refused start may raise the count of section 11. The once game lets the count skip values, since the proof of Corollary 4 reads only that no value comes twice. A refused start is no run, so the count, with its 8 bytes, gives the premise of part (b) for up to $`2^{64}`$ starts of a party under the key, refused ones included. So views and approvals agree in both games, and $`\mathcal{B}`$ makes the calls of honest code for the same tests. $`\square`$

Each term in $`Q_h`$ bounds an event on the set of inputs that are read, so tries add no term. A try that guesses an unsent secret or a preimage of a listed digest is a query of $`\mathcal{B}`$, which $`\varepsilon_1`$ and Game 1 price. The bytes of an idle refusal stay unseen, so the duty of section 11 on passing bytes again is read only after refusals that spend.

The step is exact in any model of the hash. It also holds in [the counted game](resets-glaze-requests.md#3-what-the-plain-game-may-show), whose gifts $`\mathcal{B}`$ passes on, since an idle refusal runs no loop on a secret.

The step calls on one rule of the specification: a failure in the engine must end the session. A round that could be retried would let each try test a guessed tag, and the term $`Q_{\rm run}2^{-249}`$ of Lemma F would then count tries, not runs.

## 2. Public streams of fixed length

In the proof, SampleInBall and ExpandA are as FIPS 204 defines them, on streams of any length. Under Appendix C of FIPS 204 a build may stop at any length at or beyond its least limits: 221 bytes for a challenge, 298 candidates for an entry of $`\mathbf{A}`$, and 121 tries at one place of a challenge. [The code](../code/common/mldsa/src/sample.rs) reads 256 and 336 and puts no cap on tries. A stream is *short* if a limit is not enough for it. When a stream is short, a signer of this code carries on, as [the interface](../specs/mldsa-interface.md#duties-of-every-construction) allows, with a challenge of weight under $`\tau`$ or with zeros in the entry, and its verifier refuses. A challenge of lower weight can pass the test of section 8, and (K3) does not cover it. The refusal at Score could then read $`\kappa`$.

**Lemma 3 (short streams).** A uniform stream overruns each of the least limits with chance under $`2^{-256}`$. At the code's lengths the chance is under $`2^{-425}`$ for $`\tau = 49`$, $`2^{-331}`$ for $`\tau = 60`$ and $`2^{-546}`$ for an entry of $`\mathbf{A}`$. To pass to the standard's functions costs at most $`Q_h2^{-256}`$, twice this with a cap on tries beside a length, or $`Q_h2^{-331}`$ for the code, which lies inside the slack of $`\varepsilon_{\rm run}`$.<sup>proof; chances [computed](../code/calc/variants/glaze_calls.py), exactly; for steering at weight 49, at $`2^{-400}`$ a call, in [Lean](../lean/ties/Refine/Glaze/Statement/Crate.lean)</sup>

*Proof.* Take this step first, in the real game. The two games agree until a call reads a short stream, and each of at most $`Q_h`$ streams is uniform when it is first read. A verifier that refuses at a length of its own only removes wins. The term $`\varepsilon_{\rm run}`$ pays for at most 129 hidden strings with $`256\,Q_h2^{-256}`$, or for 513 with $`1024\,Q_h2^{-256}`$ at 17 of 25, and $`R \ge 1`$. The last test alone makes 34 calls, which $`Q_h`$ counts as in [Rime's model](rime.md#3-the-model), so what is left still holds the $`N^32^{-257}`$ of Lemma F and the terms under $`2^{-2300}`$. $`\square`$

Outside the engine, no other public stream can be short. Pads and the coins of the final rounding accept each value as it arrives. The draws below $`n`$, the rotation, and the elements, points and positions of the argument keep reading until they have their values, a case that [section 6](#6-streams-that-draw-again) deals with. The proof of work spends one call on each 64-bit nonce, and it ends unless every call misses. Lemma F puts a term on the caps of the engine, and Table 9 of the proof puts one on the failed draws of Rime's sampler.

## 3. The pick loop

Write $`\mathsf{n} = 256k`$ for the length of an image and $`p_0 = (1 - 1/q)^{\mathsf{n}}/1024e_{\rm s}`$, which is at least $`0.99975/1024`$ in both formats. Let the second half of Game 8 draw the pick of an attempt, when its list completes, by running the rule on a uniform opened sum and 64 uniform values. If the pick is void, it keeps these values.

**Lemma 4 (the loop).** Take a good matrix, any table of SampleInBall, any row of Tables 3, 3b and 3e or of Theorem N, and on a centred row any file.
- (a) The 64 inputs of an attempt differ pairwise.
- (b) For a pick that is not void, each round stops with chance at least $`p_0`$, given the past.
- (c) For a void pick, a uniform image in $`\mathcal{G}`$ and the kept values have the distribution that the first half of Game 8 asks.
- (d) All loops together end within $`2^{11}Q_a + 2^{18}`$ rounds, except with chance $`2^{-293}`$. One loop ends within $`2^{18}`$ rounds, except with chance $`2^{-369}`$.<sup>proof; figures [computed](../code/calc/variants/glaze_calls.py)</sup>

*Proof.* (a) The six places are distinct, and two choices differ at one of them by $`\pm 1`$ modulo 16.

(b) The pick $`\tilde{c}`$ is admissible. A round puts it at index 0 with chance $`1/64`$. The weight $`\varphi_{h\Sigma}`$ lies above the smoothing bound, so by [Rime's Lemma 3 (a)](rime.md#62-game-4-brings-smoothing), for a coset and for the normaliser, each value of the last image has mass at least $`q^{-\mathsf{n}}/e_{\rm s}`$. All cells hold equally many values of $`[0, q - 1)`$, their count is a multiple of 16, and the opened sum is the last cells plus a fixed vector. So on one image of $`\mathcal{G}`$ in 16 the four low bits of the first opened cell are zero. Steer and SteerC then take the first admissible value, which is the one at index 0.

(c) A pick is void just if none of the 64 values is admissible, whatever the sum and the file. So given a void pick the values are independent, uniform among those that are not admissible, and independent of the sum. Nothing has shown the kept ones. The game writes them at inputs that hold the digest of an approved message, which a win does not meet.

(d) At most $`Q_a`$ loops run, one after another. By (b) the count of stops among $`M = 2^{11}Q_a + 2^{18}`$ rounds lies above a binomial count $`X`$ with $`M`$ tries of chance $`p_0`$. Put $`\vartheta = 1024p_0`$ and $`t = 1.59`$. Then $`\Pr[X \lt Q_a] \le e^{tQ_a - Mp_0(1 - e^{-t})}`$, and $`2\vartheta(1 - e^{-t}) \ge t`$ leaves $`e^{-256\vartheta(1 - e^{-t})} \lt 2^{-293}`$. The second claim is $`(1 - p_0)^{2^{18}}`$. $`\square`$

The kept round has the distribution of Lemma 9 (c) after any number of rounds. This gives Lemma 9 (d), at the cost $`2^{-293} + 2^{-165.5} \le \varepsilon_{\rm post}`$. For a uniform sum and 64 uniform values of $`\kappa_c`$ bits, the event in (b) gives each admissible value a mass of at least $`2^{-\kappa_c}/16`$ under the pick, which is the lower bound in [Lemma N2](glaze-centred.md#2-lemmas) (d). A round forwards at most 63 inputs of the hash and 63 of SampleInBall, and the draw of a pick 64 more, which gives under $`2^{18}Q_a + 2^{25}`$ calls. The share of admissible challenges enters only the rate of void attempts.

## 4. The argument at 228 bits

Both parameter sets in [the crate](../code/glaze/proof/src/params.rs) use the same witness, relation, 8,192 leaves and 12 bits of work. The differences are in Table 2.

| | 192 bits | 228 bits |
|-|-|-|
| bytes of a digest; of a salt | 48; 24 | 64; 32 |
| points $`\ell'`$; combinations; positions; polynomials of the test | 6; 5; 27; 20 | 7; 6; 32; 22 |
| degree of a witness row; of the two kinds of mask; of a check | 21; 173, 57; 189 | 22; 182, 59; 198 |
| columns of the two kinds of mask; their offsets | 11, 4; 8, 12 | 11, 4; 0, 11 |
| rows; entries in a row; $`d_0`$ | 88; 56; 82 | 92; 59; 90 |
| the degree test | −207.0 | $`\binom{8192}{92}P^{-22}`$: −242.6 |
| the combinations | −219.5 | $`P^{-6}`$: −263.4 |
| the points | −218.1 | $`\binom{198}{7}/\binom{P - 2^{20}}{7}`$: −254.0 |
| the positions lie among $`d_0`$ | −198.2 | $`2^{-12}\binom{90}{32}/\binom{8192}{32}`$: −229.2 |
| a salt; the seed of a block | −192; −256 | −256; −256 |
| the positions of the party's own proof | −269.8 | $`2^{-12}/\binom{8192}{32}`$: −310.2 |
| the sum | −191.9 | −229.2 |

**Table 2.** Parameters, and $`\log_2`$ of the errors per hash call, rounded up, in the order of Table 6 of the proof.<sup>[computed](../code/calc/variants/glaze_calls.py)</sup>

**Lemma 5 (Lemma P at 228 bits).** With salts of 32 bytes, [Lemma P](glaze.md#single-use-the-proofs-and-the-log) holds at the second set with $`\varepsilon_{\rm P} = Q_h2^{-229.2} + 2Q_h^22^{-512}`$.<sup>proof</sup>

*Proof.* These are the places where its proof reads a number. *The log.* All digests of the argument and of the pool's tree have 512 bits. Collisions cost $`Q_h^22^{-513}`$. A query holds at most two strings as children, root or digest, so a new output meets one with chance under $`Q_h^22^{-512}`$ in all.

*(a)* The union runs over sets of $`d_0 + 2 = 92`$ positions, and each of 22 combinations fits with chance $`1/P`$. A polynomial of degree $`d`$ in $`\nu`$ columns has the offset $`\delta = 16\nu + \ell' - (d + 1)`$. The verifier's formula puts column $`j \lt \nu - 1`$ at the power $`16j`$ and the last one at $`16(\nu - 1) - \delta`$, and a column has degree $`15 + \ell'`$. So for any matrix it gives a polynomial of degree $`d`$ or less if $`\nu = 1`$ and $`\delta = 0`$, or $`\nu \ge 2`$ and $`0 \le \delta \le 16`$. Table 2 meets this.

*(b)* Six independent combinations hide a false constraint with chance $`P^{-6}`$. The two identities have degree at most $`9 \cdot 22`$ and 59, and seven distinct points are drawn uniformly from $`2^{20}`$ on. A false evaluation gives an interpolant of degree $`d_0 = 59 + 32 - 1`$ that differs from the true one. Work and positions are two calls on one transcript and nonce, and both values are drawn when a query first holds these.

*(c)* Each message is uniform through coins of its own, by four invertible maps. A witness row is a fixed polynomial plus the polynomial that vanishes on $`1, \dots, 16`$ times a uniform one of degree 6, and this takes uniform values at seven points outside that set. The seven values that split two columns, and the seven last rows of a layer, enter with the powers $`16, \dots, 22`$ of seven distinct nonzero points. A row of the commitment takes 32 random values at $`60, \dots, 91`$, which fix its values at 32 positions one to one, since the coset holds none of $`1, \dots, 59`$. The first mask has as many coefficients as the polynomial that it hides. The second has 60 and sums to zero on $`1, \dots, 16`$, and 59 are sent. The simulator sets 33 leaves.

*(d)* The two sets of 32 positions are uniform and independent. $`\square`$

At $`Q_h = 2^{128}`$ this makes $`\varepsilon_{\rm P} = 2^{-101.2}`$, and $`2^{-63.9}`$ at the first set. The other lemmas do not depend on the parameter set, and the parties of a key all take one set from its description (section 11).

## 5. Three small steps

**Lemma 6.** (a) At 192 bits a verifier tests the path of a block commit on all 64 bytes, and its digest on the first 48. No step tests that the last 16 are zero, and Lemma P does not need it. (b) The dealer's tests of section 5 on sizes, on the sum of shares and on a zero rest change no term, nor does the bound on a share in (V1), and $`R`$ stays that of the theorem. (c) The terms of Corollary 4 pay for two calls of Pool5 at one party on one request, also where the party stands at unlike places in the two sets.<sup>proof; figure [computed](../code/calc/variants/glaze_calls.py)</sup>

*Proof.* (a) Read the first 48 bytes of the string at the place of a block as its digest. The root fixes this string, by the stop on collisions and late preimages, and at an honest place it is the party's own. The stop compares new outputs of 48 bytes with the heads of the same two strings of a query, so its count stays. The statement hashes the head alone.

(b) The tests on the sum, on $`\mathbf{t}_0`$ and of rest against share pass on each honest deal. An entry of a scaled share or of $`\mathbf{u}_0`$ is a sum of independent centred discrete Gaussians, and its bound lies over $`2^{14}`$ deviations out. A rest is zero as rarely as in Game 2. So a deal fails with chance under $`2^{-2300}`$, for programs too by Hölder's inequality at the order of Table 9. Drop the tests, in (V1), at each load and at the dealer, in the real game, where the dealer makes $`R`$ deals in the mean. Its tests on keys count in $`R`$.

After five rounds a share is a centred residue modulo $`q`$. After the eight steps of Corollary 2 (b) a scaled share sums pieces of deviation under 27, with weights that add up to at most $`D\binom{N}{T-1}/T \lt 2^{28.2}`$ on the scale $`D`$. So it reaches $`2^{40}`$ only if a piece has an entry over 3,500, more than 128 deviations out. Rime's sampler returns at most 524 at these variances ([Lemma D](glaze-keygen.md#1-the-key) (b)). An exact draw of a piece is the answer of an oracle at its seed, as in [(R7) on requests](resets-glaze-requests.md#1-seven-readings-of-the-rules), and $`Q_h`$ counts these calls. So such an entry comes with chance under $`Q_h2^{-11000}`$ in all, inside the slack of $`\varepsilon_{\rm run}`$.

(c) [The proof there](glaze.md#the-hedge) needs that no two such calls draw. Let Game 0 end, as a win, at the first two calls of a party that draw on one step and request, the engine's start apart. Until then its argument stands. Take the abort of Lemma 8 (a) at unsent secrets of 32 bytes at the end of Game 1, where identifiers are distinct. It costs $`h_{\max}Q_h2^{-256}`$ there, times $`R`$ where Game 1 follows the guess. Game 5 no longer pays this part of $`\varepsilon_1`$, which the bound holds with the factor $`R\eta`$. The abort reads the log and draws after the final check, so a win stays an event for Lemma C, and the reductions of Games 2 to 4 test it. Now only Pool5 can end the game.

Let a party send the second secret $`\sigma'`$ of a pool in which it has the place $`p'`$. Take a pool whose second secret it sent earlier, and so after it accepted the list of second commitments there. A request that passes (V3a) in both pools holds $`\sigma'`$ at $`p'`$, by (V2) and off collisions, and $`\sigma'`$ opens the string at $`p'`$ in the earlier list. Off collisions and late preimages this string had one preimage under its name, already when the list came. Up to the abort above the game may send its commitment as a uniform string, so $`\sigma'`$ is uniform given all that precedes its sending and all other secrets. So each earlier pool costs $`2^{-256}`$, and all pairs under $`Q_{\rm run}^22^{-257}`$. Pay this, and the end is a loss from here on. $`\square`$

## 6. Streams that draw again

[Lemma R](glaze.md#fixed-point) begins with the distribution $`p`$ of the kept vectors, and Game 8 writes streams whose kept vectors it has chosen. A *reader* goes through the bytes of a stream in order, stops at a place fixed by those bytes, and returns a value.

**Lemma 7 (the stream of a rotation).** Let the stream be uniform. Then Expand of section 4 ends with chance 1. The kept words of its 257 vectors are independent. Those of a vector of length $`m`$ are $`\lceil m/2\rceil`$ independent uniform pairs, conditioned on both rules: each first word is $`2^{28}`$ or more, and $`4\lVert\mathbf{x}\rVert^2 \ge m2^{56}`$. So with a uniform real behind each word they have the distribution $`p = p^\ast(\cdot \mid \mathcal{C})`$. The dropped words, their places and the rest of the stream are independent of the kept words.<sup>proof; the distribution of the kept words in Lean, [on bytes](../lean/ties/Refine/Glaze/Proof/Bytes/TurnWords.lean "law_turn, kept_apply") and [for the rotation of the game](../lean/ties/Refine/Glaze/Proof/Bytes/Turn.lean "words_mass")</sup>

*Proof.* Let a reader stop on the string $`\sigma`$ with chance $`\lambda(\sigma)`$. This event reads the bytes of $`\sigma`$ only, so given it the later bytes are uniform. Hence readers that run one after another, each from the byte at which the last one stopped, read independent strings. Let a reader run again until its value meets a rule of chance $`\lambda_0 \gt 0`$. It drops $`\sigma_1, \dots, \sigma_n`$ and keeps $`\sigma`$ with chance $`\lambda(\sigma_1)\cdots\lambda(\sigma_n)\lambda(\sigma)`$. The sum of this product over the dropped strings is $`\lambda(\sigma)/\lambda_0`$. So the loop ends with chance 1, it is a reader, and the kept string is conditioned on the rule and independent of the dropped ones.

A call of pair is such a loop on 16 bytes, with $`\lambda_0 = 1 - 2^{-36}`$. A try at a vector runs $`\lceil m/2\rceil`$ calls in turn. For odd $`m`$ it leaves out the second value of the last pair, which no step reads, so the vector holds $`m`$ of $`m + 1`$ values that are independent and normal on exact reals. The next try, or the next vector, starts with a new call at the next byte. The second rule reads kept pairs only, so the pairs that are dropped inside the kept try stay independent of them. To condition on the first rule and then on the second is to condition on both, which is $`\mathcal{C}`$. This event implies the condition of $`p^\ast`$ and has a positive chance under it, by the proof of Lemma R, which reads independent reals only. $`\square`$

A game that has drawn kept words can therefore run Expand on fresh bytes and put those words at the kept places. They are still kept there, as the words meet both rules. The shifts and the final rounding draw from streams under their own labels, and as 32 divides $`2^{64}`$ and $`2^{26}`$ divides $`2^{32}`$ there, they come out uniform with no second draw. The first paragraph of the proof also delivers uniform values below $`P`$ and, conditioned on the values kept earlier, uniform sets of points and of positions in the argument.

*Proof of the theorem.* Lemmas 3 and 6 (b) act in the real game, and Lemma 2 passes to the game of Lemma 1. There the games run in their order, from Game 0 on where the calls hash the hedge, with Lemma 6 (c) in Games 0 and 1, Lemma 6 (a) and Lemma 5 for Lemma P, Lemma 4 in Lemma 9, and Lemma 7 in Lemma R and Game 8. The lemmas read how the key was made only in Lemma 1, $`\varepsilon_{\rm run}`$ and Lemma 6 (b) and (c), and the rule of steering only in Lemma 4. So they serve each listed result. $`\square`$

The same holds [beside one sound party](glaze-keygen-all.md#5-one-sound-party) and for [several descriptions](glaze-keygen.md#4-several-descriptions). There $`\mathcal{B}`$ stands only before the processes that Games 0 and 1 treat as honest, from the split or guess that names them, and all other processes keep their code.<sup>proof</sup>

**Corollary (deals that are named during the run).** Take [the game of deals](second-committees-pingo-glaze.md#the-game-of-deals), called D here, and let all honest processes run these calls. Let each act of a host be picked by the adversary or follow a rule that reads only words, clocks, the public fields of its records, the verdicts of its steps in Table D of the proof, and values that are public under some entry. The work and oracle calls of such a rule are included in the adversary's count, as in [section 1](#1-refused-calls). Then [Theorem 4.1](second-committees-pingo-glaze.md#the-theorem-on-deals) of D holds, with each $`\mathsf{B}_c`$ at the terms and counts of the theorem above.<sup>proof</sup>

*Proof.* Take Lemma 3 first, in the real game and for all code at once, since $`Q_h`$ counts all calls. A win needs a deal that goes on, so the sum holds some $`\mathsf{B}_c`$, and the slack of its $`\varepsilon_{\rm run}`$ pays this step. From here neither SampleInBall nor ExpandA is cut, so the failed tries that the adversary of $`\mathsf{L}_c`$ names make none short.

Lemmas 5.1 to 5.5 of D read dealers, words, seals, takings, the names of coins and tests on rows, which an idle refusal leaves as they are. Read $`\mathsf{L}_c`$ with these calls, and let it show the verdicts of Lemma 1. In Lemma 5.6 the adversary $`\mathcal{B}`$ holds all words and clocks and the public fields of all records, and runs all processes but those on true entries, whose requests, replies, refusals and verdicts pass through it. By Lemma 5.4 (c) it has the other verdicts of hosts. So it forms each act, and for $`\mathsf{L}_c`$ all acts are picked by the adversary.

One act has no match in $`\mathsf{L}_c`$. A host may hand the coins of a session on one entry to a signer on another, where at least one of the two entries is true. By Lemma 5.5 no Pool1 takes them, and its tests read only their names and count, which $`\mathcal{B}`$ knows as Lemma 2 knows a turn. So $`\mathcal{B}`$ does not pass this handing on. It answers each Pool1 of such a signer itself, by the second column of Table 1 and the verdicts of Lemma 1 (ii), which it forms itself on an entry that it knows, until other coins replace these, and it passes on no Pool1 on coins that such a handing wiped or took away. Processes on true entries start after $`\tau`$, when the description shows, so Lemma 2 is exact in $`\mathsf{L}_c`$.

It remains to sort the other lemmas by the four kinds of Lemma 5.7. The dealer's tests on keys, sizes, sums and a zero rest beside a share stand in the first five rows of Table D, by section 5, so $`R_c`$ counts them. A true entry comes from a draw that passed and is stored as it was dealt, by Lemma 5.4 (a). So the repeats of these tests pass, which gives Lemma 1 (ii), and Game 2 drops them with no term, since a win on a draw that passes all tests is a win on a draw that passes the key check. This stands for Lemma 6 (b). Tags, a zero rest, secrets of pools and streams of rotations are drawn at $`\tau`$ or later, so Lemmas 1 (i) and (iii), 6 (c) and 7 are of kind (ii). Lemma 4 holds for each good matrix, table, row and file given the past, which is kind (iv), and it takes the place of the share in the row for Game 8. Lemmas 5 and 6 (a) change lengths and counts in the rows for Games 1 and 5, and no kind. $`\square`$

## 7. Limits

- *Lean.* [The Lean development](../lean/ties/Refine/Glaze/Main.lean) refines each call a signer makes to a text of section 9, along a route other than that of Lemma 2. In its game a refused step can be called again. [The text on any bytes](../lean/ties/Refine/Glaze/Statement/InBytes.lean) passes over to this game. [Each reason for a refusal](../lean/ties/Refine/Glaze/Statement/Reasons.lean) and each proof behind the crate's bytes is formed from public values at $`2^{23}`$ calls per move, which is where Lean's bound comes from. The case it covers is the 12 rows of Table 1 of the specification at 192 bits, with a dealt key, ideal coins, fresh bytes, typed tables for oracles, the game's prover, no test on keys or of the share, and a host with one signer for each set that takes coins when the pool starts. Its version of Lemma 3 charges $`2^{-400}`$ for each call and $`2^{24}`$ times as much for each move, for steering on 256 bytes. Its verifier reads 256 bytes for SampleInBall, as the code does, and goes on with a lighter challenge where they run out ([bounds in Lean](../lean/BOUNDS.md#s3)). [Its hedged bounds](../lean/ties/Refine/Glaze/Statement/Hedged.lean) assume own keys that are drawn apart from the deal and stay secret, and a host that refuses a request which the party has already taken with the same bytes in the same step, also if the signer refused it then. At Prove this host refuses an attempt that comes again once the prover has run on it. [Its cap on the loop](../lean/JointTest/Statement/Core.lean) is one factor for each attempt, at $`1/1025`$ per round, and does not involve the share of admissible challenges.
- *Table 1* is supported, for the two rows of the engine, the tests on keys and of the share, the parameter sets outside Lean's case and keys with a list, by reading the specification beside the crates.

## Credit

The least stream lengths in section 2 are set by Appendix C of NIST's FIPS 204, the standard from which the proof takes SampleInBall and ExpandA.
