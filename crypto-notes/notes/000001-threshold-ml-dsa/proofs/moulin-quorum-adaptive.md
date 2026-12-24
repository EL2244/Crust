# Moulin on a quorum under adaptive corruption

Below, [the static proof](moulin-quorum.md) of Moulin on a quorum is extended to adaptive corruption, where the adversary corrupts parties during the run and each corruption exposes what the running code holds. The game, the counts and the notation are those of the static proof. For the setting, see [victims chosen during the run](../ideas/across/adaptive.md).

Breaking into a machine gives an attacker whatever lies on it, namely the stored shares and each process's memory in the state the code left it in. A Lean game played on a model of the protocol exposes that model's memory instead, and gives no guarantee that the actual bytes hold nothing beyond it. Our game executes the program itself, or [its binaries](machine-code.md). Corrupting a party exposes its secret, every share it has ever stored, and the stores of all of its processes, including clones. A corruption can happen between any two calls, whether within key generation, a batch, an online phase or a resharing, and may affect up to $`f`$ parties in each committee.

With classical random-oracle queries, forging continues to reduce to MLWE and SelfTargetMSIS, with the same factor as in the static proof and with no need to guess the corrupt set. The small terms grow by roughly two bits. Beyond that, the proof changes in two places. The batch check has to account for the number of sets that may remain honest, a loss its fields absorb. ML-KEM comes in via a search game that allows keys and coins to be opened, and that game reduces to IND-CCA by guessing one ciphertext. All five results below are proved in Lean from its three standard axioms, at ML-DSA-65 and ML-DSA-87.

The claim is transferred to code through a *replay* step. Since the adversary provided every run's coins and observed every call, each party's state is determined by its secret together with a public transcript. When a party is corrupted, the reduction reads just the secret from the protocol model underlying the code and then reruns the program. This replay is the step introduced by [Theorem E](resets-moulin-majority.md#adaptive-corruption), our pen-and-paper proof for majority Moulin under the sealed layer. Here it is checked against the program's bytes, and the later steps are proved in Lean on the model (section 4).

The bounds are limited in three ways. A party corrupted late is counted in every earlier session, and a single broken session terminates the claims for all keys (section 5). Quantum queries are handled only by guessing the corrupt sets. The running time of the solvers built by the reductions is not accounted for in Lean. It grows with the number of corruptions, exponentially for the reductions as written and, as we read it, linearly if computed values are kept (section 6).

| Result | What it bounds | Queries |
|-|-|-|
| Theorem 1 | forgery, also with clones counted in windows of a clock | classical |
| Proposition 2 | the search game on ML-KEM, by IND-CCA | classical |
| Theorem 3 | unsound stored shares, a found share, a pair key opened in a dispute (an option that stays off) | classical |
| Theorem 4 | more signatures than requests | classical |
| Theorem 5 | forgery, by a guess of the sets, in a narrower game | both |

## 1. The game

The family of committees and their sizes stay fixed ahead. The corrupt sets become part of the state, and may start at any sets within the bounds. One move joins those of the static game.<sup>[Lean](../machine/shared/quorum/lean/Adaptive/Corruption.lean "Threshold.Moulin.adaptive")</sup>

**Corrupt** names a party. If it is honest and its committee has fewer than $`f`$ corrupt parties, it joins them. The adversary gets its secret, its stored shares (*files* in Lean) and the stores of its processes, each with the secret part:

```lean
def World.loot (w : World σ) (p : Id) : Loot σ :=
  ⟨w.secret p, w.files.filter (·.1 = p), (w.procs.filter (·.who = p)).map (·.store)⟩
```

Otherwise the move changes nothing. A corrupted party takes no further Start, Call, Copy or Hear, since the adversary can now play it. Its stored shares and processes stay in the game as they were.

*Keys claimed late.* If no process names the party's committee yet, not even one from a refused start, its ML-KEM key is *struck* from the list. A corrupt party with no key may Claim any string of the length of a key, once, also after it has seen the honest keys. If a process names the committee, the key stays.

*The end reads the final sets.* In *signed*, *broken* and *calm*, honest means never corrupted. So a signed message has $`T - f`$ or more approvals from parties that are never corrupted. A key counts if a party reported it in key generation while it was honest, and a new party joins on a name that a party wrote while it was honest.

**Table 1.** What a corruption reveals. The *hedge* is the secret key under which a party hashes the coins that it is given.

| What a machine holds | In the game |
|-|-|
| the secret vector of the ML-KEM key, its seed $`z`$ for rejections, the hedge | revealed |
| each share ever stored, with its pair keys | revealed |
| the store of each process and clone, as the last call left it | revealed |
| the 128 first bytes of Make, which add ML-KEM's seed $`d`$ | revealed only in one form of Theorem 1 |
| earlier stores, and values in the middle of a call other than Make | the adversary computes them by running the code on secret and transcript, at under $`2^{31}`$ queries a call<sup>sketch</sup> |
| stack, workspace and registers | not revealed; a whole call of a binary wipes stack, workspace and the free registers that its code names, the caller clears the rest, and [the join to this game](machine-code.md#7-joins-on-paper) is on paper |
| the state of the random source; link keys, approvals and records of the calling program | outside the game (section 7) |

Using the vocabulary of [the tools](adaptive-tools.md#1-the-game), the leakage consists of the *memory* of every process, plus the *disk* and every *backup*. Because the first bytes let the adversary compute the entire *history*, that form needs no erasure on the program's part.<sup>sketch</sup> For the remaining results, $`d`$ must be erased. In plays without a broken session, we read the notion as implying UF-1, counted at approval, for approvals inside a single committee. That is, for a signed message, $`T`$ parties of $`A`$ either approved it or are corrupt at the end.

**ML-KEM under openings.** A decapsulation key may be revealed after ciphertexts to it have served, so the proof cannot swap their keys for uniform ones. It keeps the true keys, and asks only that nobody finds one. [The game](../machine/shared/quorum/lean/Model/AK/KemA.lean "E2E.AK.kemO") has $`k`$ key pairs, whose public keys are free to read, up to $`r`$ honest ciphertexts to each, and four calls.

- *Enc* makes a ciphertext from uniform coins and returns it without its key. The ciphertext is *closed*. To an opened key pair it comes with key and coins, and is not closed.
- *Dec* decapsulates any string that is not a closed ciphertext to this key pair.
- *Open* returns a decapsulation key, with coins and keys of the closed ciphertexts to it and of those that the call names. These are closed no more.
- *Test* takes a ciphertext and a key. It wins, and says so, if the ciphertext is closed and the key is its key.

A test also wins if Enc later makes this pair as a closed ciphertext, and so does an honest ciphertext that fails to decapsulate. Let $`\varepsilon_{\rm open}`$ be the chance of a win. But for these two cases, this is [the find game](adaptive-quantum-kem.md#5-what-the-count-of-cells-can-be) with classical tests.

## 2. The theorems

Assumptions, counts and caps are those of [the static proof](moulin-quorum.md#2-assumptions-and-counts): $`q_H \le 2^{252}`$ hash queries and $`n \le 2^{59}`$ other moves, $`\varepsilon`$ for the two lattice advantages together, $`\gamma`$ for the largest chance of one ciphertext (A4), and the terms $`L`$, $`\beta`$, $`\sigma`$ and $`\alpha`$. Each move Corrupt counts in $`n`$, and up to Theorem 4 $`\varepsilon_{\rm open}`$ takes the place of A3.

Two counts are new, and both serve the batch check. At most $`u`$ calls deliver a reply to round 1 of a key run or batch, counted party by party, refused ones too. And $`\nu`$ bounds the sets that may yet be corrupted: $`\nu \ge \sum_{j \le f - c_0} \binom{N}{j}`$ for each committee of the family, used or not, with $`c_0`$ parties corrupt at the start. The value $`\nu = 2^{127}`$ serves all sizes.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Work.lean "Threshold.Moulin.sets_le")</sup>

Let $`\hat{q} = q_H + 2^{34}(n + 1)`$ add the queries of parties and simulator. The term $`\chi`$ pays for false values that pass a check (section 3), and $`\delta_A`$ for the other events under $`\delta`$.

```math
\chi = u\,(\nu + 2^{110})\,2^{-384}, \qquad
\delta_A = 2^{-278} + 17\hat{q}\,2^{-259} + 85\hat{q}^2 2^{-512} + \bigl(kr(kr + 2^{10} n) + \hat{q}^2 2^{-253}\bigr)\gamma .
```

**Theorem 1 (forgery).** The adversary wins with chance at most

```math
B = 1.05\,\bigl(g\,(L\varepsilon + \beta + \sigma) + \chi + \varepsilon_{\rm open} + \delta_A\bigr),
```

with $`L = 1.53`$, $`\beta = 2^{-195}`$ and ML-KEM-768 at ML-DSA-65, and $`L = 1.36`$, $`\beta = 2^{-259}`$ and ML-KEM-1024 at ML-DSA-87, for solvers that the Lean statement names. The solver of SelfTargetMSIS makes at most $`\hat{q}`$ queries to $`H`$. The adversary against ML-KEM makes at most $`\hat{q}`$ tests and $`2^9 n`$ calls of Enc, Dec and Open.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Stmt.lean "Threshold.Moulin.Adaptive.secure")</sup> The same bound holds in four further forms, three of them as in the static proof.

- (a) *With [the clock](moulin-quorum.md#the-clock).* A forgery counts if the play is calm or no session is broken. A party that is ever corrupted counts in each window.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Stmt.lean "Threshold.Moulin.Adaptive.secureT")</sup>
- (b) *With the first bytes.* Corrupt also returns the 128 bytes of Make, and Open the seed $`(d, z)`$ of the key pair, with or without the clock.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Seed.lean "Threshold.Moulin.Adaptive.secureS, secureTS")</sup>
- (c) *With key generations [counted by run](moulin-quorum.md#fewer-guesses-and-one-oracle).* If $`1 \le g_0 \le N - f`$ for each committee, used or not, $`\lfloor g/g_0 \rfloor`$ stands for $`g`$, with or without the clock, for other solvers and not together with (b).<sup>[Lean](../machine/shared/quorum/lean/ByRun/Stmt.lean "Threshold.Moulin.Few.secure, secureT")</sup>
- (d) *On one oracle.* All these forms hold on SelfTargetMSIS with one oracle onto the challenges, with either classical term of Theorem 5 there and its count of queries, at this $`\hat{q}`$.<sup>[Lean](../machine/quorum-65/lean/OneOracleAdaptive/Stmt.lean "Threshold.Moulin.OneOracle.secureA, secureTA, secureS, secureTS"), [Lean](../machine/shared/quorum/lean/OneOracleAdaptive/FewStmt.lean "Threshold.Moulin.OneOracle.secureG, secureTG")</sup>

*In one term.* Let $`\hat{q} \le 2^{252}`$, $`u \le n`$, $`k + r \le n`$, $`kr \le 2^{24}`$, $`kr\gamma \le 2^{-232}`$ and $`\gamma \le 2^{-253}`$. With no clock, the chance is at most $`1.05(gL\varepsilon + \varepsilon_{\rm open}) + \hat{q}(2^{-252} + g\,2^{-259})`$, plus $`g\,2^{-194}`$ at ML-DSA-65, for all sizes of committees.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Priced.lean "Threshold.Moulin.Adaptive.priced")</sup>

With no move Corrupt the game is the static one.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Controls.lean)</sup> So Theorem 1, form (a) on coins of period 0, form (b) without the clock and the first two claims of Theorem 3 bound each static play, at $`u = n`$ and $`\nu = 2^{128}`$, and the classical form of Theorem 5 without the clock bounds each one that starts no new party of a resharing.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Contains.lean "Threshold.Moulin.Contains.secureA_case, secureTA_still, sureA_case, hiddenA_case"), [Lean](../machine/quorum-65/lean/Adaptive/ContainsMore.lean "Threshold.Moulin.Contains.secureS_case, guess_case")</sup> The static theorem has smaller terms and a different game for ML-KEM, and remains alongside this one.

**Proposition 2 (to IND-CCA).** Let decapsulation fail with chance at most $`\delta_{\rm K}`$, and let A4 hold. For an adversary with $`x`$ calls of Enc, Dec and Open and $`y`$ tests, $`\varepsilon_{\rm open}`$ is at most a sum of $`kr`$ advantages against IND-CCA, each with one key, one challenge and at most $`x`$ decapsulations, plus $`kr(\delta_{\rm K} + 2x\gamma + y\,2^{-256})`$. This also holds if Open returns the seed.<sup>[Lean](../machine/shared/quorum/lean/Adaptive/Cca.lean "Threshold.Moulin.Adaptive.opened"), [Lean](../machine/shared/quorum/lean/Adaptive/SeedCca.lean "Threshold.Moulin.Adaptive.openedS")</sup>

The adversary of Theorem 1 meets these premises with $`x = 2^9 n`$ and $`y = \hat{q}`$, so the theorem ends at IND-CCA, for the program and for the binaries.<sup>[Lean](../machine/quorum-65/lean/Adaptive/CcaEnd.lean "Threshold.Moulin.Adaptive.secureCca, secureOnCca")</sup> One lemma makes this step for each bound of Theorems 1, 3 and 4 that holds $`\varepsilon_{\rm open}`$,<sup>[Lean](../machine/shared/quorum/lean/Adaptive/CcaJoin.lean "Threshold.Moulin.Below.cca")</sup> except in form (b) and in the form in one term, where the join is made by hand. Beyond $`2^{55}`$ moves, $`x`$ exceeds $`2^{64}`$ decapsulations. The factor $`kr`$ comes from [Lemma N0](adaptive-tools.md#5-keys-that-are-hidden-until-a-holder-falls), a guess of one key and one ciphertext. Theorem E pays the number of pairs instead, on IND-CCA with many challenges.

On the tests the factor $`kr`$ is not needed. Let the adversary for one ciphertext answer each test with no win. It stops with *uniform* when its key pair or challenge is opened, or when the challenge has the string of an earlier Enc or Dec. It says *real* only on a test that names both the challenge and its key, and counts an earlier test once Enc has handed the challenge out. A repeated string has chance at most $`x\gamma`$. Up to its stop, each such adversary shows the view of one common game, whichever ciphertext it plants and whether the key is real or uniform. A test counts only for the first ciphertext that was made with its string, so uniform keys are met with chance at most $`y\,2^{-256}`$ over all $`kr`$ adversaries. The terms beside the advantages become $`kr(\delta_{\rm K} + x\gamma) + y\,2^{-256}`$.<sup>proof</sup> Priced by a search for the 32-byte message, at $`y\,2^{-256}`$ each for $`y`$ tries, the $`kr`$ advantages still add up to the term that falls, here as in the static hybrid.

**Theorem 3 (keys, shares, disputes).** In the game with no clock, [the claims of section 4 there](moulin-quorum.md#4-keys-shares-and-disputes) hold for the stored shares and last calls of parties that are never corrupted. Reports and names from before a corruption count. The claims fail with at most these chances.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Side.lean "Threshold.Moulin.Adaptive.sure, hidden, heard, aligned, locked, parted")</sup>

- Stored shares are consistent: $`1.05(g\alpha + \chi + \varepsilon_{\rm open} + \delta_A)`$.
- No whole share of $`\mathbf{s}_1`$ is found: $`B + 1.05(g\alpha + \chi)`$, also [on one oracle](../machine/quorum-65/lean/OneOracleAdaptive/Stmt.lean "Threshold.Moulin.OneOracle.hiddenA").
- No dispute opens a pair key against an honest accuser: $`1.05(\varepsilon_{\rm open} + \delta_A)`$, taken at $`n + 2`$ moves.
- Shares that are sent have degree $`f`$: $`1.05(\chi + \varepsilon_{\rm open} + \delta_A)`$, taken at $`n + 128`$ moves, for each of the three claims. The one on verdicts past place 0 adds $`\hat{q}^2 2^{-512}`$ in the bracket.

### A count of signatures

Theorem 1 lets approvals pool, and says nothing once a message is signed. A finer claim counts requests. A *request* is the input that starts an online phase, with its named set, approvers and nonces, in one session of a batch under one key. It is *bound* to $`M'`$ if, in a set of $`n_{\rm q}`$ or more of its holders with $`T`$ or more in $`A`$, all that are never corrupted have answered it on $`M'`$, those in $`A`$ as approvers.

Two signatures from one request, or with one $`\tilde{c}`$, lead to MSIS, in one of two forms. For uniform $`(\mathbf{A}, \mathbf{t})`$, find $`(\mathbf{z}, c) \ne 0`$ and $`\mathbf{e}`$ with $`\mathbf{A}\mathbf{z} - c\mathbf{t} + \mathbf{e} = 0`$ and coefficients within the bounds below. The wide form serves part (b), where challenges may differ, and the other part (c). Terms with the exponents $`a_1`$ and $`a_2`$ pay for equal challenges and for a collision on $`\tilde{c}`$.<sup>[Lean](../machine/quorum-65/lean/Model/PM/Sis.lean "E2E.succSIS")</sup>

| | $`\varepsilon_{\rm wide}`$: $`\mathbf{z}`$, $`c`$, $`\mathbf{e}`$ | $`\varepsilon_{\rm std}`$: $`\mathbf{z}`$, $`c`$, $`\mathbf{e}`$ | $`a_1`$ | $`a_2`$ |
|-|-|-|-|-|
| ML-DSA-65 | 1,048,184; 2; 1,973,251 | 1,048,182; 0; 1,047,552 | 209 | 384 |
| ML-DSA-87 | 1,048,336; 2; 2,063,363 | 1,048,334; 0; 1,047,552 | 242 | 512 |

**Theorem 4 (counts).** Read *valid* as in the static win, and let $`B`$ be the bound of Theorem 1. The adversary sets the flag or, with no session broken, outputs a key that counts, a message $`M'`$ and
- (a) a valid signature, while no request under this key is bound to $`M'`$, with chance at most $`B`$;
- (b) at most $`n + 1`$ distinct valid signatures, more than such requests are bound to $`M'`$, with chance at most $`B + 1.05\,g\,(L\varepsilon_{\rm wide} + n\,2^{-a_1})`$;
- (c) two distinct valid signatures with one $`\tilde{c}`$, with chance at most $`1.05(g(\varepsilon_{\rm std} + \hat{q}^2 2^{-a_2} + \sigma) + \chi + \varepsilon_{\rm open} + \delta_A)`$.

Each part has solvers of its own. All hold with the clock, and (a) and (b) on one oracle.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Many.lean "Threshold.Moulin.Adaptive.bound, strong, single"), [Lean](../machine/shared/quorum/lean/Adaptive/ManyT.lean "Threshold.Moulin.Adaptive.strongT"), [Lean](../machine/quorum-65/lean/OneOracleAdaptive/Stmt.lean "Threshold.Moulin.OneOracle.boundA, strongA, strongTA")</sup>

Part (a) is stronger than Theorem 1, since answers no longer pool across requests,<sup>[Lean](../machine/quorum-65/lean/Adaptive/ManyTest.lean "secure_le_bound")</sup> and by our reading it implies UF-session in the variant *begun*, which counts answers. The caller's approval names no request, so approvals still pool unless each is spent on one. The instance in (c) lies within the one under ML-DSA's own strong unforgeability. The instance in (b) has $`\mathbf{t}`$ as a further column and a bound on $`\mathbf{e}`$ near $`q/4`$, about twice that in (c). This puts it on rung 3. [The margins](../security/margins.md#instances) give no price for it, so part (b) has no stated level on a quorum.

Part (b) is not strong unforgeability. It counts answered requests, and is weaker than [the count of releases](moulin-strong.md) for majority Moulin, which also assumes less, since it ends at ML-DSA's own instance of MSIS. A bound request excuses any one signature, even if it ended with none. Where the caller lets one approval serve repeats of a message, the coordinator sets the count. Since $`A`$ is part of a request, one approval at each party can bind up to $`\lfloor (N - f)/(T - f) \rfloor`$ requests in a committee: one at 17 of 25 with $`f = 8`$, and two at 3 of 5 with $`f = 1`$. Parties whose clones spend an approval again add to $`f`$ in this formula. Eight of them raise the first count to nine, and the formula gives no bound once they and $`f`$ add up to $`T`$. Each committee that holds the key counts anew.<sup>[computed](../code/calc/moulin/quorum-adaptive-terms.py)</sup>

### Quantum queries, by a guess

The results so far program oracles at each corruption, for classical queries. For quantum ones we have the guess, part 3 of [Lemma G](adaptive-tools.md#3-guessing-the-set), on the program and in a narrower game. A key counts only on the report of a party that is never corrupted. And a new party joins only if more than $`f`$ parties of the old committee are corrupt or have stored a share of the sharing that it names, which the program does not test and [duty D2](../specs/moulin-quorum.md#12-duties) asks of operators. A *choice* names one corrupt set within the bound for each committee.

**Theorem 5 (the guess).** Fix a list of choices, and let $`q_H + 2^{31}n \le 2^{252}`$, where $`n`$ leaves out the moves Corrupt. The adversary sets the flag, or forges in a play whose final sets are a choice of the list, with chance at most the sum over the list of the static bounds, on A3, each at $`q_H + 2^{31}n`$ queries and for solvers of its own. This holds for classical and for quantum queries, with at most $`q_H`$ calls of the solvers in superposition, with or without the clock. It also holds on one oracle, with the terms and counts of that form.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Guess.lean "Threshold.Moulin.Guess.secure, secureT, secureQ, secureTQ"), [Lean](../machine/shared/quorum/lean/OneOracleAdaptive/GuessStmt.lean "Threshold.Moulin.OneOracle.picked, pickedT, pickedQ, pickedTQ")</sup>

If the moves Corrupt name only parties of $`j`$ committees that are listed ahead, old ones included, a list of at most $`\nu^j`$ choices covers all plays, with $`\nu`$ the count of sets above. If the corrupt sets, those of the start too, stay inside one choice that is fixed ahead, one term serves, with all its parties read as corrupt.<sup>[Lean](../machine/shared/quorum/lean/Adaptive/GuessAll.lean "free_ok, families_len, within_ok, among_ok")</sup>

**On binaries.** Theorems 1 and 3 to 5 hold in all forms, with the same bounds, for the binaries on x86-64 and AArch64. They take [the premises on processors and callers](machine-code.md#8-assumed-trusted-and-owed-by-the-caller).<sup>[Lean](../machine/shared/quorum/lean/AdaptiveBinary/Stmt.lean "Threshold.Moulin.Adaptive.secureOn, secureOnT")</sup> A call that never ends is a fault, and the adversary wins. All but the form in one term also hold for [each program that plays the binaries](machine-code.md#6-runs-without-a-count-of-steps).<sup>[Lean](../machine/shared/quorum/lean/Steps/Check.lean "Threshold.Moulin.Free.secureA, secureS, secureG, sureA, hiddenA, heardA, boundA, strongA, singleA, picked")</sup> [Two](../machine/quorum-65/lean/Adaptive/Check.lean) [files](../machine/quorum-65/lean/OneOracle/Check.lean) list the theorems with their axioms. Theorem 1 with form (a) also holds [on the sponge](sponge.md#4-the-theorem), with further terms, a lower cap on queries and another form of the assumption on ML-KEM, again down to IND-CCA.<sup>[Lean](../machine/quorum-65/lean/SpongeEnd/ToCca.lean "Threshold.Moulin.Perm.secureCA, secureCT")</sup>

## 3. What the terms come to

With the counts of Table 2, adaptive corruption loses at most about two bits in the small terms. The IND-CCA step loses between 16 and 19 more bits with the terms of Proposition 2. With the finer count of tests in section 2 its column reads $`-181`$, $`-162`$, $`-127`$ and $`-127`$, and it loses less than one bit, like the static hybrid.<sup>[computed](../code/calc/terms/moulin_quorum.py)</sup>

**Table 2.** $`\log_2`$, rounded up, of the terms besides the advantages and $`\delta_{\rm K}`$, at $`k = r = g = 2^{10}`$, $`\gamma = 2^{-255}`$, $`u = n`$ and $`\nu = 2^{127}`$. Where a cell has two values, they are for ML-DSA-65 and ML-DSA-87.<sup>[computed](../code/calc/moulin/quorum-adaptive-terms.py)</sup> Lean checks the column for Theorem 1 and the column for IND-CCA against the terms of their statements.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Table.lean "Threshold.Moulin.Control.table, terms_of, added_of")</sup>

| $`q_H`$, $`n`$ | static forgery | Theorem 1 | its term $`1.05\chi`$ | term added for IND-CCA | term added in 4(b) | all of 4(c) |
|-|-|-|-|-|-|-|
| $`2^{64}`$, $`2^{40}`$ | $`-182`$ | $`-180`$ | $`-216`$ | $`-161`$ | $`-158`$; $`-191`$ | $`-180`$ |
| $`2^{64}`$, $`2^{59}`$ | $`-159`$ | $`-158`$ | $`-197`$ | $`-142`$ | $`-139`$; $`-172`$ | $`-158`$ |
| $`2^{128}`$, $`2^{40}`$ | $`-127`$ | $`-126`$ | $`-216`$ | $`-107`$ | $`-158`$; $`-191`$ | $`-117`$; $`-126`$ |
| $`2^{128}`$, $`2^{59}`$ | $`-123`$ | $`-123`$ | $`-197`$ | $`-107`$ | $`-139`$; $`-172`$ | $`-117`$; $`-123`$ |

Searches on the challenge and on ML-KEM's 32-byte secrets lie inside the advantages. SelfTargetMSIS is taken at $`\hat{q}`$ queries, which is $`2^{74}`$ and $`2^{93}`$ in the first two rows, and no price at this count is below that of [a search among the challenges](../security/margins.md#conventions), $`\hat{q}\,2^{-225.3}`$, or $`\hat{q}\,2^{-257}`$ at ML-DSA-87. With the factor $`1.05\,gL`$ this is $`2^{-140.7}`$, $`2^{-121.7}`$ and, in the last two rows, $`2^{-86.7}`$ at ML-DSA-65, and $`2^{-172.5}`$, $`2^{-153.5}`$ and $`2^{-118.5}`$ at ML-DSA-87, above the terms of Theorem 1 in each row. At this price $`B`$ passes 1 from about $`\hat{q} = 2^{215}`$ and $`2^{247}`$ on, under the cap on queries. At ML-DSA-65 the terms of 4(c) do so from $`2^{187}`$ on.<sup>[computed](../code/calc/terms/moulin_quorum.py)</sup> Failures of decapsulation lie inside $`\varepsilon_{\rm open}`$, and Proposition 2 counts them as $`kr\,\delta_{\rm K}`$. At the rates of [FIPS 203](../references.md#fips203) (Table 1), $`2^{-164.8}`$ and $`2^{-174.8}`$, the term $`1.05\,kr\,\delta_{\rm K}`$ is $`2^{-144.7}`$ at ML-DSA-65 and $`2^{-154.7}`$ at ML-DSA-87, above the terms of Theorem 1 in the first two rows.<sup>[computed](../code/calc/moulin/sponge-terms.py)</sup>

**The check.** The term $`\chi`$ pays for [the choice of survivors](../ideas/across/adaptive.md#choosing-the-honest-parties-in-a-batched-product-check): the adversary sees shares of the check's coin, and then picks who stays honest. For a fixed set a key generation or batch passes on false values with chance at most $`2^{-384}`$, in fields of degree 12 over the prime $`P`$ of the shares and 32 over $`q`$. The count $`\nu`$ is a maximum over committees and no product. The summand $`2^{110}`$ stands for resharings, where both committees offer a choice, by a loose count of $`2^{256}`$ pairs of sets at $`2^{-530}`$ each, in fields of degree 16 and 32.

**Table 3.** The price of the choice in $`\log_2`$, with nobody corrupt at the start. Theorem 1 pays it on the check alone. The guess of Theorem 5 pays it on all terms, the advantages too: the last two columns sum its small terms over all choices, on one committee and on two, in the first row of Table 2.<sup>[computed](../code/calc/moulin/quorum-adaptive-terms.py)</sup>

| $`N`$, $`f`$ | $`\nu`$ | $`1.05\chi`$ for one call | for $`2^{59}`$ calls | the guess, classical | the guess, quantum |
|-|-|-|-|-|-|
| 5, 1 | 2.6 | $`-273`$ | $`-214`$ | $`-179`$, $`-177`$ | $`-100`$, $`-97`$ |
| 25, 8 | 20.8 | $`-273`$ | $`-214`$ | $`-161`$, $`-140`$ | $`-82`$, $`-61`$ |
| 100, 33 | 88.8 | $`-273`$ | $`-214`$ | $`-93`$, $`-4`$ | $`-14`$, trivial |
| 128, 42 | 114.0 | $`-269`$ | $`-210`$ | $`-68`$, trivial | trivial |

At the other counts of the first row of Table 2, the quantum column reaches 1 at about $`2^{113}`$ hash queries on one committee of 25 with $`f = 8`$, $`2^{103}`$ on two and $`2^{82}`$ on four, and at $`2^{79}`$ on one of 100 with $`f = 33`$. At $`n = 2^{59}`$ the first two become $`2^{111}`$ and $`2^{101}`$, and the last two pass 1 at any count of queries. At ML-DSA-65 the search among challenges, [priced as in the static proof](moulin-quorum.md#8-concrete-bounds), ends these four ranges sooner, at $`2^{96}`$, $`2^{86}`$, $`2^{65}`$ and $`2^{62}`$, the last below the $`q_H`$ of the table.<sup>[computed](../code/calc/terms/moulin_quorum.py)</sup>

A check that tests the fit of shares last does lose a factor of about $`\binom{2f + 1}{f}`$, as [the attack on majority Moulin's check](../security/adaptive-attacks-majority.md#2-choice-of-the-batch-check-coin-by-the-surviving-honest-set) shows. The same play fits a batch of $`2f + 1`$ parties here if $`T \le 2f + 1`$.<sup>sketch</sup> The factor is $`2^{63.6}`$ at $`f = 33`$, where $`\nu`$ is $`2^{88.8}`$ among 100.<sup>[computed](../code/calc/moulin/quorum-adaptive-terms.py)</sup> In [a toy](../machine/quorum-65/moulin/tests/adaptive/coin.py) over 10,007 values with $`f = 3`$, a spoiled coin hits a root in 23 of 40,000 runs for a fixed set, and in 849 for the best of 35 sets.<sup>[measured](../machine/quorum-65/moulin/tests/adaptive/expected.txt)</sup> Larger fields cost bytes and work. The other repair given there, a test of fit that comes first, leaves a factor $`f + 1`$. It costs an unpacked batch no round and a packed batch, the kind used here, two. The coordinator sets the count $`u`$ of calls and no party keeps it, but even at $`u = n`$ the term $`1.05\chi`$ stays under $`\hat{q}\,2^{-290}`$.

## 4. The proof

No step sums an error over final corrupt sets, since such sums multiply over committees. The one union over sets stands inside a single run. Let $`C`$ be the parties of one committee that are corrupt so far, and $`\ell_C`$ the polynomial of degree $`\lvert C \rvert`$ that is 1 at 0 and vanishes on $`C`$. For $`i \notin C`$ and $`\lvert C \rvert \lt f`$, the difference $`\ell_C - \ell_{C \cup i}`$ has degree at most $`f`$ and vanishes at 0 and on $`C`$. Adding a multiple of it to a sharing changes the share of $`i`$ and keeps the secret and all corrupt shares.

| Step | From, to | Loss |
|-|-|-|
| [1](../machine/quorum-65/lean/Adaptive/JTop.lean "join_le") | code to the model, with a replay at each corruption | the factor 1.05 and terms in $`\delta_A`$; $`2^{31}n`$ more queries |
| [2](../machine/shared/quorum/lean/Model/AK/Stmt.lean) | keys to symbols, which get a value at a corruption | $`\varepsilon_{\rm open}`$ and terms in $`\delta_A`$ |
| [3](../machine/shared/quorum/lean/Model/AX/Stmt.lean) | to ideal tags, streams and encryption | terms in $`\delta_A`$ |
| [4](../machine/shared/quorum/lean/Model/AR/Main.lean "hopRefA") | the sealed layer to ideal channels; [shares serve in order](../machine/shared/quorum/lean/Model/AL/Main.lean "hopAA") | about $`2^{32}n`$ more queries |
| [5](../machine/shared/quorum/lean/Model/AM/Now.lean "hopE1") | runs stop if the check passes on false values | $`\chi`$ |
| [6](../machine/shared/quorum/lean/Model/AM/Top.lean "hopE2") | fresh sharings at the commit point; runs are patched at a corruption | none |
| [7](../machine/shared/quorum/lean/Model/AL/Stmt.lean "StmtSum") | a guess of the key generation; [an ideal dealer](../machine/shared/quorum/lean/Model/AB/Main.lean "hopBA") holds its sharings | the factor $`g`$ |
| [8](../machine/shared/quorum/lean/Model/AW/Stmt.lean "StmtW") | strings that stay closed are uniform, and [programmed late](../machine/quorum-65/lean/Model/AW/Eta.lean) | terms in $`\sigma`$ |
| [9](../machine/shared/quorum/lean/Model/AW/Stmt.lean "StmtW") | [stand-ins](../machine/quorum-65/lean/Model/AW/Share.lean) for hidden values | none |
| 10 | late coins, ideal signer, MLWE and SelfTargetMSIS, as in the static proof | the rest |

**Table 4.** The steps for Theorem 1. More queries means more than in the static proof. [One theorem](../machine/quorum-65/lean/Adaptive/Model.lean "bounds_of") chains steps 2 to 10.

**Step 1: run the code again.** Take a party with one process, which was started on coins from the adversary, took two calls, was cloned, and took a different third call in each copy. Its two stores are fixed by its secret, these inputs and the oracles. So [the reduction](../machine/shared/quorum/lean/Adaptive/JDef.lean) keeps a list of what each party did: starts with their coins, calls and clones. Until the party is corrupted, it plays the party as in the static proof, with replies from the model and leakage from public values. At the corruption it asks the model for the decapsulation key and the hedge alone, forms the secret, and runs the list on the program, with its hash calls sent to the model's oracles. The run writes the stored shares on its way, and later starts read them. What comes out equals the true shares and stores, byte for byte.<sup>[Lean](../machine/shared/quorum/lean/Adaptive/JCorruption.lean "followsF")</sup>

The static refinement still ties stores to the model's state. But no proof has to show that a store holds nothing more, or that an erased value has left it. The burden moves to the oracles: under the keys that have just been revealed, they must now answer so that each string that the party sent is the true one. The later steps see to this.

**Steps 2 and 3: symbols.** Ciphertexts and their keys stay real, so a decapsulation key and coins can be revealed. A pair key is the sum of two oracle values, each under the key of one ciphertext. While one of the two is closed, honest code calls the oracle under a [symbol](adaptive-tools.md#5-keys-that-are-hidden-until-a-holder-falls) for the pair key, and a query under the encapsulated key is a test that wins. When both are open, the symbol gets the sum as its value, which is uniform and, but for a term in $`\hat{q}^2 2^{-512}`$, unread. It stays in use: later queries under this value are answered under the symbol. The hedge and the secrets derived from it get fresh values at the corruption, and the coins of the party's ciphertexts are programmed under them. A pair key that rests on no closed ciphertext, as toward a claimed key, has a value from the start, and no run has read a key that is struck. Step 3 is then the static step on fresh keys. Queries under symbols count there as calls of parties, which gives the other terms in $`\hat{q}^2`$.

**Step 4: sealed messages.** A sealed message waits until the tags on its view have left. When $`i`$ is corrupted, the simulator gets all streams and stored shares of $`i`$ from the game over ideal channels, and computes the waiting messages of $`i`$ and of its clones. Then the symbols get values. Each tag under such a key counts as sent, and a message of another party that this tag opens is first taken from the ideal game, for the new set. If a second transcript opens, the session is broken at $`C`$, and so at the final set. A share of a late coin from outside $`C`$ opens only on a request for a signed message, and no dispute opens a key that has no value. Over ideal channels, honest parties then use their shares only in the order of the protocol, and each kit once.

**Steps 5 and 6: patches.** A run whose corruptions lie in a set $`C'`$ is a static run for $`C'`$ ([Lemma R](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free)), so step 5 is a union over the set at which the first party passes the commit point. In a resharing each pass counts, over pairs of sets. At the first pass the ideal run draws fresh pair values, and replaces its own output sharings $`a`$ by *final sharings* of fresh secrets $`x`$ that keep the corrupt shares,

```math
O = a + (x - a(0))\,\ell_C + \xi ,
```

with a uniform $`\xi`$ of degree at most $`f`$ that vanishes at 0 and on $`C`$. When $`i`$ is corrupted later, the run is *patched*: its hidden coins change as in [Lemma 1 of the adaptive proof](adaptive-moulin-majority.md#33-four-lemmas), so that all that was sent stays, and $`a`$ changes by a multiple of $`\ell_C - \ell_{C \cup i}`$ until it meets $`O`$ at $`i`$. If $`i`$ holds a hidden dither, or the wide noise of key generation, it first swaps these draws with another honest party, as in Lemma 4 there.

Why is this exact? The static proof maps coins of the real run injectively to coins of the ideal run with equal answers. A sequence of calls and answers fixes the corruptions ([Lemma V](adaptive-tools.md#2-partition-exact-and-ratio-steps-are-free)). Extend them to $`f`$ points, apply the map for this set, made to keep the values there, and undo the patches one by one. A resharing keeps the secret, and runs on the polynomial of least degree through $`(0, 0)`$ and the shares of $`C`$. Its old side is patched from the second reply on.

**Steps 7 to 9: what stays closed.** The final sharings $`O`$ never change, so each share that was ever sent is a true one. An ideal dealer holds all sharings of the guessed key and gives each share that is sent, and the simulator reads $`O`$ only at corrupt parties. In step 8 it draws all key polynomials itself, and answers $`H`$ on the inputs under accept and reject keys, which no later step reads. A part or an encrypted response that does not open is a uniform string. When its owner is corrupted, $`H`$ is set so that the string decrypts to the true text. A key has ten values modulo $`P`$, and a shift along $`\ell_C`$ moves it and keeps the view, so each query, test or new string meets a given hidden key with chance at most $`P^{-10}`$.

Step 9 takes the secrets out of the shares that a corruption reveals. Let $`h`$ be the part of the secrets $`x`$ that the simulator does not know, and $`h'`$ a *stand-in* that agrees with it on each opened linear form. It is $`(0, \mathbf{t})`$ for the key modulo $`q`$, with masks to match in the checks of key generation. For a nonce modulo $`q`$ it is $`(\mathbf{z}, \mathbf{w} - \mathbf{A}\mathbf{z})`$ after a release and $`(0, \mathbf{w})`$ otherwise. It keeps opened coins and test values, sets one admitted cell at the released challenge, and is 0 elsewhere. With $`\xi`$ the random part of $`O`$, write

```math
h\,\ell_C + \xi = h\,\ell_{C \cup i} + h'(\ell_C - \ell_{C \cup i}) + \xi' .
```

The map from $`\xi`$ to $`\xi'`$ keeps the distribution. It keeps all earlier answers, since $`h - h'`$ vanishes on each opened form, and the share of $`i`$ now reads $`h'`$ only. This needs one response for each nonce and one use of each kit, which steps 4 and 8 give. Step 10 reads no corrupt set and is that of the static proof. $`\square`$

For the other results, the proofs depart from that of Theorem 1 in the following ways.

- *First bytes.* Steps 2 to 10 hold for each KEM whose shared keys and coins have 32 bytes. Take the seed as the secret key, and redo step 1.
- *To IND-CCA.* Plant the challenge at a guessed key and ciphertext, and say *real* when a test names its key.
- *A found share.* Outside a failure of consistency, the reduction corrupts further points for itself until it knows $`f`$, interpolates the key and signs.
- *The guess.* The reduction runs the parties of its choice on the code, claims their keys just before another party's process names their committee, stops at any other corruption, and calls the static theorem.

*Counts of signatures.* Steps 1 to 9 hold with requests counted, and step 10 gives part (a). For more signatures than requests, $`H`$ is programmed only on the 32 inputs among which the accepted nonce picks its challenges, one list for each request, and MLWE makes $`\mathbf{t}`$ uniform. A signature at another input solves SelfTargetMSIS. Otherwise two signatures lie in one list. At one input they differ in $`\mathbf{z}`$. At two inputs, with steering offsets $`\mathbf{o}`$ and $`\mathbf{o}'`$, the relation $`\mathbf{A}(\mathbf{z} - \mathbf{z}' - \mathbf{o} + \mathbf{o}') - (c - c')\mathbf{t} + \mathbf{e} = 0`$ holds for a short $`\mathbf{e}`$ and is a solution if $`c \ne c'`$, and equal challenges cost $`n\,2^{-a_1}`$. For two signatures with one $`\tilde{c}`$ the solver draws the key itself, and the two differ in $`\mathbf{z}`$ or two inputs collide under $`H`$.

## 5. Corruption counts backwards

A party corrupted late is counted in every earlier session and window. It can break a session, which ends every claim for every key of the family, since on paper [such a play is also not calm](moulin-quorum.md#the-clock), up to a guessed nonce. This reading is unavoidable, [as it is for majority Moulin](resets-moulin-majority.md#the-budget-is-tight). Consider an attack that clones all but $`f`$ parties of a run and has the clones answer one modified reply. Their messages remain closed because the other parties send no tag on that view. If the attacker later corrupts those other parties, at any time, their pairwise keys supply the missing tags, and two messages under the same mask reveal the key. None of the processes has to be running by that point, which means expiry does not stop the attack.

On a ready batch fewer clones can serve, if they live until the corruptions or are started again on repeated coins. A second request on a spent nonce waits at the clones, and launches once cloned and corrupted holders fill a critical set. So $`n_\cap - f`$ clones and $`f`$ later corruptions can give the key, which is nine clones at 17 of 25 with $`n_\cap = 17`$, and one with $`n_\cap = 9`$. A committee must count on $`n_\cap - f - 1`$ cloned or reset parties at most, over the life of the family's keys or, for forgery and counts, in each window of a clock that all parties of the family keep from the first start on and that never failed. This holds also while nobody is corrupt ([duties D6 and D8](../specs/moulin-quorum.md#12-duties) say what counts). In the same way a late corruption can fill a past window, make a message signed or bind a request that has long expired.

Plays on the binaries and on the C generated from the program, in committees of up to five, show both sides of this count.<sup>[measured](../machine/quorum-65/moulin/tests/adaptive/expected.txt)</sup>

- After five corruptions in one life of a key (in key generation, in a batch, inside a phase with three clones, and on both sides of resharings), [the replay](../machine/quorum-65/moulin/tests/adaptive/honest.py) equals stores and stored shares, and signing goes on. Another hedge, another seed $`z`$ or one call less gives other stores. One more corruption in any of the three committees gives the key.
- With clones and later corruptions at the count, [four plays](../machine/quorum-65/moulin/tests/adaptive/past.py) find the key and forge under a stock verifier. With one party fewer, five plays open nothing under the tags at hand, and two get no second launch.

*Controls* in Lean test the statements. On a toy machine a corruption wins the game or turns a win into a signed message, a play wins at $`f = 2`$ that loses at $`f = 1`$, and a corruption reveals clones and can end a calm window. On a toy KEM an opening bars a win.<sup>[Lean](../machine/shared/quorum/lean/Adaptive/ControlsB.lean), [Lean](../machine/shared/quorum/lean/Adaptive/ControlsC.lean), [Lean](../machine/quorum-65/lean/Adaptive/Controls.lean)</sup> None of these plays runs the program. [The machine with a fixed key](moulin-quorum.md#7-non-vacuity-and-honest-runs) loses the game of Theorem 1 with chance 1 and the flag down, also with the clock or with the first bytes, and the same play has chance 0 if key generation reports nothing.<sup>[Lean](../machine/quorum-65/lean/Adaptive/ContainsLoses.lean "Threshold.Moulin.Contains.fixedKey_late")</sup> At 17 of 25 a list of 83 moves on empty inputs, eight of them corruptions, meets the premises other than A4 of Theorem 1, on the program and on both binaries, and of the guess.<sup>[Lean](../machine/quorum-65/lean/Adaptive/Table.lean "Threshold.Moulin.Control.within25, applies")</sup> The game, Theorem 1 with form (a) and the first form of Proposition 2 add four files of 153 lines in all to the static statement.

## 6. The work of the solvers

The statements name their solvers, and bound the queries of those for SelfTargetMSIS and ML-KEM and of the quantum solvers for MLWE. They do not [count their work](../ideas/methods/formal-methods.md#uncounted-work-in-reductions). An advantage depends only on the distribution of a solver's calls and output, so each program with this distribution has it. Evaluated literally, static and adaptive solvers alike take exponential time, since both draw whole tables, such as a matrix for each of $`2^{256}`$ seeds. Both kinds of bound therefore rest on reading the definitions as programs. The figures in this section come from [such a reading](../machine/quorum-65/REDUCTIONS.md), in which fast samplers, at distance $`2^{-274}`$ from the stated weights for a draw, add a term under $`g\,2^{-195}`$ (at ML-DSA-87, $`2^{-340}`$ and $`g\,2^{-261}`$).

*As written,* the corrupt sets and the tables of a run's streams are functions, and each corruption wraps them in a further function that calls the last one more than once. One function holds the sets of all committees. So after $`J`$ corruptions in all, a look-up takes $`2^J`$ steps or more, which is $`2^{256}`$ for 32 committees at $`f = 8`$. It takes far more where a patch reads the earlier table at many places. We give no range in which solvers that run in this way are cheap enough for the bounds to have content. The growth is recomputation. After any list of corruptions the game's family of committees equals the first one with the listed parties added,<sup>[Lean](../machine/quorum-65/lean/Adaptive/Table.lean "Threshold.Moulin.Control.corrupted_flat")</sup> which takes one look-up and one pass over the list. By our reading a patch consists of sums, interpolations and swaps that are written out, and it searches short lists only. The solvers of majority Moulin's [game with key runs](../ideas/test-hidden/moulin-majority.md#limits) have no such range as written either. Its game for batches alone has one, and without the sealed layer majority Moulin has [counted programs](adaptive-moulin-majority.md#10-what-is-checked-and-what-is-open).

*On tables* the growth is linear. This takes tables that are drawn as they are read and updated in place, records found by index, values computed once for each patch, and the batch check run as the code runs it. A run is patched once for each corruption in its committees after its first pass (on the old side of a resharing, from its second reply on), at the cost of about two honest runs of all its parties. If this happens $`j \le f`$ times, or $`f + f'`$ times in a resharing, a lattice solver takes the adversary's time, of the order of $`\hat{q}`$ look-ups, and about $`2j + 6`$ honest calls for each call of the game, amortized: four as in the static proof, one for the replay, one for waiting messages and two for each patch. That is 22 for batches at $`f = 8`$ and 258 at most, and one more on binaries. A play of $`2^{59}`$ moves then costs under $`2^{68}`$ honest calls, of up to $`2^{31}`$ queries each. Memory is of the order of time, since tables and transcripts stay until $`f`$ parties are corrupt. The adversary against ML-KEM takes about three calls for each call.<sup>[estimated](../machine/quorum-65/REDUCTIONS.md)</sup> No theorem writes out these programs.

The form on one oracle adds the work of its map to challenges, which as written searches the list of all challenges and, for a uniform injection, the list of all hash values. By our reading a ranking formula and a table that is filled as it is read take their place. The solvers of the guess are the static ones behind one more call of the code. They too need tables, and the quantum ones take [work that is quadratic](moulin-quorum.md#8-concrete-bounds) in $`\hat{q}`$.

## 7. Limits

All limits of the static proof still apply, including the cap of $`2^{59}`$ moves, and the same holds for [the duties](../specs/moulin-quorum.md#12-duties) of callers and operators. When a duty places a party among the $`f`$, treat that party as corrupted from the time the duty specifies, in most cases from Make onward, but never as one of the $`c_0`$ of section 2. Two of the duties matter more in this setting.

- **Sizes fixed in advance** (D2). The theorems do not cover committees whose sizes are picked during the play. Theorem E, by contrast, extends to [committees named late](second-committees.md#7-majority-and-helped-moulin), and also to those with [caps on ciphertexts that differ](caps-at-birth.md#4-majority-and-helped-moulin-with-the-sealed-layer), provided each is set before its key is shown.
- **No trace of the first bytes** (D1). Since no game reveals a state of the random source, any party whose 128 bytes of Make could be recovered from such a state is counted as corrupt from Make onward, whether it is read or not.

**Permanent corruption.** A corruption still counts against $`f`$ after a resharing, and a party that is read and keeps working is counted as corrupted. If any single committee, including an old or keyless one, exceeds its $`f`$, the entire family falls outside the game. The game also excludes [mobile adversaries](adaptive-mobile.md).

**Outside the game.** The game omits a corruption during a call ([a paper lemma](adaptive-tools-active.md#2-a-corruption-inside-a-step) handles one for leaks of the entire history, as in form (b), without timing), a corruption during Make, two descriptions under one number that assign a party different keys, and the calling program, which keeps secrets between calls (no theorem links its proved tests and hashes to these games). The theorems on [outcomes and names](moulin-quorum.md#6-an-outcome-and-no-false-name) cover the static case only.

## 8. Chained Moulin

The theorems on [chained Moulin](moulin-quorum.md#10-chained-moulin) are static. For forgery and consistency with classical queries, under the caps of those theorems, the argument above should extend to it with two changes.<sup>sketch</sup>

The first is where keys leave, as padded sums of products of shares. The simulator sends each term as a known part plus pads, and the first signer outside $`C`$ also carries the total less the parts of $`C`$. When $`i`$ is corrupted, its pad toward the first signer left is solved so that its terms fit its shares, as in [Lemma Z and Corollary Z1](adaptive-tools.md#6-zero-sums-show-a-sum-and-nothing-else).

The second is the batch check. Its error of $`2^{-249}`$ is paid once for each set that may stay honest, which gives a term $`u\,\nu\,2^{-249}`$. At $`u = 2^{40}`$ this is $`2^{-188}`$ at 17 of 25, $`2^{-120}`$ at 67 of 100 and $`2^{-82}`$ at $`N = 128`$, $`f = 63`$, so large committees need larger fields, such as those of [majority Moulin's check](../specs/moulin-majority.md#4-the-check) or of the check on a quorum.<sup>[computed](../code/calc/moulin/quorum-adaptive-terms.py)</sup>

## 9. Beside the proofs for majority Moulin

The theorems here concern programs other than [the specified protocol](../specs/moulin-majority.md) and its crate, so Theorem E on paper and the crate's refinement proofs are unaffected by them. Table 5 compares them with the paper proof and with the widest adaptive game in Lean under the sealed layer, [the one with key runs](../lean/MoulinMajority/Sealed/Adaptive/Moves/Main.lean). They reach further than that game in the first five rows, and that game is ahead on the size of ML-KEM at ML-DSA-65, quantum queries and the good party. The paper proof covers more in the second row and from the fifth row on.

| | Theorem E and its sequels, on paper | Lean, majority Moulin | Lean, Theorems 1 to 5 |
|-|-|-|-|
| reaches | the specification | translated Rust | program and binaries, with branches and addresses seen |
| a corruption reveals | first bytes, all that was stored, memory | stored shares, the model's memory | secret, stored shares, the code's memory between calls; first bytes in form (b) only |
| ML-KEM keys of corrupt parties | chosen | honestly made | chosen |
| ends at the lattice problems | yes | no | yes |
| clock | one for each party; all claims | none | one, run by the game; forgery and counts |
| ML-KEM | 1024; IND-CCA with many challenges, for each pair | the same shape, not joined to the usual game | 768 at ML-DSA-65; IND-CCA at the factor $`kr`$ |
| a message is excused | by a committee of its key; level 4 if approvals name the signers | by the weakest committee | by the weakest committee; level 1, or by request in 4(a) |
| moves | $`2^{79}`$ | $`2^{59}`$ | $`2^{59}`$ |
| quantum queries | no guess | no guess | forgery only, by a guess |
| a good party is needed in | each session | each session | each critical set |
| past this, or past $`f`$ in one committee | the claims on its keys end | all claims end | all claims end |
| names of cheaters, key files, old shares | yes | no | no |
| the solvers' work | moves and queries counted | not counted; no range with content is given | not counted; exponential in the corruptions as written, linear on tables by our reading |

**Table 5.** Adaptive corruption under the sealed layer.

Without the sealed layer, majority Moulin has [a game on bytes](adaptive-moulin-majority.md#10-what-is-checked-and-what-is-open) in which a corruption reveals all coins and keys. [Nilas](../code/nilas/README.md) has adaptive bounds on its translated code against $`T - 1`$ corruptions, classical and quantum, with no guess of the set, and a corruption reveals all keys, seeds and draws. [Rime](../code/rime/README.md) has them by a guess of the set.

The replay requires little of the code: a party's state must be a function of its secret, its inputs and the oracles, with all coins of runs among the inputs. [Rust that we can translate](../ideas/methods/formal-methods.md#refinement-from-rust-to-the-games) is a state machine from bytes to bytes with randomness as a seed. Once the model's game reveals the KEM key and the hedge and programs the oracles under them, the same step should therefore carry the adaptive bounds of majority Moulin's crate to the values that the translated code holds.<sup>sketch</sup>

## Credit

Sources for tables, pads and pools are credited in [the tools](adaptive-tools.md#11-credits). The replay rests on a known view of state: in [Canetti, 2000](https://eprint.iacr.org/1998/018) (section 5.1) a corruption shows input, coins and messages, and [LaMacchia, Lauter and Mityagin, 2006](https://eprint.iacr.org/2006/073) (section 2.4) require that all a party computes follow from its ephemeral key, its long-term key and what it received. Using one static adversary per set is due to [Canetti, Damgård, Dziembowski, Ishai and Malkin, 2001](https://eprint.iacr.org/2001/017) (section 3.2, with an unbounded simulator). [Damgård and Nielsen, 2014](https://eprint.iacr.org/2014/601) study how a party's state is patched when it is corrupted. An efficient adaptive simulator for passive BGW is given by [Asharov, Cohen and Shochat, 2022](https://eprint.iacr.org/2022/758). For a check whose coin is known to the adversary, [Ben-Sasson, Fehr and Ostrovsky, 2012](https://eprint.iacr.org/2011/629) (section 3.1) take a union bound over corrupt sets, and [Shoup and Smart, 2024](https://eprint.iacr.org/2023/536) (Theorem 5.1) and [Groth and Shoup, 2023](https://eprint.iacr.org/2023/1175) (Remark 5.2) point out the same effect for their own checks. Pairwise masks fixed upon corruption appear in [Baum, Frederiksen, Hesse, Lehmann and Yanai, 2019](https://eprint.iacr.org/2019/1470) and in [Katsumata, Reichle and Takemure, 2024](https://eprint.iacr.org/2024/1033).

[Jaeger and Tyagi, 2020](https://eprint.iacr.org/2020/765) (Theorems 5.3 and 6.1) have random-oracle keys whose values are assigned on exposure, together with ciphertexts explained at that point. Our ML-KEM game combines the checkable one-wayness of [Pan, Wagner and Zeng, 2023](https://eprint.iacr.org/2023/823) (section 3.1), who observe that it follows from IND-CCA by a guess (section 1.1), with the one-wayness of [Jaeger, 2023](https://eprint.iacr.org/2024/727) (appendix C.2), in which keys and coins are opened. In that paper, Theorem 5.2 leaves the KEM keys real and programs their hashes. Jaeger notes that its definition for public-key encryption, which opens both keys and coins, roughly matches SIM-FULL of Camenisch, Lehmann, Neven and Samelin (CSF 2017). [Han, Liu and Gu, 2021](https://eprint.iacr.org/2021/1146) reveal decapsulation keys and encapsulated keys, reduce that game to IND-CCA with many challenges at a loss linear in the number of users, and show that a class of KEMs cannot avoid such a loss from non-interactive assumptions.

Signature counts appear in [Navot and Tessaro, 2024](https://eprint.iacr.org/2024/1947) (section 4.2), whose counting happens at the last round, something 4(b) does not imply, and in *Hermine* ([Borin et al., 2026](https://eprint.iacr.org/2026/419), section 3.2). The MSIS steps are those of [Kiltz, Lyubashevsky and Schaffner, 2018](https://eprint.iacr.org/2017/916) (section 4.5). Machine-checked proofs of key exchange, with keys revealed or registered late, are given by [Barthe, Crespo, Lakhnech and Schmidt, 2015](https://eprint.iacr.org/2015/074). [Eldefrawy and Pereira, 2019](https://eprint.iacr.org/2019/922) bring machine-checked proofs of proactive MPC down to the level of code, and cite Stoughton and Varia (CSF 2017) for a checked adaptive proof involving three passive parties. For where adaptive threshold signatures stand in the literature, see [the survey](../security/adaptive-literature.md).
