# Counting runs of key generation

This file offers four bounds, for classical queries, on how much restarts and repeated runs of key generation degrade a reduction to key-only forgery. The file [key-only forgery](key-only.md), cited as [K], supplies the games, conditions and notation.

Key generation with tests can fail and restart; an adversary in control of some parties can launch many runs and abort them at will. A reduction to key-only forgery under one key must settle on the run whose key the forger attacks. A guess among $`G`$ started runs makes the reduction a factor of $`G`$ looser. The bounds below make that factor smaller or avoid it altogether. They hold under the conditions of [K] plus three more on the key generation, stated in section 1, and, for the last two items, a fourth in section 4:

- for tests that fail with probability at most $`\delta'`$, the runs that show a failed test cost a factor $`1/(1 - \delta')`$, alongside terms that count all $`G`$ runs, and the reduction guesses among the runs that open and never show a failure (Theorem 1);
- under rules (L1) and (L2), an ordered log that names the run for each description moves the guess from runs to descriptions (Corollary 2);
- all keys together reduce to forgery under $`G`$ stock keys, $`\mathsf{KO}_G`$, with the factor $`(\kappa/(1 - \delta'))^G`$ (Theorem 3). If the tests are all public, the secrets are all good, $`\kappa = 1`$, and (T4) holds on every path, including after a failed test, then the bound with caps counted over all keys has no factor for $`G`$ (Corollary 4);
- if the adversary may learn as many as $`F`$ runs, marking the runs comes at the factor $`e(F + 1)/(1 - \epsilon)`$ of Lemma 5, and the bound then reduces to $`\mathsf{KO}_{M_0}`$ for a cap of $`M_0`$ marked runs, with $`(\kappa/(1 - \delta'))^{M_0}`$. When $`\epsilon`$ is small, this cap sits above $`G/(F + 1)`$. If one run is guessed, the factor is $`G`$ and the target is $`\mathsf{KO}`$ (section 5).

The end point of each bound is key-only forgery against stock ML-DSA keys (unmodified FIPS 204) with $`\mathbf{t}`$ given, under one key or several. The new conditions restrict the key generation, and no design in this note has a key generation shown to comply with them.

## 1. Model

The game, the conditions and the symbols are those of [K, sections 1 and 2](key-only.md#1-games), with classical queries and at most $`G`$ started runs of key generation. The *opening* of a run is the step at which its $`\rho`$ shows, and openings come in one order. A run has coins $`(\rho, \mathbf{s}, \tau)`$, where $`\tau`$ holds all further coins that its tests read. An *early unit* is a key unit that shows a view before the opening of its run, such as a conversion of shares. Three conditions are added.

- **(T1) Late coins.** Early units meet (A2) for each secret that a run can draw. One that goes on after the opening may read $`\rho`$ there, and then meets (A2) also under strategies that name $`\rho`$ at this step, as they name the matrix. No step outside an early unit shows its coins. Once early units are simulated, nothing before the opening of a run reads the coins of the run, and an efficient program draws these there with their distribution given the past.
- **(T2) Tests.** An efficient predicate $`\mathsf{pass}`$ reads the coins and what the adversary has sent before the opening. A valid key has coins that pass, and coins that pass have a good secret. With early units simulated, the coins fail with chance at most $`\delta' \lt 1`$ given all before the opening, for each $`\mathsf{Xof}`$ outside a set of mass $`\varepsilon_X`$.
- **(T3) Key.** (K2) holds from the opening on, given all before it, with early units simulated.

The predicate may hold public tests on $`(\rho, \mathbf{t})`$, secret tests and range tests on masked openings. A run *shows a failure* when a message of its key generation makes $`\mathsf{pass} = 0`$ known. (T2) leaves out a test that reads values which corrupt parties fix after the opening, such as [Rime's key check](rime.md#appendix-b-the-key-check-and-the-proof-of-lemma-9) on shares that hold their pieces. (T1) leaves out a verdict that shows before $`\rho`$, and blame that replays a run. Section 5 counts a run that blame opens as a run that the adversary learns. A design that uses these bounds owes (T1) to (T4) for its own key generation. Let $`R'`$ and $`\varepsilon'_{\rm cut}`$ be $`R`$ and $`\varepsilon_{\rm cut}`$ over the caps of one key and the early units of all $`G`$ runs. The term $`\varepsilon_{\rm fin}`$, a summand of $`\varepsilon_H`$ in [K], covers the late draws of coins and the simulators of all these units.

Lemma 1 of [K] appears here in a slightly stronger form. As its proof takes a supremum over inputs, the lemma also holds if the environment names the secret of a unit at its first step, among those for which (A2) holds, and names $`\rho`$ at the opening.

## 2. Failed tests

**Theorem 1.** Let at most $`G'`$ runs reach their opening and never show a failure. Then each adversary gives a key-only forger $`\mathcal{B}`$ with

```math
\Pr[\text{forgery}] \le \mathsf{Mach} + \varepsilon_X + G\kappa_\rho\varepsilon_A + G'\Big[\Big(\frac{\kappa R'}{1 - \delta'}\,(\mathsf{Adv}^{\mathsf{KO}}(\mathcal{B}) + \varepsilon_H)\Big)^\theta + \varepsilon'_{\rm cut} + Q_sQ_hp_\ast\Big].
```

<sup>proof</sup>

*Proof.* Lose if $`\mathsf{Xof}`$ lies in the set of (T2), or if the matrix of any run is not good, which costs $`G\kappa_\rho\varepsilon_A`$ by (K1). The first stop costs nothing to drop after the plant. Rank the runs whose coins pass in the order of their openings. Such a run never shows a failure, so ranks go up to $`G'`$, and a valid key has one. Fix $`r`$, and let $`W`$ be a win under the key of rank $`r`$. Step 2 of Theorem 2 of [K] detaches the signing units of this key. Lemma 1 of [K] simulates the early units of all runs and the later units of the run of rank $`r`$, whose secret is good, with all else as environment. Then drop the stop on matrices. By (T1) the coins of each run are now drawn at its opening.

Call a run *due* if exactly $`r - 1`$ earlier openings had coins that pass. The first due run whose coins pass has rank $`r`$. Change the game at each due run: draw coins as the game does, and if they fail, go on with them. If they pass, discard them, *plant* a uniform $`\rho`$ and $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ with $`\mathbf{s} \leftarrow \chi`$, and let the simulator of (K2) play the run. A due run whose coins fail has the same mass in both games. The plant happens with chance at least $`1 - \delta'`$, apart from the planted values, so by (T3) each path of the run of rank $`r`$ to *valid* has real mass at most $`\kappa/(1 - \delta')`$ times its new mass. All other runs are played on their own coins, so the game counts the passes and knows the due runs without the planted secret. It plants once. Step 5 of Theorem 2 forwards the forgery, $`\mathcal{B}`$ draws $`r`$ uniformly, and concavity gives the sum. $`\square`$

Restarts after failed tests therefore cost $`\log_2(1/(1 - \delta'))`$ bits (0.06 at $`\delta' = 0.04`$), plus the growth of $`R'`$ and $`\varepsilon'_{\rm cut}`$ with the early units of all $`G`$ runs. Theorem 2 of [K], by comparison, spends a bit on a second start. A run stopped after its opening and before its verdict goes into $`G'`$. [Chains of statistical stages](key-only.md#3-the-theorem) work in this setting, with the first stage over the early units of all runs, the later stages on the units of rank $`r`$, and the plant at the end. Here a step of the machinery that sits under the run's guess and acts before the opening must be counted over all $`G`$ runs, and the engines of unaided Moulin and of Graupel with no dealer are such steps. [Unaided Moulin](moulin-unaided-restarts.md#2-results) has a proof written for it that deals with failed tests, against quantum queries as well, under a cap on the runs that open and show no failure.

## 3. A log that names the run

Let each run belong to a *description*, and let an ordered log carry *entries*, each of which names one run.

- **(L1)** The opening of a run needs a step of an honest party, which it takes only for a run that an entry names and that it follows.
- **(L2)** All honest parties read one order of entries. For each description they follow the first entry, and the next one in this order only once the run of the last has shown a failure.

**Corollary 2.** Under (L1) and (L2), Theorem 1 holds with $`G'`$ the number of descriptions. The number $`G`$ of started runs stays in $`R'`$, $`\varepsilon'_{\rm cut}`$, $`\varepsilon_{\rm fin}`$, $`\mathsf{Mach}`$ and the term for matrices.<sup>proof</sup>

*Proof.* A run reaches its opening only if an honest party follows its entry. Each honest party follows a first part of the entries for a description, in the order of the log, and passes an entry only after its run has shown a failure. So among the runs of a description that open, all but the one with the latest entry have shown a failure. $`\square`$

With one description there is then no guess. The bound is conditional on no false opening passing for a failure, which $`\mathsf{Mach}`$ pays for, but not on openings terminating. Progress, on the other hand, does need them to terminate: under (L2), a party that can stop the named run leaves the description with no key. With shares of degree $`f`$ among $`N \gt 3f`$ parties of which at most $`f`$ are corrupt, a run can open $`\rho`$ and $`\mathbf{t}`$ by decoding posts on the log. The $`f`$ corrupt points of a sharing open nothing, which settles the first half of (L1), and the value plus these points determine all honest posts. The program that forms the key still has to ensure (T1) to (T3).

## 4. All keys at once

In $`\mathsf{KO}_G`$ the forger gets $`G`$ independent pairs $`(\rho_j, \mathbf{t}_j)`$ as in $`\mathsf{KO}`$, and wins with a pair that Verify accepts under one of them. One more condition lets an aborted run hold a challenge.

- **(T4)** The bound of (T3) holds on each path on which the coins pass, also where the run stops or ends void.

(T4) fails in any case where blame or a replay uncovers the coins of a stopped run.

**Theorem 3.** Add (T4), and let $`Q_s`$, $`R`$ and $`\varepsilon_{\rm cut}`$ count over all keys and runs. Then

```math
\Pr[\text{forgery}] \le \mathsf{Mach} + \varepsilon_X + G\kappa_\rho\varepsilon_A + Q_sQ_hp_\ast + \varepsilon_{\rm cut} + \Big(\Big(\frac{\kappa}{1 - \delta'}\Big)^GR\,\big(\mathsf{Adv}^{\mathsf{KO}_G}(\mathcal{B}) + \varepsilon_H + G^22^{-256}\big)\Big)^\theta .
```

<sup>proof</sup>

*Proof.* Lose as in Theorem 1, detach the signing units of all keys, and simulate the early units of all runs and the later units of all runs whose coins pass, by one use of Lemma 1. At the $`j`$-th opening draw coins, go on with them if they fail, and else plant $`(\rho_j, \mathbf{t}_j)`$. Replace the runs one at a time, from the last opening to the first. By (T4) each path has an old mass of at most $`\kappa/(1 - \delta')`$ times its new mass in each step, since the rest of the game reads the secret of a passing run nowhere. In step 5 suppose that the seeds $`\rho_j`$ differ, that no $`\mathsf{pk}_j`$ begins with a $`tr_i`$, and that the inputs $`\mathsf{pk}_j`$, $`tr_j \Vert M'`$ for $`M'`$ signed under key $`j`$, and $`tr \Vert M^\ast`$ of the forgery have values that differ in their first 64 bytes. The first two fail with chance under $`G^22^{-257} + G^22^{-512}`$, and $`\varepsilon_H`$ covers the third. Then the $`tr_j`$ differ, no written point begins with one, and $`\mu^\ast`$ is the $`\mu`$ of no message signed under any key. $`\square`$

**Corollary 4 ($`G`$ users).** Let all tests be public, all secrets good and $`\kappa = 1`$, and let (T4) hold on every path, also after a failed test. Then Theorem 3 holds with $`\delta' = 0`$, so with caps over all keys it has no factor for $`G`$. It also holds with the standard's game for $`G`$ users in place of $`\mathsf{KO}_G`$, for a forger that makes $`10^7`$ signing queries and solves a linear program for each key ([Theorem 1 on low bits](low-bits.md#games-and-results)), with $`G(2^{-254} + Q_h(2^{-256} + 2^{-512}))`$ added to $`\varepsilon_H`$.<sup>proof</sup>

*Proof.* The simulator of (K2) runs public tests on the planted key, so $`\mathsf{pass}`$ may leave them out. The two steps of Corollary 3 of [K] are taken for each key, and [their terms add](low-bits.md#variants). $`\square`$

The premise of Theorem 3 and Corollary 4 is $`\mathsf{KO}_G`$, not $`\mathsf{KO}`$. $`\mathsf{KO}_G`$ follows from $`\mathsf{KO}`$ by a guess, at the factor $`G`$. At $`\kappa = 1`$ and $`\delta' = 0.04`$, the factor $`(\kappa/(1 - \delta'))^G`$ of Theorem 3 stays below $`G`$ from $`G = 2`$ up to $`G = 116`$.

## 5. Keys that are handed over

Let the adversary *learn* runs: at a time of its choice it may ask for all secrets of a run or of its key, up to $`F`$ times, and a win counts only under the key of a run that it has not learnt. Here $`\mathsf{Mach}`$ is the error of the machinery in the game with these requests. Mark each of the $`G`$ runs at its start by a hidden coin. The *marked game* is lost at a request to learn a marked run and at more than $`M_0`$ marks, and is won only under the key of a marked run.

**Lemma 5.** Let the marks be independent with bias $`x = 1/(F + 1)`$, and let $`\epsilon`$ be the chance that a binomial count of bias $`x`$ in $`G - 1`$ trials reaches $`M_0`$. Then a win has at most $`e(F + 1)/(1 - \epsilon)`$ times the chance of a win in the marked game.<sup>proof</sup>

*Proof.* Play the real game to its end beside marks that nothing reads. Given a winning play, the run of the win is marked and the learnt runs are not with chance at least $`x(1 - x)^F \ge 1/(e(F + 1))`$. The other marks are independent of this event, and reach $`M_0`$ with chance at most $`\epsilon`$. On these three events the marked game never stops and is won. $`\square`$

No marked run is handed over in the marked game, and each unmarked run is played on its own secrets. This makes Theorem 3 applicable to the marked runs, with (T1) and (T4) read up to a request to learn, with $`M_0`$ for $`G`$, and with caps over $`M_0`$ keys. For small $`\epsilon`$, $`M_0`$ is above $`G/(F + 1)`$. The factor $`e(F + 1)/(1 - \epsilon)`$ multiplies all terms but $`\mathsf{Mach}`$, and the last game of the bound is $`\mathsf{KO}_{M_0}`$, with $`(\kappa/(1 - \delta'))^{M_0}`$. A guess of one run in the manner of Theorem 2 of [K], where a request for that run loses the game, has the factor $`G`$ and ends at $`\mathsf{KO}`$. If blame opens every stopped run, then $`F = G - 1`$ and marking does not help.
