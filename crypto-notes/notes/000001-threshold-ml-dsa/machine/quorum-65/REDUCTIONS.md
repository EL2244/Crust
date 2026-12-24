# Running time of the reductions

The bounds on Moulin on a quorum ([THEOREMS.md](THEOREMS.md)) are reductions whose solvers are named. These are a distinguisher for MLWE, solvers for SelfTargetMSIS and MSIS, and an adversary against ML-KEM. The theorems bound the number of queries made by the solvers for SelfTargetMSIS and ML-KEM and by the quantum distinguishers. None of them bounds the running time of any solver, and a bound is vacuous unless its solvers are efficient. That time is estimated here. Every work figure is a manual count taken from the Lean definitions.

Each reduction is a closed term built as a stack of wrappers around the adversary $`\mathcal{A}`$. The two main ones are [`Threshold.Moulin.reduction`](../shared/all/lean/Moulin/End.lean) for static corruption and [`Threshold.Moulin.Adaptive.reduction`](../shared/quorum/lean/Adaptive/End.lean) for adaptive corruption. On top of the time of $`\mathcal{A}`$, the estimates are as follows.

| Setting | Work of a solver | Section |
|-|-|-|
| static corruption, classical queries | about four honest calls for each call of the game, and $`O(\hat{q})`$ look-ups | [2.8](#28-total) |
| static corruption, quantum queries | $`O(\hat{q}^2)`$ steps, up to $`163\hat{q}^2`$, unless read relative to further oracles | [2.6](#26-quantum-queries) |
| adaptive corruption, lattice solvers | about $`2j + 6`$ honest calls for each call, 258 at most, for runs that are patched $`j`$ times | [3.7](#37-total) |
| adaptive corruption, ML-KEM | about three honest calls for each call | [3.7](#37-total) |

On binaries every classical figure rises by one call. The counts apply to solvers that sample tables lazily, keep their records indexed and cache what they have already computed. As written, the definitions sample each table in full, scan lists and recompute values. Under adaptive corruption, the cost of these definitions is exponential in the number of corruptions. None of the theorems spells out the efficient versions. For the reductions over a random permutation see [the page on the sponge](sponge/README.md#the-solvers-work). For the solvers for SelfTargetMSIS with one oracle see [THEOREMS.md](THEOREMS.md#4-selftargetmsis-with-one-oracle).

## 1. Conventions

Games, counts and symbols are those of [the static proof](../../proofs/moulin-quorum.md) and [the adaptive proof](../../proofs/moulin-quorum-adaptive.md). The adversary makes $`q_H`$ hash queries and $`n`$ other moves, $`g`$ of which start or clone key generations, and $`\hat{q}`$ counts all queries, with those of the parties. A committee has degree $`f`$ and overlap $`n_\cap`$. Numbers are for ML-DSA-65, and [section 4](#4-ml-dsa-87) gives the changes at ML-DSA-87.

The proof passes from the program on bytes to a typed model of the protocol (the modules `Model`), whose moves we call commands. In the model, a secret key of an honest party or pair is a symbol, and the oracle is called under the symbol until the key gets a value. A place is a party's index in a run. The predicate [`Borne`](../shared/quorum/lean/Model/RO/RGame.lean) is the model's form of the premise that every session has a good party: each critical set of a session that can open holds an honest party with one chain of transcript hashes. An honest call is one call of the parties' program, or one step of a party in the model.

Under static corruption the states of the wrappers are lists, or functions on indices that change at few places for each move, and we read them as finite maps. Tables are lists searched by key or by value, which we read as hash maps. Equality of points, strings and vectors and bounded quantifiers are direct tests.

## 2. Static corruption

The lattice solvers run $`\mathcal{A}`$ under the wrappers of sections 2.1 to 2.3, in this order from the adversary to the instance of the problem. The adversary against ML-KEM shares those of section 2.1 and runs the model itself.

| Step | Definitions | Work for each move |
|-|-|-|
| binary to program | `wrap`, `opened`, `shows` | one call of the code |
| clock | `redT`, `clocked`, `timed` | one look-up |
| program to model | `red`, `cmds`, `advance` | one parse |
| leakage | `erased` | one call of the code |
| hash queries | `askR`, `route`, `chunkOf` | one parse, 16 products of 512 bits, or one NTT |
| sealed layer | `sstep`, `implS` | one step of a party, and look-ups by symbol and by value |
| ideal channels and engines | `ctrl`, `sim` | one step of a party |
| one-time keys of a phase | `twoOf`, `low` | one step of a party |
| late coins | `funW`, `finW` | look-ups among programmed points, and one verification at the end |
| signing without the key | `koAll`, `ko2` | a batch: one block, 64 rankings of 8,192 offsets, 96 selections; a phase: up to three rankings and selections |
| shift of $`\mathbf{t}`$ | `distOf`, `solveOf` | once |
| against ML-KEM | `kemProg`, `rprog` | one step of a party |

### 2.1 From binaries to the model

For games on binaries, [`opened`](../shared/quorum/lean/MoulinBinary/Red.lean) makes the program leak the lengths of its six strings first, and [`wrap`](../shared/quorum/lean/MoulinBinary/Red.lean) feeds the program's leakage through the transformer of the binary that the move names ([`shows`](lean/MoulinBinary/End.lean), defined by [`held`](../shared/all/lean/MoulinBinary/Glue.lean) and [`lift`](../shared/all/lean/MoulinBinary/Lift.lean)). The forms [`wrapQ`](../shared/all/lean/MoulinBinary/QRed.lean), [`wrapT`](../shared/all/lean/MoulinBinary/JoinClock.lean) and [`wrapTQ`](../shared/all/lean/MoulinBinary/JoinClockQ.lean) do the same for quantum queries and the clock, and [`reduceN`](../shared/quorum/lean/MoulinBinary/JoinHeard.lean), [`reduceA`](../shared/quorum/lean/MoulinBinary/JoinAligned.lean), [`reduceL`](../shared/quorum/lean/MoulinBinary/JoinLocked.lean) and [`reduceP`](../shared/quorum/lean/MoulinBinary/JoinParted.lean) for the claims on last calls.

In games with the clock, [`redT`](../shared/all/lean/Moulin/TDef.lean), [`clocked`](../shared/quorum/lean/Model/SC/Game.lean) and [`timed`](../shared/quorum/lean/Model/SC/Game.lean) keep the time, append the period to the coins of a start, and skip calls of expired processes. Only the adversary against ML-KEM tests the windows, at the end ([`either`](../shared/all/lean/Moulin/TDef.lean)). The test is finite by the list of times at which parties act twice, since $`f \lt n_\cap`$. The wrapper [`threefold`](../shared/all/lean/Moulin/TQDef.lean) passes calls in superposition on.

The wrapper [`red`](lean/Moulin/JRedDef.lean) keeps the public parts of stores and of stored shares, and the task, round and phases of each process. It parses an input by the plan of its round ([Wire](lean/Moulin/Wire.lean)) or as a call of a dispute ([`hearRead`](../shared/quorum/lean/Moulin/Hear.lean)), and gives up to two commands to the model ([`cmds`](lean/Moulin/JFaceDef.lean), [`advance`](lean/Moulin/JFaceDef.lean)). Disputes are [an option that stays off](../../specs/moulin-quorum.md#8-option-a-dispute-on-a-tag), but the games allow their entry, so the reductions answer it. To compute the leakage, [`erased`](../shared/all/lean/Moulin/JEraseDef.lean) runs the program on public values and zeros, with the verdict and the message of the model's answer as the revealed values.

Hash queries go through [`askR`](lean/Moulin/JRedDef.lean). Streams of ExpandA and SampleInBall are answered from a table of matrices and challenge strings, with the values planted into uniform strings ([`known`](lean/Oracle/EnvDef.lean)). A point of cSHAKE256 is read as a call of the model's oracle ([`route`](lean/Moulin/JPtDef.lean)), and its 64 bytes are formed from the values of the answer ([`chunkOf`](lean/Moulin/JPtDef.lean), [`unext`](lean/Moulin/JPtDef.lean)).

The adversaries in the model, [`advR`](lean/Moulin/JRedDef.lean), [`advQ`](../shared/all/lean/Moulin/QDef.lean), [`advT`](../shared/all/lean/Moulin/TDef.lean), [`advTQ`](../shared/all/lean/Moulin/TQDef.lean), [`advH`](lean/Moulin/HRedDef.lean) and [`advN`](../shared/quorum/lean/Moulin/NRedDef.lean), draw the uniform strings with no condition ([`padLaw`](lean/Oracle/EnvDef.lean)). Strings conditioned on not running out occur in proofs only.

### 2.2 Sealed layer and engines

The simulator of the sealed layer is [`sstep`](../shared/quorum/lean/Model/SR/SimR.lean) over [`implS`](../shared/quorum/lean/Model/SR/SimR.lean), with parts in [SimA](../shared/quorum/lean/Model/SR/SimA.lean), [SimB](lean/Model/SR/SimB.lean) and [SimH](../shared/quorum/lean/Model/SR/SimH.lean) and the store [`boxI`](../shared/quorum/lean/Model/RO/BoxI.lean). It runs the layer on symbols, with ML-KEM keys of its own ([`kst`](../shared/quorum/lean/Model/SR/SimA.lean)), and passes each session to one process for each place in the game over ideal channels. It plans the streams that a disclosure opens, and opens a sealed message once all its tags are known. The first share of a late coin that opens launches the request. Each entry, part, encrypted response, check of terms and test of a key takes one ideal step. An echo tag is drawn at its first test. Calls of a dispute are answered on symbols with no ideal step: a term under a key without a value counts as false ([`agreesS`](../shared/quorum/lean/Model/SR/SimA.lean)), and a call *show* on such a key is answered by `cut`.

Some commands cost more than one step of a party. The first reply of a phase takes up to 127 further short ideal steps ([`seedsOf`](../shared/quorum/lean/Model/SR/SimR.lean)), in which $`M'`$ is hashed again and compared by symbol, and so does a request that opens sealed messages. Each of these costs arises once. A failed batch takes three steps for each place, once ([`burn`](lean/Model/SR/SimB.lean)).

Over ideal channels, [`ctrl`](lean/Model/Party.lean) and [`sim`](lean/Model/Sim.lean) run all engines on their own randomness ([Ideal](lean/Model/Ideal.lean), [Pre](lean/Model/Pre.lean), [Pack](lean/Model/Pack.lean)). At the commit point of the guessed key generation, and of the batches that descend from it, the simulator reads the corrupt parts off the honest shares. It takes key and blocks from the ideal functionality and, once a batch is ready, whole entries: shares of late coins and test values, parts, encrypted responses, checks of terms and tests of keys. The outputs are interpolated once for each run, and at each pass of the commit point in a resharing.

### 2.3 Online phase and signing layer

The wrappers [`twoOf`](lean/Model/PW/Defs.lean), [`low`](lean/Model/PW/Defs.lean), [`lowJob`](lean/Model/PW/Defs.lean) and [`serveY`](lean/Model/PW/Defs.lean) take the late coin, the test values, the challenge that is answered and its response from below. They draw the table of pair values of a phase when its test values open, and form parts and keys from it. A string under a key that opens reads $`H`$, 61 blocks for an encrypted response and 268 for a part. Strings that stay closed are uniform and are kept once drawn (902 blocks). A test that needs a hidden value fails, the other tests read the table, and a key that passes is handed on.

Below them, [`funW`](lean/Model/PF2/Defs.lean) draws the opened vector $`\tilde{\mathbf{s}} = \mathbf{s} - \hat{\mathbf{s}}`$ of a batch. At the launch of a phase it takes late shifts, test values and output from the ideal signer ([`tryPhase`](lean/Model/PF2/Defs.lean), [`rowsW`](lean/Model/PF2/Defs.lean)), draws the late coin, and programs $`H`$ so that the coin expands to these shifts. At the end [`finW`](lean/Model/PF2/Defs.lean) reads the solution off the signature ([`sigW1`](lean/Model/Problems.lean), [`solOf`](lean/Model/PK/StmOf.lean)).

The forger [`koAll`](../shared/quorum/lean/Model/PG/Join.lean) guesses the key generation, and [`koH`](../shared/quorum/lean/Model/PF2/Top.lean) and [`ko2`](lean/Model/PF2/Defs.lean) serve it without the key. They draw the seed $`\mathsf{sd}`$, plant $`\mathbf{A}`$ at its $`\rho`$, draw the masked $`\mathbf{s}`$ and the answers of Convert ([`simMask`](lean/Model/Lighter/ConvN.lean)), name the shift of $`\mathbf{t}`$ and then take $`\mathbf{t}`$ ([`funB`](lean/Model/PF2/Defs.lean), [`served`](lean/Model/PF2/Defs.lean)). Each batch is drawn as records. A record holds, for one nonce, 32 uniform hash values, the pair of challenges, the test values, the outcome, and $`\mathbf{w} = \bar{\mathbf{A}}\mathbf{z} - c\mathbf{t}`$ or a uniform $`\mathbf{w}`$ ([`records`](../shared/all/lean/Model/Lighter/RedDef.lean), [`post`](../shared/all/lean/Model/Lighter/RedDef.lean), [`stepR`](../shared/all/lean/Model/Lighter/RedDef.lean), [`serve`](../shared/all/lean/Model/Lighter/RedDef.lean), with the distributions of [Sim](../shared/all/lean/Model/Lighter/Sim.lean)). A phase programs the values of its records at the places up to the first one that is answered, and fresh values at the others, and it stops if $`H`$ already has a value there ([`serveS`](../shared/all/lean/Model/Lighter/StarRed.lean), [`inner`](../shared/all/lean/Model/Lighter/StarRed.lean), [`fetch`](../shared/all/lean/Model/Lighter/StarRed.lean), [`play`](../shared/all/lean/Model/Lighter/StarRed.lean)).

The distinguisher [`distOf`](lean/Model/LF/Ko.lean) checks the solution on $`\mathbf{t}`$ plus the shift, and the solver [`solveOf`](lean/Model/LF/Ko.lean) hands on its target less the shift, as in [Espitau, Niot and Prest, 2024](https://eprint.iacr.org/2024/959), appendix B.

### 2.4 Adversaries against ML-KEM

The adversary [`kemProg`](../shared/quorum/lean/Model/SK/Lift.lean) runs $`\mathcal{A}`$ and the whole model ([`rprog`](../shared/quorum/lean/Model/RO/RGame.lean), with the parties of [RParty](lean/Model/RO/RParty.lean)) with its own secrets, on the store `boxI` with ideal draws and a value for every pair key. It stops at a call that honest parties do not make ([`fairBox`](../shared/quorum/lean/Model/SK/Lift.lean), [`Fair`](../shared/quorum/lean/Model/RO/BoxI.lean)), asks its challenger for keys, ciphertexts and decapsulations, and outputs 1 if `Borne` holds and $`\mathcal{A}`$ has forged. The claims besides forgery change the end of this program.

- *Shares.* [`reductionH`](../shared/all/lean/Moulin/EndH.lean) parses the guess ([`guessOf`](lean/Moulin/HRedDef.lean)), places it in the ideal game ([`simS`](../shared/quorum/lean/Model/SR/SimR.lean)) and tests that all honest parties hold the sharing ([`guessedC`](../shared/all/lean/Model/PH/Defs.lean)). It ends with the two candidates for the key that a guessed share gives, and signs with the nonce 0 ([Sim](lean/Model/Sim.lean)). Its adversary against ML-KEM ends in [`rfound`](../shared/all/lean/Model/PH/Defs.lean).
- *Consistency.* [`reductionS`](../shared/all/lean/Moulin/End.lean) tests at the end that the stored shares are not consistent ([`rbroken`](../shared/all/lean/Model/SKC/Event.lean)). The test is stated by classical logic. It comes to interpolating the stored shares of each reported name, with names joined by run and descent.
- *Disputes.* After $`\mathcal{A}`$, [`reduceN`](../shared/quorum/lean/Moulin/NRedDef.lean) makes the call that $`\mathcal{A}`$ names and two calls *row*, and outputs their bit ([`plead`](../shared/quorum/lean/Model/PH/Plea.lean)).
- *Shares sent in phases.* [`reduceA`](../shared/quorum/lean/Moulin/ARedDef.lean), [`reduceL`](../shared/quorum/lean/Moulin/LkRedDef.lean) and [`reduceP`](../shared/quorum/lean/Moulin/PtRedDef.lean) run `red`, give at most 128 further commands, and test `Borne` and the fit of shares over the processes of the model. The tests are finite, since only tasks, run identifiers and numbers that occur count.

A call *show* on a pair key without a value counts as a win in the step to ideal keys ([`Cuts`](../shared/quorum/lean/Model/RO/Stmt2.lean)), and never happens below that step while `Borne` holds ([`StmtNoCut`](../shared/quorum/lean/Model/RO/Stmt2.lean)). A tag that is tested before it is made costs $`2^{-256}`$ a test ([`StmtEarly`](../shared/quorum/lean/Model/RO/Stmt2.lean)), inside the term $`65\hat{q}\,2^{-262}`$. These are games of the proof: no reduction runs [`stop`](../shared/quorum/lean/Model/RO/Stmt2.lean), [`stop2`](../shared/quorum/lean/Model/S2/Cut.lean), [`orCut`](../shared/quorum/lean/Model/RO/Stmt2.lean) or [`early`](../shared/quorum/lean/Model/RO/BoxI.lean). The solvers, `kemProg` and `kemProg2` run $`\mathcal{A}`$ to its end, and against ML-KEM such a call returns the bytes of the key.

The step to IND-CCA, [`ccaOf`](../shared/all/lean/Model/SK/CcaOf.lean), plants the challenge at key number $`u`$ and ciphertext number $`t`$, gives uniform keys with earlier ciphertexts and true keys with later ones, and asks its challenger for the decapsulations under key $`u`$. The work is one look-up and one or two calls of ML-KEM.

#### The coordinator's claims

[The theorems on outcomes and names](THEOREMS.md#5-outcomes-and-names-under-an-honest-coordinator) reduce to ML-KEM alone. The reduction [`reduceG`](../shared/quorum/lean/Coordinator/JDef.lean) is `kemProg` around `red`. It runs the adversary of the first stage, and neither the adversary of the second stage nor the coordinator. It then gives its last commands, and tests `Borne` and one event on the model. The events are finite: only tasks, run identifiers and hashes that occur count, and shares are 0 past the outputs.

| Theorem | Last commands | Event |
|-|-|-|
| [`finishes`](../shared/quorum/lean/Coordinator/End.lean) | none | the ready processes of a run do not share the values of an ideal batch and, if more than $`f`$ places are ready, the key ([Pinned](../shared/quorum/lean/Model/PH/Pinned.lean)) |
| [`finds`](../shared/quorum/lean/Coordinator/FEnd.lean) | none | the same, without the tie of $`\mathbf{t}`$ and of the shares modulo $`q`$ to the secret; or a batch has no stored share; or, for one of up to 128 processes, the fingerprint of a pair key differs from that in the newest stored share ([Keys](../shared/quorum/lean/Model/PH/Keys.lean), up to $`2^{16}`$ calls of the store) |
| [`judges`](../shared/quorum/lean/Coordinator/CEnd.lean) | 128 | two of the 128 replies to *row* differ on their pair ([Rows](../shared/quorum/lean/Model/PH/Rows.lean)) |
| [`settles`](../shared/quorum/lean/Coordinator/SEnd.lean) | 128 | that of `finds` or that of `judges` ([SDef](lean/Coordinator/SDef.lean)) |
| [`tables`](../shared/quorum/lean/Coordinator/TEnd.lean) | 3 | at the first honest party that keeps a table, *held* passes on the digest of a row that the honest owner does not give, or two rows or two stored shares differ on the pair ([Held](../shared/quorum/lean/Model/PH/Held.lean)) |
| [`agrees`](../shared/quorum/lean/Coordinator/LEnd.lean), [`lines`](../shared/quorum/lean/Coordinator/LEnd.lean), [`lists`](../shared/quorum/lean/Coordinator/LEnd.lean) | none | all honest holders have sent on one transcript hash, and their entries of round 19 differ between clones or do not fit ([Load](lean/Model/PH/Load.lean)); only `lists` needs it |

The event of `finishes` quantifies over secrets and draws, which a solver reads off and does not search. With more than $`f`$ ready places, interpolation fixes all values. With $`f`$ or fewer, any values fit and the secret 0 serves, so what is left to test is that clones at one place agree, that all hold one $`\tilde{\mathbf{s}}`$ and one set of valid kits, and that the pair values of each pair match. The entries of the ideal draw other than the masks are free modulo $`P`$. The values of $`u'`$ are computed again from the nonces and $`\hat{\mathbf{s}}`$. In a valid kit each side has one cell set or none, and never none on both sides. Values modulo $`q`$ need only fit.

The terms $`\hat{q}\,2^{-256} + \hat{q}^2 2^{-512}`$ of these theorems, under the factor 1.05 and with $`\hat{q} = 2q_H + 2^{34}(n + 129)`$, count the queries of both stages. They pay for an answer that starts with 32 zero bytes, and for two answers that agree in their first 64 bytes or in sixteen values of a stream of pair values, among up to $`2^{30}`$ points, old or new, that the proof asks at the end. No reduction asks these points, which depend on all secrets and on the second stage. The theorem [`copied`](../shared/quorum/lean/Coordinator/YEnd.lean) has the reductions of `finishes` and `finds`, and [`pairs`](../shared/quorum/lean/Coordinator/PairEnd.lean) that of `finishes`. On binaries [`reduceOn`](../shared/quorum/lean/MoulinBinary/OutJoin.lean) puts `wrap` around the adversary, on the program that leaks its lengths and with a fixed output after a fault.

### 2.5 Key generations counted by run

The reductions of [ByRun/Red](../shared/quorum/lean/ByRun/Red.lean), and [`redG`](lean/ByRun/Adaptive.lean) under adaptive corruption, are the same with the cap $`\lfloor g/g_0 \rfloor`$: the lattice solvers guess among this many key generations and fail at a further pass of the commit point. The adversary against ML-KEM keeps the cap $`g`$. Under static corruption its last test also asks [`Few`](../shared/quorum/lean/Model/SG/Defs.lean), which is stated over all lists and is a count of the distinct pairs of run and place in the log. Under adaptive corruption its end is unchanged. The forms in one term ([Priced](lean/ByRun/Priced.lean), [EndW](../shared/quorum/lean/ByRun/EndW.lean)) have no new reduction.

### 2.6 Quantum queries

The adversary [`advQ`](../shared/all/lean/Moulin/QDef.lean) is `red` around a quantum adversary, and [`reduceQ`](../shared/all/lean/Moulin/QRedDef.lean) builds the solvers. One call in superposition becomes a permutation for the points of ExpandA and SampleInBall, one call of $`H`$ and one call of the model's oracle. The budgets of the theorems count calls of $`H`$.

The simulator [`simE`](../shared/quorum/lean/Model/S2/SpDefs.lean) runs [`TS.sstep`](../shared/quorum/lean/Model/TS/SimR.lean), the copy of `sstep` on a table. The forger [`forgerQ`](lean/Model/QM/Game.lean) guesses the key generation, puts `low` around the quantum caller ([`twoQ`](../shared/quorum/lean/Model/QM/GameF.lean)) and ends in [`koQ`](lean/Model/QL/Defs.lean). This serves the ideal signer from the same records as in section 2.3, on a table of its own ([`funC`](lean/Model/QL/Defs.lean), [`servedQ`](lean/Model/QL/Defs.lean), [`privS`](lean/Model/QL/Defs.lean)), and copies the values at the points of a phase, at up to three more rankings ([`wrapO`](lean/Model/QL/Defs.lean)). Each call in superposition sees the points that are programmed over $`H`$, up to 99 in a phase: three for the late shifts and three times 32 for the challenges, while `low` programs none. The definitions [`finO`](lean/Model/QL/Defs.lean) and [`outer`](lean/Model/QL/Defs.lean), with the solution 0 under the shift $`-\mathbf{t}`$, are games of the proof and no part of a solver.

The solvers also use, in superposition, two further random tables, the tables and strings for ExpandA and SampleInBall, and lists of their own state. By the lemma [`Sp.reads`](../shared/all/lean/Model/S2/SpCountT.lean) the simulator adds no call in superposition and makes at most $`2q_R + 2^{34}q_M`$ reads of the two further tables, where the adversary in the model makes $`q_R`$ classical calls of its oracle and $`q_M`$ other commands. An efficient solver takes $`2t`$-wise independent functions for $`t`$ uses ([Zhandry, 2012](https://eprint.iacr.org/2012/076), section 6), with $`t`$ up to $`9\hat{q}`$, and reads lists of up to $`\hat{q}`$ entries in each call. It therefore takes $`O(\hat{q}^2)`$ steps: $`2t^2 \le 162\hat{q}^2`$ for the two tables, read by blocks of 64 bytes, and $`163\hat{q}^2`$ with those for ExpandA and SampleInBall. The $`q_H`$ calls alone take $`2q_Ht`$. Honest calls count in $`\hat{q}`$, so $`162\hat{q}^2`$ exceeds $`2^{189}`$ at $`n = 2^{59}`$ for each $`q_H`$. The assumptions are best read relative to further oracles. For registers on which a call is not an addition of the answer, one call takes two calls on the usual registers.

The adversary against ML-KEM, [`kemProg2`](../shared/quorum/lean/Model/S2/Game.lean), is the classical program that computes the chances of the quantum game on the store [`plainK`](../shared/quorum/lean/Model/S2/Store.lean) over its own tables. Only its encapsulations and decapsulations are counted.

### 2.7 Reading the definitions as programs

Several features of the definitions stand for efficient code that they do not spell out.

*Tables drawn whole.* These are products of independent entries, and a solver draws each entry at its first use.

| Table | Content |
|-|-|
| [`xaLaw`](lean/Model/Problems.lean), [`envLaw`](lean/Model/Problems.lean), [`padLaw`](lean/Oracle/EnvDef.lean) | a matrix for each $`\rho`$; these and a string for each $`\tilde{c}`$; uniform strings for each $`\rho`$ |
| [`Big`](lean/Model/RO/Box.lean) | one answer of the model's oracle: $`2^{25}`$ bytes, $`2^{22}`$ values modulo $`P`$ and as many modulo $`q`$, and 59,136 blocks of 16 bytes, of which a wrapper reads single entries |
| [`Om`](lean/Model/Types.lean), [`Par.fresh`](lean/Model/Ideal.lean) | the streams of a run, and a table of the same form from which the ideal engine reads the pair values of a batch; a pad or key sums at most 127 entries |
| uniform values of a batch; [`tbLaw`](lean/Model/PW/Defs.lean) | $`2^{18}`$ values; the table of a phase, $`256^2 \cdot 60`$ values |
| a new store | zeros, at lengths that $`\mathcal{A}`$ names and that the game writes too |

*Values chosen by classical logic.* Each has a direct computation.

| Definitions | Computation |
|-|-|
| `route`, `readFile`, `keyIn`, `valsRead`, `claimRead`, `readTen`, `Plan.read` | parsers: they invert injective encodings |
| [`fits`](lean/Moulin/Fits.lean) | compares two lengths with the sizes that the procedure [`j_size`](lean/MoulinProg/SPlug.lean) computes |
| [`lowRoot`](../shared/all/lean/Model/LK/Base.lean) | a square root modulo $`P`$ |
| `coefs`, `secOf`, `Real.at'` | interpolation, and a look-up in the table of relations |
| [`setupOf`](../shared/quorum/lean/Moulin/RedDef.lean) | tests all $`2^{64}`$ committees, and passes by the premise of the theorems |
| `Cons`, `Fit`, `Sizes`, `Counted`, `Wide`, `Masks`, `Vouched`, `Fresh`, `Tested`, `ShutOk`, `Signed`, `Born`, `Taken`, `TrueCt`, `Fair`, `due`, `Opens`, `RBorn` | tests on lists: scans of the log as written, look-ups with an index |
| `Seen`, `Borne`, `RSigned` | stated over all subsets, and equal to counts of places (with an entry in the log, without one chain of hashes, with the request); the last two against ML-KEM only |
| [`FitS`](lean/Model/Ideal.lean) | stated for all indices, and trivial past the outputs (below $`2^{21}`$) |
| `Passes`, `Pairs`, `Good`, `TieOk`, `PsiOk`, `Short` | finite tests |

No solver evaluates `Gs.Ok`, `Views.Ok` or the set of bad matrices. The key test runs only on a solver's own secrets ([`newK`](lean/Model/Ideal.lean)) and in `rbroken`.

*Samplers.* No draw is conditioned on a filter. The samplers have explicit rational weights, and their fast forms are not formalized: [`three`](../shared/all/lean/Model/Lighter/Sim.lean) has weights $`p_0 b^e`$ for a rational base $`b`$ and $`e \lt 2^{27}`$, and [`ratGauss`](../shared/all/lean/Model/Smooth/Kernel.lean) has $`2^{73}`$ and $`2^{42}`$ atoms. There are under $`2^{76}`$ draws at $`n = 2^{59}`$, so an approximate sampler at distance $`2^{-274}`$ for a draw adds less than $`g\,2^{-195}`$. The mixing of a block ([`Part.mixed`](../shared/all/lean/Model/Lighter/Def.lean)) is $`4.1 \cdot 10^9`$ products for a batch as written, and a fast transform in practice.

*One test on functions.* The call `seal` in [RO/BoxI](../shared/quorum/lean/Model/RO/BoxI.lean) and [S2/BoxG](../shared/quorum/lean/Model/S2/BoxG.lean) compares waiting messages (`e.m = m`), whose seeds are functions on pairs of numbers. By our reading the test passes in the simulator, which gives all waiting messages under one symbol one text. It is finite at parties, which seal with this field empty and pass opened seeds as handles.

*Stops.* The program `fail`, of mass zero, stands for the output "uniform" of a distinguisher, or for no output.

### 2.8 Total

A classical solver takes the time of $`\mathcal{A}`$, about four honest calls for each call of the game, amortized, and $`O(\hat{q})`$ look-ups. The count takes two things that the definitions do not do. First, the values of a run are kept once computed. The definitions compute them again from the transcript, and [`stepR`](lean/Model/Ideal.lean) tests `FitS` at each pass of a resharing, where one test and then a comparison of the opened sum serve. Second, the batch check runs as the code runs it: the columns ([`cols`](../shared/quorum/lean/Model/Grid.lean)) are formed once, empty columns are skipped, and all columns but the last are transformed modulo $`P`$ and weighted afterwards (compare [Ben-Sasson, Fehr and Ostrovsky, 2012](https://eprint.iacr.org/2011/629), section 3.2, and [Gruen, 2024](https://eprint.iacr.org/2024/108), sections 3.2 and 5.1). The definitions weight each entry in $`\mathbb{E}`$ and interpolate point by point.

### 2.9 Loss of the step from bytes to the model

The wrappers of section 2.1 also cost these factors and terms in the bounds.

| Cause | Classical queries | Quantum queries |
|-|-|-|
| digits, whose distribution changes block by block | the factor 1.05 and $`2^{-299}`$, for up to $`2^{256}`$ queries, at a loss of second order | the factor $`1 + 2^{-6}`$ and $`65(\hat{q}\,2^{-142})^2`$ ([`tilt`](../shared/all/lean/Moulin/QTilt.lean)) |
| streams of ExpandA | $`2^{-279}`$ | $`2^{-279}`$ |
| streams of the verifier | $`\hat{q}\,2^{-400}`$ | $`4\hat{q}^2 2^{-400}`$ |
| collisions of draws, nonces and run identifiers | $`\hat{q}^2 2^{-512}`$ | $`4(2\hat{q})^3 2^{-512}`$ |

## 3. Adaptive corruption

Section 2 holds for all parts that are not named here (`red`, `erased`, `askR`, `ctrl`, `funW` and all below it, `distOf`, `solveOf`), and so does section 2.7. The steps are those of [the adaptive proof](../../proofs/moulin-quorum-adaptive.md#4-the-proof), whose terms *replay*, *patch*, *stand-in* and $`\ell_C`$ we use.

### 3.1 Replay

The wrapper [`redA`](../shared/quorum/lean/Adaptive/JDef.lean) runs `red` ([`redC`](../shared/quorum/lean/Adaptive/JDef.lean)) at a family $`W_0`$ in which the only corrupt parties are those without a key from Make, or with a key that was struck unread. It refuses moves of corrupted parties, and notes each start, call and clone by party. At a corruption ([`redF`](../shared/quorum/lean/Adaptive/JDef.lean)) it takes decapsulation key and hedge from the model, forms the secret and runs the noted calls on the code again ([`redoAll`](../shared/quorum/lean/Adaptive/JDef.lean)), which gives stored shares and stores. If no process names the committee, not even one from a refused start, it strikes the key ([`shed`](../shared/quorum/lean/Adaptive/Corruption.lean)), the replay is empty, and a second command `corrupt` goes to the model. The test `setupOf` passes on $`W_0`$, whose corrupt sets lie in those of the current family. The work is each call once more, with each block of a hash through `askR`.

Three variants change this step.

- *Binaries.* [`wrapL`](../shared/quorum/lean/AdaptiveBinary/Wrap.lean), [`wrapLQ`](../shared/quorum/lean/AdaptiveBinary/Wrap.lean) and [`liftA`](../shared/quorum/lean/AdaptiveBinary/Join.lean) are `wrap` with corruptions passed on, at one call of the code.
- *Clock.* [`redTA`](../shared/quorum/lean/Adaptive/TDef.lean) and [`clkA`](../shared/quorum/lean/Model/AC/Game.lean) are `redT` and `clocked`, and skip moves on processes of corrupted parties, at one look-up. None of these solvers tests the windows. For counts of signatures [`threeOf`](../shared/quorum/lean/Adaptive/ManyTDef.lean) puts the three solvers of section 3.5 around them.
- *First bytes of Make revealed.* [`redS`](../shared/quorum/lean/Adaptive/SeedDef.lean) and [`redTS`](../shared/quorum/lean/Adaptive/SeedDef.lean) are `redA` and `redTA` over [`mlkemS`](lean/Adaptive/Seed.lean), whose secret key is the seed $`(d, z)`$. They rename commands and answers ([`tR`](../shared/quorum/lean/Model/AN/Defs.lean), [`tT`](../shared/quorum/lean/Model/AN/Defs.lean), [Kem](../shared/quorum/lean/Model/AN/Kem.lean)). At a corruption they form the decapsulation key from the seed, and put seed and hedge before the secret ([`tap`](../shared/quorum/lean/Adaptive/SeedDef.lean)). All below is unchanged, the step to IND-CCA included. The work is one key generation of ML-KEM for a corruption, and one for a decapsulation unless the key is kept.

### 3.2 Sealed layer and symbols

The simulator [`sstepA`](lean/Model/AR/SimX.lean) over [`implSA`](lean/Model/AR/SimX.lean) runs [`sctrl`](../shared/quorum/lean/Model/AR/SimR.lean). Its parts SimA, SimB, SimH and SimR are those of section 2.2 on the store described below, except that `agreesS` reads the values of symbols. At a corruption it asks the game below for the party's streams and shares, and enters the planned streams and blocks that touch the party ([`plansOf`](lean/Model/AR/SimX.lean), [`teachO`](lean/Model/AR/SimX.lean)). It computes the true text of each sealed message of the party that still waits ([`trueMsg`](lean/Model/AR/SimX.lean), [`truePsi`](lean/Model/AR/SimX.lean)), drops the party's places ([`purge`](lean/Model/AR/SimX.lean)) and lets the store give values to symbols. Then it sends the tags under keys that now have a value, each after the ideal step that an opening requires ([`before`](lean/Model/AR/SimB.lean)). A credit of 255 tags for each command bounds these tags. A second `corrupt` asks nothing below, and frees the key of the party if no process has read it ([`Unread`](../shared/quorum/lean/Model/AX/Game.lean)). The adversary `kemA` does the same.

The work has three parts: one pass over the plan of each process of a run in which the party has a place; one fetch (up to 10,668 look-ups in a batch and 21,164 in a resharing) and one step of a party for each waiting message; and each tag once for each sum that awaits it. The shares that a waiting message reads are formed once for each session, place and set of keys, and clones share them.

In the store ([`boxL`](../shared/quorum/lean/Model/AK/BoxX.lean) over [`boxX`](../shared/quorum/lean/Model/AK/BoxX.lean) and [`kemX`](../shared/quorum/lean/Model/AK/BoxX.lean)) keys stay symbols, beside ML-KEM keys of the simulator's own and a log of coins. At a corruption ([`corruption0`](../shared/quorum/lean/Model/AK/BoxX.lean)) it draws the hedge and the values under it, and forms the value of each pair key that has no closed ciphertext left from two answers of its own. A call under such a value goes to the symbol. Later pair keys toward the corrupted party are formed by value, unless it forwards a closed ciphertext. The work is look-ups by symbol, value and handle, and two answers and two calls of ML-KEM for each pair key (four toward a claimed key).

The game over ideal channels keeps one copy of each committee for each run ([`wide`](../shared/quorum/lean/Model/RO/Stmt2.lean)). There a corruption ([`ctrlA`](../shared/quorum/lean/Model/AL/Game.lean)) acts on all copies of a committee, by a test on numbers and never by a list, and names the places and stored shares that it reveals. This is one scan of runs, processes and log.

### 3.3 Engines and patches

The simulator [`simE`](lean/Model/AB/SimE.lean) ([`simQ`](lean/Model/AB/SimE.lean)) is `sim` on engines that fix all outputs at the first pass of the commit point ([EngV](../shared/quorum/lean/Model/AB/EngV.lean)). For the guessed key generation and the runs that descend from it, it names the visible parts of the sharings (the calls `share` and `ready`) and takes entries from below. At a corruption it also takes the shares and pair values of the place ([`asks`](lean/Model/AB/SimE.lean)), patches the table of each run of the committee ([`moves`](lean/Model/AB/SimE.lean)) and reveals the party's part of it. It interpolates once for each run, in a resharing when the keys are first read and at the first pass, and at one place for each corruption. The test `FitS` on 128 places is run on the honest holders, once for each run, and a later pass of a resharing compares its opened sum only. There is one patch for each run and corruption.

A patch ([`moves`](lean/Model/AM/Moves.lean): [`moveKE`](lean/Model/AM/Moves.lean) for key generation, [`movePE`](lean/Model/AM/Moves.lean) for a batch, [`amtZ`](lean/Model/AM/Moves.lean) for a resharing) adds to the streams between the remaining honest places the amounts that give the corrupted place its share and keep all that was sent. It fills the elements of the batch check, spreads amounts over the dealers by Lagrange coefficients that are written out, adjusts pads, and swaps the parties that round. The definitions are in the files Moves, KDefs, KMove, PDefs, Round, EngS, Defs, RDefs, RField and Star of `Model/AM`. A patch runs `chkOf`, `forms`, `showU`, `terms`, `dAmt`, `spread` and `cmb` of `Model/PE`, `PP` and `PR`, which no static solver runs. The definitions `XK`, `moveP`, `coreAmt` and `amt` in these files use chosen inverses and are not reached. A patch costs about two honest runs of all places. This takes the folds of the check run as in section 2.8, on the table before the patch, and these values computed once in a patch: shares, `terms`, `forms`, `els`, the fills (`fillP`, `fillQ`, `fillW`), `negc`, `gX`, `gR`, `wide`, `vC`, `ell`, `cols` and powers of coins.

### 3.4 Online phase

In place of `twoOf` stands [`twoS`](lean/Model/AW/Eta.lean), which is [`dealt`](lean/Model/AW/Share.lean) around [`etaOf`](lean/Model/AW/Eta.lean). It holds sharings of 0, the tables of pair values, and a table of its own for $`H`$ on inputs of 52 bytes with a first byte below 255. An entry is the linear form on the visible share plus the opened value times $`\ell_C`$, and closed strings are uniform. At a corruption it adds explicit stand-ins, and programs $`H`$ under the owner's keys so that each string decrypts to its text. The work is $`f`$ products, and one stand-in for each corruption, for each value that is read; up to 902 blocks for each phase of the owner; and one product $`\mathbf{A}\mathbf{z}`$ for each opened nonce. Below it, [`koAll2`](../shared/quorum/lean/Model/AG/Tail.lean) guesses the key generation and runs `ko2` as in section 2.3.

For the claim on shares, [`advH`](../shared/quorum/lean/Adaptive/URedDef.lean) and [`simS`](../shared/quorum/lean/Model/AS/SimS.lean) name the holder and note messages and the guess. At the end the reduction corrupts further points until $`f`$ are known, interpolates, tests the two candidates of section 2.4 and signs with the nonce 0 ([`guessedA`](../shared/quorum/lean/Model/AS/Stmt.lean), [`simX`](../shared/quorum/lean/Model/AS/GDefs.lean)). This costs $`f`$ corruptions, once, and what they write is never read.

### 3.5 Counts of signatures

For more signatures than requests, [`pack`](../shared/quorum/lean/Adaptive/ManyDef.lean) joins the signatures to one string, and [`koAllM`](lean/Model/PM/Defs.lean), [`koM`](lean/Model/PM/Defs.lean), [`funM`](lean/Model/PM/Defs.lean), [`srv`](lean/Model/PM/Defs.lean) and [`playM`](lean/Model/PM/Defs.lean) take the place of `koAll2`, `ko2`, `serveS` and `serve`. They guess the key generation, plant $`\mathbf{A}`$ and ask for $`\mathbf{t}`$ at the shift. They draw the 32 records of a batch as in section 2.3, and stop if the values of one record give a challenge twice. At a phase they draw the late shifts, stop at a point that has a value, program the values of the first accepting record if all earlier places were rejected with a pair of challenges, and ask $`H`$ at all other points. This adds 32 runs of SampleInBall for a record, and at most 98 queries for a request.

At the end [`endM`](lean/Model/PM/Defs.lean) and [`pickM`](lean/Model/PM/Defs.lean) look for the point of each signature among the programmed ones ([`tags`](lean/Model/PM/Defs.lean)). A signature at another point gives `solOf`. Otherwise two signatures of one list ([`meet`](lean/Model/PM/Defs.lean)) give their difference less the offsets ([`sisOf`](lean/Model/PM/Defs.lean)). The three solvers [`distM`](lean/Model/PM/Defs.lean), [`solveM`](lean/Model/PM/Defs.lean) and [`sisM`](lean/Model/PM/Defs.lean) test the output or hand it on. The work is one ranking for each programmed list, and one $`\mathbf{w}_1`$ and two look-ups for a signature.

For two signatures with one $`\tilde{c}`$, [`sisOne`](lean/Model/PM/Defs.lean) guesses the key generation, plants $`\mathbf{A}`$, draws the key itself, runs [`fun3`](lean/Model/PF2/Defs.lean) on true late coins and outputs the difference of the two signatures, at the work of one signer with the whole key.

### 3.6 ML-KEM and the guess of the corrupt sets

The adversary against ML-KEM with openings ([`kemA`](../shared/quorum/lean/Model/AX/Stmt.lean), [`kemProgA`](../shared/quorum/lean/Model/AK/Stmt.lean), [`slotsBy`](../shared/quorum/lean/Model/AK/Stmt.lean), [`runN`](../shared/quorum/lean/Model/AK/BoxN.lean), [`boxN`](../shared/quorum/lean/Model/AK/BoxN.lean)) runs $`\mathcal{A}`$ and the parties of the model with its own secrets, on a store with symbols for hedges, draws and pair keys. It hands on Enc, Dec and Open, and tests each call for a pair key that comes under plain bytes. It stops at a win, a clash of ciphertexts, a value of a symbol that was already used as a key, a cap or a `cut`. It runs no final test and decides no premise but `setupOf`. The work is one step of a party. For consistency, shares, disputes and shares sent in phases, [`advS`](../shared/quorum/lean/Adaptive/URedDef.lean), [`advH`](../shared/quorum/lean/Adaptive/URedDef.lean), [`advN`](../shared/quorum/lean/Adaptive/NDef.lean), [`advAl`](../shared/quorum/lean/Adaptive/AlRedDef.lean), [`advPt`](../shared/quorum/lean/Adaptive/AlRedDef.lean) and [`reduceL`](../shared/quorum/lean/Adaptive/LkRed.lean) are `kemA` around `redA`, with at most 128 further commands.

The step to IND-CCA, [`ccaA`](../shared/quorum/lean/Model/AK/CcaDef.lean), plants the challenge at key number $`u`$ and ciphertext number $`t`$, and says *real* when a test names its key. When the holder of key $`u`$ is corrupted, it hands out a key of its own and goes on. The replay then runs on a foreign key, which changes no running time, since secrets steer no loop. It tests no failure of decapsulation. A stop, or a decapsulation of the challenge before it is planted, says *random*. The work is one or two calls of ML-KEM.

For the guess of the corrupt sets, [`hold`](../shared/quorum/lean/Adaptive/GuessRed.lean), [`held`](../shared/quorum/lean/Adaptive/GuessRed.lean) and [`heldQ`](../shared/quorum/lean/Adaptive/GuessRed.lean) take one choice of sets. They keep secrets, stored shares and stores of the parties of this choice, run the moves of these parties on the code, with queries through `askR`, and strike keys as the game does. For each admitted move of such a party, repeats included, they note one waiting Claim. The claims of a committee are sent before the next admitted start, of a batch too, by another party that names it ([`Due`](../shared/quorum/lean/Adaptive/GuessRed.lean)), and a repeated claim asks nothing below `red`. Other moves pass on with the number of the process shifted, and new stored shares are read off the leakage of the answer ([`wrote`](../shared/quorum/lean/Adaptive/GuessRed.lean)). Joins are tested on a list of names. A corruption is answered from the own state, and the reduction stops if a party outside the choice is corrupted. Below stand the static reductions, where `setupOf` passes by [`Pick.Ok`](lean/Adaptive/Guess.lean). The work is one call of the code and one claim, amortized, or one pass over the answer.

### 3.7 Total

*Values that are never read,* and so are to be built lazily: `draw` and `probe` in `slotsBy`, the first two arguments of `spy` in [`table`](lean/Model/AW/Eta.lean), the leak and the move `shiftU` in [`plain`](lean/Model/AW/Share.lean) (with `coef`, which is defined by choice), `lawK` in [`act1`](lean/Model/AB/SimE.lean), and `End.ver` and the sizes of committees in `simE`. All else is run by value, with uniform draws made lazily and logged. The wrapper `twoS` tests no sizes, so its counts hold with `simE` as its caller.

*Scans of lists* stand for look-ups with an index. Examples are `Unread`, `shed`, `named`, `labelL`, `firsts`, `plansOf`, `purge`, `placesOf`, `due`, `Due`, `shift`, `Vouched`, `lowW`, `cutS` and the guards of `boxX`.

*States that are functions* (the families of committees with their corrupt sets, the streams `Om` after patches, and families of shares) cost $`2^J`$ steps and more after $`J`$ corruptions, as written. A solver keeps one table for each committee, which all its copies read, and one for each run and family of shares, and updates them in place. It indexes batches by sharing, and by committee the waiting claims of `hold` (up to $`n`$, read at starts only). It computes once the product $`\mathbf{A}\mathbf{z}`$ in [`fakeB`](lean/Model/AW/Share.lean), when the nonce is opened, the products $`c\mathbf{t}`$, [`Plant.at`](lean/Model/PM/Defs.lean) and, for a start, the test of admission in `Due`. A value that a term has named keeps the value of that moment. Outputs, entries of round 24 and known parts (the fields `A`, `F`, `lead` of [`LR`](../shared/quorum/lean/Model/AB/EngV.lean), and `V.a`, `kn`, `xk`, `vq`, `live`, `vt`) are computed for all holders at the first pass, and on the old side of a resharing when the keys are first read. Observations (`see`, `Data`) are computed for all places when the test values open, and stand-ins at the corruption.

*Tables and tests.* [`Us`](lean/Model/AW/Fun.lean), [`Lt`](lean/Model/AW/Fun.lean), [`Raw`](lean/Model/AW/Fun.lean) and the pool of `sisOne` are uniform tables. They, and the parts that a corruption reveals, are read entry by entry. The one test on functions is that of section 2.7, and it passes, since all waiting texts under a symbol are one object. Challenges are compared by 256 coefficients. All new classical tests are on finite data: [`Count`](../shared/quorum/lean/Model/PM/End.lean) in [`forgedN`](../shared/quorum/lean/Model/PM/End.lean), for one, counts distinct pairs of run and items among the entries that were sent. The family of committees and the guessed sets must be quick to read. No budget is stated for classical distinguishers and solvers of MSIS, which keep $`H`$ themselves. No draw is conditioned, and only lists of under $`2^{14}`$ entries are searched (`cell1`, `coinC`, `lowQ`, and `epz`, `jz` once in a patch).

*Time.* A run is patched once for each corruption in its committees after its first pass, also if the party has no place in it, and the old side of a resharing from the second reply on. Let a run be patched $`j`$ times, so $`j \le f`$, or $`j \le f + f'`$ in a resharing. A lattice solver then takes the time of $`\mathcal{A}`$, $`O(\hat{q})`$ look-ups and about $`2j + 6`$ honest calls for each call, amortized: four as in section 2.8, one for the replay, one for the waiting messages and two for each patch. That is 258 at most. One corruption pays for all runs of its committee, so their tables and transcripts are kept at least until $`f`$ parties are corrupted. A batch has under $`2^{34}`$ such values (pads, transcripts and deals), memory is of the order of time, and stores are copied by page. The adversary against ML-KEM takes about three calls for each call, and on binaries each count grows by one. The time of $`\mathcal{A}`$ is taken over all answers that it can receive. Calls of a phase patch nothing, and pay $`2f`$ products for a value at its first read.

Under a guess of the sets, a move costs one call and one claim for a party of the choice, and four calls otherwise. Corruptions do not count in $`n`$, and cost a look-up and the values that they reveal. The quantum solvers are those of section 2.6, at $`n`$ moves and $`q_H + 2^{31}n`$ queries.

## 4. ML-DSA-87

The wrappers of [quorum-87](../quorum-87/README.md) are the same, except that `red` gives no command for a request on an empty $`M'`$. These numbers change.

| | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| blocks of an encrypted response | 61 | 85 |
| blocks of the strings of a phase | 902 | 1,046 |
| blocks of 16 bytes in `Big` | 59,136 | 80,640 |
| products in `Part.mixed` for a batch | $`4.1 \cdot 10^9`$ | $`7.6 \cdot 10^9`$ |
| factor in the terms for streams of the verifier | $`2^{-400}`$ | $`2^{-528}`$ |
| distance of a sampler for a draw; what it adds | $`2^{-274}`$; under $`g\,2^{-195}`$ | $`2^{-340}`$; under $`g\,2^{-261}`$ |
