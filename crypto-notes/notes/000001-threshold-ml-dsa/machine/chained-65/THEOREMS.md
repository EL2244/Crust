# Theorems on chained Moulin

Listed here are the Lean theorems on the two programs for [chained Moulin](../../specs/moulin-quorum.md#11-chained-moulin) and on their binaries, each under its Lean name and with its premises, bound and limits. The programs are the ones in this folder (ML-DSA-65) and in [chained-44](../chained-44/README.md) (ML-DSA-44), both on [the lighter layer](../../specs/moulin-lighter-layer.md). Both use the same game, and their theorems have the same names and form. A statement that names no folder is true of both, with the constants of Table 1. Throughout, corruption is static.

[The proof](../../proofs/moulin-quorum.md#10-chained-moulin) derives the bounds on forgery, keys and shares and works out their terms, while [the proof on binaries](../../proofs/machine-code.md) covers the step down to machine code. The bounds are given in terms of the advantages against the underlying problems, with no security level claimed for these forms ([Table 15 of the margins](../../security/margins-games.md#forms-with-no-row-of-their-own)). D1 to D10 refer to the duties in [RULES.md](RULES.md). Should this page and a Lean statement disagree, the statement is authoritative.

The listing covers the theorems whose axioms the modules below print, plus further lemmas, all named in [claims.txt](../claims.txt): 250 in chained-65 and 239 in chained-44. They rely on no axioms other than `propext`, `Classical.choice` and `Quot.sound`; none of the statements counts processor steps. The file [claims.lock](../claims.lock) holds a hash of each statement with its definitions. An *argued* step is carried out on paper, and a claim made *by reading* is based on the text of definitions or code. Lean proves neither.

| Module | Sections | Namespaces |
|-|-|-|
| Moulin/Check ([65](lean/Moulin/Check.lean), [44](../chained-44/lean/Moulin/Check.lean)) | 1, 2 | `Threshold.Moulin`; printed text in `Threshold.MoulinProg`; `asm_valid` and `entry_closes` in `Threshold.JPf` |
| MoulinBinary/Check ([65](lean/MoulinBinary/Check.lean), [44](../chained-44/lean/MoulinBinary/Check.lean)) | 3 | `Threshold.Moulin.On` |
| [StepsChained/Check](../shared/chained/lean/StepsChained/Check.lean); [StepsChained/Hidden](lean/StepsChained/Hidden.lean) (65 only) | 4 | `Threshold.Moulin.Free`; `callee`, `call_events_gives`, `call_events_noCoin`, `chosen_sameLaw` and `SameLaw.*` in `Threshold.Processor` |
| [Honest/Check](../shared/chained/lean/Honest/Check.lean) | 5 | `Threshold.Moulin.Hon`; `trueK`, `trueP` and `engR` in `E2E.Hon` |
| [MoulinBinary/CcaEnd](lean/MoulinBinary/CcaEnd.lean), [Witness](../shared/all/lean/MoulinBinary/Witness.lean), [Forms](../shared/all/lean/MoulinBinary/Forms.lean), [Controls](../shared/all/lean/MoulinBinary/Controls.lean) | 1, 3 | `Threshold.Moulin.On`; `kem_cca` in `Threshold.Moulin`; `Threshold.Processor.Control` |
| [Caller/Check](../shared/chained/lean/Caller/Check.lean), [CallerBinary/Check](../shared/all/lean/CallerBinary/Check.lean) | 8 | `Threshold.Caller`, `Threshold.CCode` |
| [Moulin/Loses](lean/Moulin/Loses.lean), [Honest/Plays](lean/Honest/Plays.lean) | 1, 5 | `Threshold.Moulin.Control`; `Threshold.Moulin.Hon` |
| modules `Contains*`, `Loses*`, `Signs`, `Lax`, `Forks`, `Echo`, `Toy` and `KeepsSure` ([list](#controls-of-the-game)) | 1, 3, 4, 5 | `Contains`, `Test`, `Toy`, `Unsound`, `Forks`, `Hon` and `Hon.Bin` under `Threshold.Moulin`; `calm_apart` and `not_calm` in `Threshold.Moulin` |

The lemmas named individually are `E2E.S2.Sp.reads` (section 1) and `Sm.Gauss.table_is_floor` ([Model/Smooth/GaussReal](../shared/all/lean/Model/Smooth/GaussReal.lean)), which shows that the table for Gaussian draws has [the entries that the specification defines](../../specs/moulin-signing.md#21-discrete-gaussians). For chained-44 there are two more: `Lighter.blockA44p` ([Model/Lighter/Blk](../chained-44/lean/Model/Lighter/Blk.lean)), the bound of the layer on one block, and `LK.testSum_iff` ([Model/LK/Test](../chained-44/lean/Model/LK/Test.lean)), which says that the two opened sums decide the key test.

Modules go by their path inside a lean/ folder, located in the program's folder or in [shared/](../shared). Unless another folder is named, a link targets the module that chained-65 uses. The same module names recur in chained-44, in its lean/ or in the shared folders that claims.txt lists.

**Notation.** A committee consists of $`N`$ parties with a threshold $`T`$ and a degree $`f`$. The adversary issues $`q_H`$ hash queries, each on one block of 64 bytes, and makes $`n`$ other moves. These include $`k`$ Make moves, $`r`$ starts of key generations and resharings (the *key runs*), and $`g`$ starts and clones of key generations, counted separately for each party. The count $`\hat{q}`$ also takes in the queries of parties and simulator. The Lean names of $`q_H`$ and $`\hat{q}`$ are `q` and `all`. Advantages are written $`\varepsilon_{\rm M}`$ for MLWE, $`\varepsilon_{\rm S}`$ for SelfTargetMSIS and $`\varepsilon_{\rm K}`$ for ML-KEM-768, and $`\gamma`$ is the largest probability of any one ciphertext.

| | chained-65 | chained-44 |
|-|-|-|
| $`\eta`$; $`\zeta`$ of SelfTargetMSIS | 4; 724,481 | 2; 350,209 |
| $`L`$; $`L_Q`$ | 1.52; 1.54 | 1.35; 1.37 |
| $`\beta`$ | $`2^{-195}`$ | $`2^{-131}`$ |
| $`\delta_0`$ | $`2^{-200}`$ | $`2^{-278}`$ |

**Table 1.** Constants of the bounds in section 1.

## 1. Forgery, keys and shares

### The game

[The game](lean/Moulin/Game.lean) has a family of committees, fixed ahead by number, each with $`1 \le f`$, $`2f + 1 \le T \le N \le 128`$ and at most $`f`$ corrupt parties, also fixed ahead. The adversary is the network and the coordinator. It has honest parties make their keys and names the keys of corrupt ones, once for each party and as any bytes of the length of a key. It starts key generations, batches and resharings at honest parties, chooses all inputs and all coins of runs, and clones processes between calls. For each name it may load the newest stored share that a party ever wrote. Descriptions of committees and stored shares come from the game, and a new party joins only on a name that an honest party has written. A call runs whole. The adversary sees its leakage, the values that it reveals, and the public parts of stores and replies. SHAKE128, SHAKE256 and cSHAKE256 are random oracles.

A message $`M'`$ is *signed* under $`\mathsf{pk}`$ if all honest parties of a set of $`T`$ or more have answered a request on it (by the entry `begin`, which is the approval) under this key, in batches whose signers are this set. TS-UF-4 of [Bellare, Tessaro and Zhu, 2022](https://eprint.iacr.org/2022/833) is similar but asks for one request, while here the answers may lie in different phases and batches.

A party is *forked* in a session if it has two processes there on equal coins, each of which has answered after calls that the other has not taken. A session *has no good party* (`NoGood`) if all its honest parties have joined and each honest signer is forked. For a batch this counts only with $`T`$ or more signers, and in a key run each honest party of the run must be forked. The proof calls such a session broken.

The adversary wins by a fault, or by a call that breaks the order commit, reply. While every session has a good party, it also wins by a signature that Verify_internal accepts, or on which a bounded stream runs out, under a key that a key generation has reported at an honest party and on an $`M'`$ that is not signed.

By `hits` ([Moulin/Hits](../shared/chained/lean/Moulin/Hits.lean)), a session with no good party needs $`T`$ or more parties of one committee whose honest ones are each cloned or started on repeated coins. By `said_kept` each move keeps the premise of `hits`, and the induction over a play is argued.

### Forgery with classical queries

The small terms are `seeds` and `delta` in [Moulin/Stmt](lean/Moulin/Stmt.lean):

```math
\begin{aligned}
\sigma &= \hat{q}(n+1)\,2^{-318} + (n+1)^2 2^{-300}, \\
\delta &= \delta_0 + \hat{q}\,2^{-252} + n\hat{q}\,2^{-362} + \hat{q}^2 2^{-505} + \bigl(kr(kr + 2^9 n) + n\hat{q}\,2^{-237}\bigr)\gamma .
\end{aligned}
```

`secure`: let $`q_H \le 2^{120}`$, let $`n \le 2^{59}`$, and put $`\hat{q} = q_H + 2^{33}(n + 1)`$. The adversary wins with probability at most

```math
1.05\,\bigl(g\,(L(\varepsilon_{\rm M} + \varepsilon_{\rm S}) + \beta + \sigma) + \varepsilon_{\rm K} + \delta\bigr),
```

for explicit reductions (`reduction` in [Moulin/End](../shared/all/lean/Moulin/End.lean)). The solver of SelfTargetMSIS asks at most $`\hat{q}`$ queries, and the adversary against ML-KEM-768 makes at most $`2^9 n`$ encapsulations and decapsulations.

MLWE and SelfTargetMSIS have the parameters of the ML-DSA set at hand. They are defined in [Model/Problems](lean/Model/Problems.lean). SelfTargetMSIS has two oracles here: the solver reads the table of SampleInBall, the second oracle, with no count. No theorem of these folders ties this form to the one with one oracle.

The advantage $`\varepsilon_{\rm K}`$ ([Moulin/Kem](../shared/chained/lean/Moulin/Kem.lean)) is the gap between true keys and uniform keys that the receiver reads back, for $`k`$ key pairs and $`r`$ ciphertexts to each. It contains the failures of decapsulation, whose rate no theorem here bounds. [Barbosa et al., 2025](https://eprint.iacr.org/2025/1562), Table 1, give two heuristic rates and a far larger one, proved for a model with ideal sampling, plus MLWE terms. The bound $`\gamma`$ on the chance of each ciphertext under each generated key is a premise (`Spread`). Its best possible value is $`2^{-256}`$, and no value is proved for it: the lemma for ML-KEM over random tables in [the proof on the sponge](../../proofs/sponge.md#2-ml-kem-over-random-tables) does not reach these folders. A sponge is no random oracle, and the difference adds a term outside the theorems, so figures and caps hold for oracles only.

The lemma `kem_cca` ([Moulin/CcaJoin](../shared/all/lean/Moulin/CcaJoin.lean)) ties $`\varepsilon_{\rm K}`$ to IND-CCA. Let decapsulation fail with chance at most $`\delta_{\rm K}`$, a further premise. In each bound with $`\varepsilon_{\rm K}`$ this term can then be replaced by a sum of $`kr`$ advantages against IND-CCA, each with one key and one challenge, plus $`kr(\delta_{\rm K} + (r + 2^9 n)\gamma)`$. Each of these adversaries decapsulates at most $`2^9 n`$ times. `On.secureCca` has the bound of `secure` in this form, on the binaries (section 3), with this count and the count of queries of the solver.

At ML-DSA-44 the term $`g\beta`$ of the signing layer is close to the security level. Under the factor 1.05, $`g\,2^{-131}`$ passes $`2^{-128}`$ from $`g = 8`$ on, and the term $`g\,2^{-130}`$ of `secureQ` from $`g = 4`$ on. Since $`g`$ counts parties and stopped runs, one key generation among 25 or 128 parties gives about $`2^{-126}`$ or $`2^{-124}`$. A search among the $`2^{192.8}`$ challenges is included in $`\varepsilon_{\rm S}`$. Priced at $`\hat{q}\,2^{-192.8}`$, it passes the term of the layer from $`\hat{q} = 2^{62}`$ on, a count that $`2^{29}`$ moves reach without any query of the adversary. At the price given below for quantum queries it passes the term of `secureQ` by $`q_H = 2^{31}`$.

### Forgery with quantum queries

`secureQ` ([Moulin/QStmt](lean/Moulin/QStmt.lean), [Moulin/EndQ](../shared/all/lean/Moulin/EndQ.lean)) is the same game for quantum adversaries that call the three functions in superposition, one block for each call. Registers are finite and amplitudes rational. [A theorem](../../../000222-security-games-against-vcvio/Games/N000001/Machine.md) carries the bound to programs with complex amplitudes that call the oracle in one fixed way, up to any $`\varepsilon > 0`$. For the binaries this step is not proved. Parties and moves stay classical. The statement takes the adversary against ML-KEM as the classical program that computes its chances, and by reading $`\varepsilon_{\rm K}`$ is then the advantage of a quantum adversary. Let $`q_H \le 2^{120}`$ count both kinds of query, let $`n`$ be within its cap, and put $`\hat{q} = q_H + 2^{32}(n + 1)`$ and

```math
\begin{aligned}
\sigma_Q &= \hat{q}^3 2^{-509} + n\,2^{-196} + n\hat{q}\,2^{-259} + (n+1)\hat{q}^2 2^{-309} + (n+1)^2 2^{-299}, \\
\delta_Q &= \delta_0 + \hat{q}^2 2^{-245} + \hat{q}^3 2^{-372} + \bigl(kr(kr + 2^9 n) + n\hat{q}\,2^{-236}\bigr)\gamma .
\end{aligned}
```

The bound is

```math
1.05\,\bigl(1.05\,g\,(L_Q(\varepsilon_{\rm M} + \varepsilon_{\rm S}) + 2\beta) + g\,\sigma_Q + \varepsilon_{\rm K} + \delta_Q\bigr),
```

where `deltaQ` in Lean is $`g\sigma_Q + \delta_Q`$. The lattice solvers are quantum and call $`H`$ at most $`\hat{q}`$ times. At most $`q_H`$ of these calls are in superposition. The solvers work relative to two further random tables. The bound holds on all domains of these tables that are large enough (`Large`), and the two lattice advantages are means over the tables. The statement does not count their uses, which the lemma `E2E.S2.Sp.reads` ([Model/S2/SpCountT](../shared/all/lean/Model/S2/SpCountT.lean)) bounds in the typed model, nor those of the tables of ExpandA and SampleInBall and of the *pads*, the strings from which the streams of ExpandA are formed (one use for each call). With tables made from functions of bounded independence and lists that are read in each call, a solver takes $`O(\hat{q}^2)`$ steps by reading. Past the time of a direct solver, the bound speaks of queries only.

The search among challenges, of which there are $`2^{225.3}`$ at ML-DSA-65 and $`2^{192.8}`$ at ML-DSA-44, makes the bound trivial before the cap on $`q_H`$. Putting $`4q_H^2`$ over this number for $`\varepsilon_{\rm S}`$, as [the margins](../../security/margins.md#five-cost-models) price a search with no bound on depth, makes the bound exceed 1 from $`2^{112}`$ and $`2^{96}`$ queries at $`g = 1`$, from $`2^{109}`$ and $`2^{93}`$ at $`g = 25`$, and from $`2^{107}`$ and $`2^{91}`$ at $`g = 2^{10}`$ ([Table 4 of the proof](../../proofs/moulin-quorum.md#10-chained-moulin)). This price is an upper bound on a search's chance, and a nearly tight one: with the challenge fixed and no hints, Grover's search over $`\mathbf{z}`$ forges after a single key generation in roughly $`2^{115}`$ and $`2^{98}`$ calls ([computed](../../code/calc/terms/moulin_quorum.py)).

The small terms alone end the bound later. At $`q_H = 2^{120}`$, $`g = 1`$ and $`\gamma = 2^{-256}`$, the terms $`g\sigma_Q + \delta_Q`$ weigh about $`2^{-4.9}`$ under the factor 1.05. At the cap on $`n`$ they alone make the bound trivial once $`g`$ reaches around 940.

The bound has no term for the sponge. The bound on indifferentiability of [Alagic et al., 2025](https://eprint.iacr.org/2025/731) gives nothing at these counts. [That of note 000012](../../../000012-pq-zcash/notes/quantum-proofs/sponge-quantum-indifferentiability.md#1-statement) reaches them at capacity 512, and it does not cover SHAKE128 beside SHAKE256 on one permutation.

### The clock

`secureT` and `secureTQ` ([Moulin/Clock](lean/Moulin/Clock.lean), [Moulin/ClockQ](lean/Moulin/ClockQ.lean)) give the bounds of `secure` and `secureQ` in a game with a clock. A start reads the number of the period from the clock and appends it, as 8 bytes, to the 64 bytes of its coins, and a process takes no call after its lifetime. Period (1 or more) and lifetime are whole ticks, and the time stays below $`2^{64}`$ ticks. Corrupt parties stay fixed and at most $`f`$, so a party that is corrupted or read later counts among them in all past sessions and windows too (D7).

The play is *calm* (`Calm`) if in each sliding window as long as the longer of period and lifetime at most $`2f`$ parties of a committee are corrupt or act in a second process, which is a clone or a start on repeated coins. This count stays $`2f`$ where $`T \gt 2f + 1`$, and all calls on a second process within its lifetime count, refused ones too. The bounds hold if the play is calm or every session has a good party. Over time all honest parties may therefore have processes cloned and not read (whole machines fall under D8), or repeat the coins of runs. In one window the premise tolerates for certain only $`f`$ such parties of a committee, also while none is corrupt yet. A batch lives one lifetime, and a longer lifetime widens the window.

### Consistency and shares

Both statements take classical queries, no clock and the counts of `secure`.

`sure` ([Moulin/Sound](lean/Moulin/Sound.lean)): except with probability at most $`1.05\,(g\,2^{-146} + \varepsilon_{\rm K} + \delta)`$, no call faults or breaks the order commit, reply, and the following holds while every session has a good party. Stored shares of one name hold one key, and one share at each party. Each key was written by a key generation, and one session of it gives one key. After a report of a name by an honest party, each honest party of that committee has a stored share of this name. These hold $`\mathsf{pk}`$, $`\mathbf{t} = \mathbf{A}\mathbf{s}_1 + \mathbf{s}_2`$ and shares on polynomials of degree at most $`f`$ of one $`\mathbf{s}`$ with entries in $`[-\eta, \eta]`$ that passes the key test of the layer. A resharing keeps the key and, between reported names, the secret.

`hidden` bounds the chance that the adversary causes a fault or, while every session has a good party, outputs a whole share of $`\mathbf{s}_1`$, modulo $`P`$ or $`q`$, from a stored share of an honest party. It is silent on parts of a share and on other secrets.

- In chained-65 ([Moulin/Hidden](lean/Moulin/Hidden.lean)) it covers stored shares whose name an honest party of their committee has reported, and the bound is that of `secure` plus $`1.05\,(g\,2^{-146} + n\,2^{-249})`$.
- In chained-44 there is no such theorem. At ML-DSA-65 a found share gives the reduction a forgery, the signature with the nonce 0. At ML-DSA-44 the product $`39 \cdot 4096`$ exceeds $`\gamma_2`$, so this signature can need hints, and at most 80 of them are certain only under a condition on $`\mathbf{t}`$ over all challenges, for which we have no quick test. Nothing is proved there on the secrecy of shares beyond what `secure` implies.

### Controls of the game

The controls in [Moulin/Loses](lean/Moulin/Loses.lean) show that the game can be won. Take a machine that runs the program but reports, at the start of a key generation, the key with $`\mathbf{t}_1 = 0`$, under which all can sign. By `fixedKey_loses` and `fixedKey_succ` it loses with chance 1 and with no fault, in each family with an honest party, and by `fixedKey_large` at 17 of 25 with eight corrupt parties. The play takes three hash queries and $`2N + 1`$ other moves, $`N`$ of them Make and one the start of a key generation, and the counts $`n`$, $`k`$, $`r`$ and $`g`$ admit no smaller numbers (`forger_budget`). By `moves_act` and `timed_act`, clones and calls act on the machine and show its events but for secret parts, a process takes calls within its lifetime, and an end that wins with no clock wins with it. Further controls cover the other games.

- [Moulin/Contains](lean/Moulin/Contains.lean), [MoulinBinary/Contains](lean/MoulinBinary/Contains.lean), [StepsChained/Contains](lean/StepsChained/Contains.lean): the statements with a clock and with quantum queries bound each static classical play with the same budgets. With a clock this holds on coins that end in eight zero bytes, with no tick, and for `secureT` on the program also on coins dated by the clock within one lifetime. By [Moulin/ContainsLoses](lean/Moulin/ContainsLoses.lean) the machine with the known key loses these games with chance 1, and its twin, whose key generation reports nothing, does not lose to the same play. [Moulin/ContainsMore](../shared/all/lean/Moulin/ContainsMore.lean) shows what these games add: at a calm end the verifier decides with no premise on sessions, ticks only move the time, and a call in superposition reads the oracle of the game. No play is shown that is calm and has a session without a good party. Since, by a paper argument, the program has none up to a guessed nonce, the clock changes the premise and adds no win.
- [Honest/Lax](lean/Honest/Lax.lean): a program that takes a request at one signer with no approval loses, and the true program does not give the replies of this play. This is for one oracle with nobody corrupt and states no chance. A key generation that reports, ready signers and the conditions of `honest_signs` are premises, and no theorem gives an instance of them.
- [Moulin/LosesSure](lean/Moulin/LosesSure.lean), [Moulin/KeepsSure](../shared/all/lean/Moulin/KeepsSure.lean): a program that stores and reports what it is told loses the game of `sure` on one play per clause, and does not lose on twins of these plays. Each start in these plays gives a secret store of no bytes, and on such plays the true program stores no share and loses with chance 0 (`code_refuses`, `plays_refused`). The plays therefore test the game rather than any share that the program writes.
- [Moulin/LosesHidden](lean/Moulin/LosesHidden.lean), [MoulinBinary/LosesOn](lean/MoulinBinary/LosesOn.lean) (not in chained-44): a small program that reveals a stored share loses with chance 1 and no fault, also where it answers in place of the binary, and a twin without the flaw has chance 0 on the same play. By reading, the starts of this play also give secret stores of no bytes.
- [Moulin/Forks](../shared/chained/lean/Moulin/Forks.lean): on states written by hand a session is broken or a message signed, and is not if one condition fails.
- [Moulin/Small](../shared/chained/lean/Moulin/Small.lean): the small terms sum to at most $`2^{-186}`$ for classical and $`2^{-116}`$ for quantum queries at $`q_H = 2^{64}`$, $`n = 2^{30}`$, $`kr = 2^{20}`$, 16 key generations and $`\gamma = 2^{-256}`$, and to $`2^{-130}`$ and $`2^{-4}`$ at $`q_H = 2^{120}`$ and $`n = 2^{59}`$ with one key generation.

## 2. Function and printed code

### Refinement

`refines`, `tied_all` and `fits_exists` ([Moulin/Refines](lean/Moulin/Refines.lean), [Moulin/Fits](lean/Moulin/Fits.lean), [Moulin/JReal](lean/Moulin/JReal.lean)) hold for each function as oracle and on all calls of the game. The code reveals at most what the specification in Lean reveals ([Moulin/Spec](lean/Moulin/Spec.lean), [Moulin/Wire](lean/Moulin/Wire.lean)), gives its replies and stored shares, and does not fault. A start follows the specification on 72 bytes of coins, stores with room (`fits`) and keys that pass the test of ML-KEM and are not blank (`keyTaken`), and otherwise it replies and reveals nothing. After a report the public part of the store holds $`\mathsf{pk}`$. Each admissible task has stores that serve it, with parts below $`2^{31}`$ bytes. The statements go call by call, and the induction over a run is not stated.

`refines` also says which parts of the secret part of a store are zero. The list is [Moulin/Wiped](lean/Moulin/Wiped.lean), read with the offsets of [MoulinProg/Layout](lean/MoulinProg/Layout.lean), and `Staged` in Moulin/Fits ties the state byte of the store to the state of the specification.

- From round 2 on, the key of ML-KEM and the encapsulated secrets are zero.
- From the commit point on, so are the run keys, the seeds of the dither, the room of the engine and the scratch space but for its first 240,000 bytes.
- After a report (state 5) and in state 6, the whole secret part is zero. At each end of a key run and after the last round of a helper the state is one of these two. That each other revealed end of a batch, those by `close` and `handed` among them, sets state 6 rests on reading and tests.

`blank_refused` ([Moulin/Blank](../shared/chained/lean/Moulin/Blank.lean)): a key of ML-KEM is *blank* (`blankKey`) if its first 1,152 bytes, the vector $`\hat{\mathbf{t}}`$, are 0. On the inputs that `refines` covers, a start that reads a blank key does not fault, reveals nothing, gives an empty reply, starts no process and leaves the secret part of the store zero. The keys that count (`ReadsBlank`) are those of the other parties of the committee in a key generation and at a new party of a resharing, those of the old parties of the run at a new party, and those of the new committee at an old party. A batch reads none. By the control `blank_checks` a string of zeros is blank and passes the test of ML-KEM.

`asm_valid` ([MoulinProg/OAsm](lean/MoulinProg/OAsm.lean)): a signature that the entry `asm` returns verifies under the $`\mathsf{pk}`$ and $`M'`$ given, unless a stream runs out.

### Printed C and Rust

The printed program consists of the twelve entries of the game and `asm`, each with Keccak linked as code. [The page on the language](../LANG.md) describes the models of C and Rust. The statements on events hold on byte strings shorter than $`2^{64}`$ and on inputs without a fault, which `refines` excludes in the game. The theorems stand in [MoulinProg/Ship](../shared/all/lean/MoulinProg/Ship.lean) unless another module is named.

| Theorems | Statement |
|-|-|
| `linked`, `linked_asm`, `shipped` | The printed procedures are the linked entries, and these have the events of the program under Keccak, with the leakage of the hash code in place of each hash call. |
| `printable`, `shipped_checked` | They pass the static check on which the printers rest, and the type check on secrets. |
| `widths`, `references`, `loud` | Values fit their widths, arrays passed by reference give the same events, and values that the C printer prints with no barrier are public. |
| `printed`, `printed_rust`, `printed_marks` ([MoulinProg/SJoined](../shared/all/lean/MoulinProg/SJoined.lean)) | The syntax trees of C and Rust have the events of the linked procedures, leakage apart, and so for the twelve entries the events of the program under Keccak. |
| `names_match`, `names_match_rust` | Names in the text and numbers in the trees stand for the same things. |
| `printed_time`, `printed_time_rust` | Two calls on equal public inputs and secrets of equal lengths, with equal public parts of reveals, commits and replies, have equal leakage in the trees. |
| `simulated` ([MoulinProg/Timing](../shared/all/lean/MoulinProg/Timing.lean)) | The leakage of each linked entry, in the form that also shows all plainly printed values, is computed from the public inputs, the lengths of the secret ones and the public parts of reveals, commits and replies. |
| `apart` | Before linking, the procedures of the sponge and of ML-KEM, told by their names, are reached only through the four procedures of ML-KEM, which ask no oracle. |
| `entry_closes` ([MoulinProg/Static](../shared/all/lean/MoulinProg/Static.lean)) | Each path in the text of an entry other than `make`, callees apart, ends in commit, reply. The test recurses to a depth of 200 and fails where this runs out. |

The relational forms, `printed_time`, `printed_time_rust` and the matching part of `carried` in section 3, say nothing for an entry whose reveals, commits and replies fix its secrets. `simulated` has no such gap, `shown` says the same of the binaries, and `secure` holds with all leakage of the model. Where public values fix a secret, `simulated` and `shown` have content because the function that computes the leakage is named and cheap, which is read and not proved. The trees of C and Rust have no form with a simulator, so their timing rests on the relational forms, the type check and [the tests](moulin/tests/README.md). For the Rust of chained-44 it also rests on the build rules of D10.

By `entry_closes` the printed entries can leave the arrays `pub` and `sec` in place as the store, a step that is argued for C and Rust. The printer [MoulinProg/Keep](../shared/chained/lean/MoulinProg/Keep.lean) therefore drops three lines from the wrapper of each entry, two wipes and a mark, and no theorem covers this edit of the text.

`tilt` ([Moulin/QTilt](../shared/all/lean/Moulin/QTilt.lean)) is the lemma on biased digits under calls in superposition, after [Beckmann and Majenz, 2026](https://eprint.iacr.org/2026/293), Appendix B.1 (for factor and term compare their Lemma 6).

## 3. Binaries

The theorems of this section are about the bytes in moulin/binary/gen of each folder, for x86-64 and AArch64. They stand in [MoulinBinary/End](lean/MoulinBinary/End.lean), [EndX](lean/MoulinBinary/EndX.lean) and [EndTQ](../shared/all/lean/MoulinBinary/EndTQ.lean). A call runs as in [Processor/Call](../shared/all/lean/Processor/Call.lean), on the processor model of [note 000015](../../../000015-processor-model/README.md), with commits that read nothing and succeed. A call that never returns is a fault ([runs](../../proofs/machine-code.md#6-runs-without-a-count-of-steps)). The store stays in memory between calls ([MoulinBinary/Keep](../shared/all/lean/MoulinBinary/Keep.lean)): the last event of a run does not reveal `pub` and `sec`, they must hold the bytes of the last commit or those at the call, and commits keep both lengths. Otherwise the function `settle` gives a fault. Words in byte strings are read and written in one access ([MoulinBinary/WideDef](../shared/all/lean/MoulinBinary/WideDef.lean)).

| | chained-65 | chained-44 |
|-|-|-|
| bytes, x86-64; AArch64 | 437,760; 321,328 | 437,904; 321,152 |
| instructions, without the entry code | 73,224; 65,724 | 73,281; 65,702 |
| functions | 445 | 446 |
| workspace in bytes | 1,152,624 | 1,139,056 |
| stack in bytes | 16,848; 17,136 | 16,848; 17,136 |

**Table 2.** The binaries.

**Single calls.** A layout is valid if the state at the call is `Ready` ([section 3 of RULES.md](RULES.md#3-calls-of-the-binaries)). The entries `make` and `asm` run on empty stores.

- `carried`, `asm_carried` (MoulinBinary/Keep, [Time](../shared/all/lean/MoulinBinary/Time.lean); Theorem 2 of the proof on binaries). At all valid layouts and on all inputs on which the program does not fault, the binary has the reveals, commits and replies of the program, and a named transformer gives all its events from those of the program (compare the leakage transformers of [Barthe, Grégoire, Laporte and Priya, 2021](https://eprint.iacr.org/2021/650)). With its own Keccak it has the events of this run, with leakage on addresses and lengths for each hash call. It ends with stack, workspace and the free registers that the code can name at zero, except for the return address (compare [Arranz Olmos et al., 2024](https://eprint.iacr.org/2023/1713)). Two calls at one layout, on equal public inputs and secrets of equal lengths, that reveal, commit and reply the same have the same leakage. Callers that meet the premise exist.
- `unlisted_faults`, `unlisted` ([MoulinBinary/Forms](../shared/all/lean/MoulinBinary/Forms.lean)). An instruction that has no [listed form](../../../000007-verified-ml-dsa/lean/shared/Machine/Forms.lean) is a fault, and `unlisted` names forms outside the list.
- `shown` ([MoulinBinary/Shown](../shared/all/lean/MoulinBinary/Shown.lean); Theorem 3). On the same premises, for the twelve entries and not for `asm`, all that a call reveals, with Keccak as code, is computed from the layout, the public inputs, the lengths of the secret ones and the public parts of reveals, commits and replies.
- `joins`, `assembles` ([MoulinBinary/Joined](../shared/chained/lean/MoulinBinary/Joined.lean); Theorem 4). Under Keccak, at valid layouts and on the inputs that `refines` covers, the code that runs acts or refuses as `Refines` says and leaves stores as `Wiped` and `Staged` say. A signature that `asm` returns passes the verifier unless a stream runs out.
- `blank_refused` ([MoulinBinary/Blank](../shared/all/lean/MoulinBinary/Blank.lean)). Under Keccak and at valid layouts, the statement of this name in section 2 holds for the code that runs.
- `asm_same`, `asm_returns`, `asm_signs` ([MoulinBinary/Signs](lean/MoulinBinary/Signs.lean)). Under Keccak both binaries return the reply of the program. Where the response passes the tests of Assemble, this reply is not empty and verifies unless a stream runs out, and after an honest phase, under the conditions of `honest_signs`, it verifies. A binary that refuses all calls meets the claim of `assembles` and fails that of `asm_returns` (`asm_mute_fails`), and each processor has one (`asm_mute_exists`).
- `make_steady` ([MoulinBinary/Witness](../shared/all/lean/MoulinBinary/Witness.lean)). What a call of `make` shows does not depend on the last 96 bytes of its coins. The first 32 are the seed $`d`$ of ML-KEM, from which the public key is formed, and the statement says nothing on them.
- Controls ([MoulinBinary/Controls](../shared/all/lean/MoulinBinary/Controls.lean)). Small binaries for both processors that branch, index, shift, divide, multiply wide or push on a secret, or on x86-64 branch on a flag that the model leaves open (`timed_refused`), or leave it in a register, the flags, the workspace or the stack (`left_refused`), meet none of the statements behind `carried` and `shown` on events and leakage, for any transformer. On two ready calls that differ in one secret byte and its leftovers they show different events, and six twins without the flaw show the same (`twins_pass`). The twins are not shown to meet the statements: these binaries are written by hand and clear only some free registers and not the workspace, so only the two calls single out the flaw. A small compiled program, whose bytes stand in the Lean text and pass the same checks as the binaries, meets these statements on both processors (`Twin.holds`), and fails them with a branch on the secret (`Twin.branch_fails`) or with one wipe less (`Twin.wipe_fails`). Seven kinds of error give a fault on x86-64 (`X.stuck_fault`).

**Games.** `secure`, `secureQ`, `secureT`, `secureTQ`, `sure` and, outside chained-44, `hidden` hold on the binaries with the bounds, caps and counts of section 1 (Theorem 5; [MoulinBinary/Stmt](lean/MoulinBinary/Stmt.lean), [QStmt](lean/MoulinBinary/QStmt.lean), [ClockStmt](lean/MoulinBinary/ClockStmt.lean), [ClockQStmt](lean/MoulinBinary/ClockQStmt.lean), [SureStmt](../shared/chained/lean/MoulinBinary/SureStmt.lean), [HiddenStmt](lean/MoulinBinary/HiddenStmt.lean)). With each move the adversary names processor and addresses, at valid layouts only. Strings have at most $`2^{31}`$ bytes, and parts of stores fewer. Hash calls are oracles, and what a call finds in memory and registers is a function of its own inputs. The hash code and the other stores in the same memory are joined to these games [on paper](../../proofs/machine-code.md#7-joins-on-paper), from `carried`. `secureCca` ([MoulinBinary/CcaEnd](lean/MoulinBinary/CcaEnd.lean)) has the bound of `secure` with IND-CCA in the place of $`\varepsilon_{\rm K}`$ (section 1). By `moves_open` and `call_shown` (MoulinBinary/Witness) some caller admits all moves Make, starts and calls on strings and stores of these sizes, and a call of each of the seven later entries answers with the public part of all events of the machine, with the hash functions as oracles. No binary is shown to lose a game through a leak.

The statements stand in the modules named above, in [MoulinBinary/Binaries](../shared/all/lean/MoulinBinary/Binaries.lean) and in Check. The transformers and wrappers, which matter for the running time of the solvers, are in [Glue](../shared/all/lean/MoulinBinary/Glue.lean), WideDef, [BinKit](../shared/all/lean/MoulinBinary/BinKit.lean), [Red](../shared/chained/lean/MoulinBinary/Red.lean) and [QRed](../shared/all/lean/MoulinBinary/QRed.lean), with `reduceS`, `reduceH`, `reduceT` and `reduceTQ` in [JoinSure](../shared/all/lean/MoulinBinary/JoinSure.lean), [JoinHidden](../shared/all/lean/MoulinBinary/JoinHidden.lean), [JoinClock](../shared/all/lean/MoulinBinary/JoinClock.lean) and [JoinClockQ](../shared/all/lean/MoulinBinary/JoinClockQ.lean), and `shows` in End. The modules Src\* and the folder Bin hold procedures, bytes, hints and the checks that the kernel evaluates. The modules Tool\* produce bytes and hints and are not trusted.

## 4. Binaries under any program that plays them

The statements of section 3 are restated on [the relation](../shared/all/lean/Processor/Call.lean) that defines the runs of a call, under which a machine that never stops has no run (Theorem 6 of the proof on binaries). The theorems stand in [StepsChained/End](../shared/chained/lean/StepsChained/End.lean) and StepsChained/Hidden, in the namespace `Free`.

- `carried`, `asm_carried` and `shown`: at a valid layout, on inputs on which the program does not fault, the call has a run, with the events, the leakage and the zeros that section 3 states ([Steps/Kept](../shared/all/lean/Steps/Kept.lean), [Steps/KeptAll](../shared/all/lean/Steps/KeptAll.lean)). That these texts follow those of section 3 rests on reading.
- `secure`, `secureQ`, `secureT`, `secureTQ`, `sure` and, outside chained-44, `hidden`: a game needs a program that asks the oracles. A program [*plays*](../shared/all/lean/Steps/Play.lean) the binaries if it gives the events of each call that has a run, and it is *strict* if it gives a fault for the others. For each program that plays the binaries, the games have the bounds, caps and solvers of section 3. By `callee` ([Steps/Callee](../shared/all/lean/Steps/Callee.lean)) a strict one exists. The games of section 3 take a program that is [chosen](../shared/all/lean/Processor/Stmt.lean) for each call, and by `call_events_gives` and `call_events_noCoin` ([Processor/Finite](../shared/all/lean/Processor/Finite.lean)) it gives the events of the call under each oracle function and draws no coin.
- `same` ([StepsChained/Stmt](lean/StepsChained/Stmt.lean)): each statement on a game takes the machine as a parameter, and on the machine of the chosen program it is the statement of section 3.
- `chosen_sameLaw`, `SameLaw.bind`, `SameLaw.wins` ([Steps/SameLaw](../shared/all/lean/Steps/SameLaw.lean)) and `choice` ([StepsChained/Choice](../shared/chained/lean/StepsChained/Choice.lean)): a strict program that plays the binaries has the law of the chosen one under each oracle function, sequences keep laws, and steps and tests with the same laws give the same chance of a win. So the static game, which `secureCca` bounds, has the same chance under each such program.

`joins`, `assembles`, `blank_refused`, the theorems of MoulinBinary/Signs, `secureCca`, `make_steady`, `call_shown` and the controls on binaries are not restated. StepsChained/Contains has the controls of MoulinBinary/Contains other than the one on ticks, for any program that plays the binaries. The controls on the relation, a call on each processor that has a run and a binary that spins and loses the game, are stated [for Moulin on a quorum](../shared/quorum/lean/Steps/Controls.lean).

## 5. Honest runs

These theorems are about the program text and not about the binaries. The coordinator is a function on bytes ([Honest/Coordinator](lean/Honest/Coordinator.lean), [Honest/Eng](lean/Honest/Eng.lean)). It tests whether an encrypted share of a response opens, and makes no other test of the coordinator in moulin/caller (audit, hashes, keys). The oracle is any function. No party of either committee is corrupt, calls run whole, and starts are valid and get stores with room. No key to which a party encapsulates is blank (`Job.Blank`), and no theorem bounds the chance of a blank key. On paper, $`\hat{\mathbf{t}} = 0`$ fixes all coefficients of the noise in ML-KEM's key generation, given its matrix and secret, and a coefficient takes a given value with chance at most 3/8. For noise independent of matrix and secret, a key is thus blank with chance at most $`(3/8)^{768} \lt 2^{-1086}`$. For a key that Keccak expands from a seed of 32 bytes this is a heuristic. Requests are well formed, name unused items and an $`M'`$ that does not start with the byte 255, and are taken by all signers, one phase after the other. There is no `close`, `handed` or clone, and `make` is left to `refines`.

### Runs and phases

`followsC`, `honest_keygen`, `honest_reshare`, `honest_batch`, `honest_phase` ([Honest/Code](lean/Honest/Code.lean)) and `honest_signs` ([Honest/Signs](lean/Honest/Signs.lean)) state the following, outside the exceptions below.

- No call of a run faults, nor one of a phase among ready signers. In runs the replies and stored shares are those of the specification.
- A key generation ends with one report at all parties and a resharing with one at all new parties, with sound stored shares and equal pair keys.
- After a batch on such stored shares, the signers share what the ideal batch computes modulo $`P`$ from the dealt values, and nonces modulo $`q`$ that are sums of rounded shares. Shares and readiness are those of the state of the specification, which the program follows (`followsC` for runs, `refines` for all calls).
- A phase ends if a place of the chain gets no pair of challenges. Otherwise the first challenge at which all encrypted shares of the response open is the one that the tests select, if there is one. This is the accepted challenge of the first nonce with exactly one. The response is $`\mathbf{y}_1 + c\mathbf{s}_1`$ plus the late shift, where $`\mathbf{y}`$ is the rounded nonce.
- Assemble then returns a signature that verifies if ExpandA does not run out, $`\mathbf{z}`$ (the response plus the offset that gave the challenge) is short, at most 55 hints are set and $`c\mathbf{t}_0 - \mathbf{y}_2 - c\mathbf{s}_2`$ is at most 261,120 in size. In chained-44 these two bounds are 80 and 94,953.

In a phase only the parties and Assemble are program text. The signers of a batch are the first $`m_W`$ parties of a set of $`2f + 3`$ or more, and not any $`T`$ of $`N`$.

### Links between runs

`key_holds`, `res_holds`, `batch_job`, `reshare_job`, `stays` and `only_chalIx` ([Honest/Links](lean/Honest/Links.lean)) connect these claims. Each admissible batch on the stored shares that the code wrote, and each admissible resharing with no blank key at its places, meets the premises above for some sizes of stores, and its starts take these bytes. The signers stay ready over a list of such requests, a claim on the specification that holds outside the exception on other challenges. A batch has items for at most 24 requests. At each challenge other than the selected one, some encrypted share fails the test of the coordinator, which looks for 32 zero bytes under the summed key. This holds outside the same exception and is no claim of secrecy. The chain from key to signature is joined on paper.

### Exceptions and their chances

The statements exclude the following events.

1. A source that is 0.
2. Too few usable draws in a key generation: pairs of bits (chained-65) or triples (chained-44) or test masks. In a batch, few masks cost phases, with no bound.
3. An excluded coin of the batch check.
4. An error of decapsulation.
5. A wrap in the conversion of the key from $`P`$ to $`q`$.
6. A draw of the audit that runs out.
7. At another challenge, masks that are zero or equal hashes of different keys.
8. A key that fails the key test.

The first three are functions of the streams alone ([Honest/Rare](lean/Honest/Rare.lean)). `chances` ([Honest/Chance](lean/Honest/Chance.lean)) bounds some of these events for uniform streams, blocks and hashes, as Table 3 lists. It also states that each event on $`\mathbf{s}`$, outside the first three exceptions and before the test of item 8, has at most its chance under the uniform distribution on $`[-\eta, \eta]`$. No lemma carries these chances to the oracle on bytes. Items 4, 6 and 8 and a place with no pick have no bound.

| Event | Bound |
|-|-|
| items 1 to 3 in a key generation | $`2^{-19}`$ |
| items 1 to 3 in a batch | $`2^{-13}`$ |
| a wrap, for each short $`\mathbf{s}`$ and each matrix of weights in range, up to $`N`$ = 25, 64, 128 | $`2^{-80}`$, $`2^{-25}`$, $`2^{-6}`$; weights in $`[-8, 7]`$ |
| a given mask is 0, under the distribution of the ideal batch | $`2^{-339}`$ (ten values) |
| two uniform hashes agree in 32 bytes | $`2^{-256}`$ |

**Table 3.** Bounds of `chances`.

Some events are not rare, and their rates are computed, simulated or measured but not proved. The tests of each folder ([65](moulin/tests/README.md), [44](../chained-44/moulin/tests/README.md)) give the measured rates.

| Event | chained-65 | chained-44 |
|-|-|-|
| a key fails the key test | 1%, simulated | 1%, simulated |
| no nonce is accepted, on a full list; on one nonce | 3%; 32%, computed | 1.5%; 25%, computed |
| Assemble refuses | 5 to 8%, simulated | 4 to 7%, simulated |
| a phase on a full list signs | about 0.9, measured | 0.92 to 0.96, measured |

**Table 4.** Rates outside the theorems. A full list has three nonces. In chained-44 the noise passes the bound 94,953 in at most about 5 ($`f = 1`$) to 8 ($`f = 62`$) of $`10^4`$ responses, by a normal approximation, which overstates the tail of $`c\mathbf{t}_0`$. An entry has variance $`39 \cdot 2^{26}/12`$ from $`c\mathbf{t}_0`$, for uniform $`\mathbf{t}_0`$, plus the square of the deviation of $`\mathbf{y}_2 + c\mathbf{s}_2`$, [11,808 or 12,317](../../code/calc/moulin/lighter-layer.py). The bound is then 5.02 or 4.94 deviations, for each of 1,024 entries.

Nothing is stated for the case where the test of item 8 fails, for single encrypted shares at other challenges, or for the number of kits that are not valid. A batch with fewer than three valid kits has no phase. The audit of the coordinator in moulin/caller can close an honest batch and is outside these theorems. A port of the coordinator function to Python, made by hand in moulin/honest/tests, is compared with the coordinator in C on recorded sessions.

| Module in Honest/ | Content |
|-|-|
| [Eng](lean/Honest/Eng.lean), [Coordinator](lean/Honest/Coordinator.lean) | the coordinator as a function, on the messages of the engines (key generation, batch, resharing) and on bytes; sessions of the specification |
| [Rare](lean/Honest/Rare.lean) | the first three exceptions, the key and the draw of a batch as functions of the streams; the statements `TrueK` and `TrueP` on the engines |
| [Stmt](lean/Honest/Stmt.lean) | statements on the specification (`Keygen`, `Reshare`, `Batch`, `Phase`, proved as `keygen_spec`, `reshare_spec`, `batch_spec`, `phase_ok`) and the other exceptions |
| [Code](lean/Honest/Code.lean), [Signs](lean/Honest/Signs.lean), [Links](lean/Honest/Links.lean), [Chance](lean/Honest/Chance.lean) | the statements of this section |
| [Chain](../shared/chained/lean/Honest/Chain.lean) | `keygen_serves` and `reshare_serves`: on the specification, the stored shares of a key run serve each later batch |
| [BControl](lean/Honest/BControl.lean), L\* | proofs of the links, and the witnesses `set_exists`, `set_batch`, `set_reshare`, `sound_batch` and `kept_exists` |
| K\*, D\*, R\*, P\*, S\*, F\*, B\*, C\*, End\* | proofs |

The witnesses show that the setting of the claims (`Set`) can be met for the three kinds of run. They are built at 3 of 5 with the key 0, and only `sound_batch` names the committee. By the control `blank_alone` ([Honest/BlankControl](../shared/all/lean/Honest/BlankControl.lean)), each of `keygen`, `leave` and `join` has, for each number in the place of the hash of the description, a start that reads blank keys and meets the other tests on task, room and keys. No witness shows the absence of the exceptions. By `moves_run` and `keygen_opens` ([Honest/Plays](lean/Honest/Plays.lean)) an honest key generation or batch on the program text is a play of the game of section 1, and after a key generation that reports each signature that verifies under the key wins, with no fault. These two are for one oracle and fixed coins, state no chance and do not cover resharing. The report is a premise, and no theorem gives an instance of it.

## 6. Text to be read

The games and `hits` take their meaning from the definitions that their statements reach. [reach.py](../statements/README.md) counts these and prints all but those of notes 000014 and 000015. This text comprises:

- the semantics of the language;
- FIPS 202 to 204 (note 000014), with their forms on lists (note 000007);
- distributions and programs (note 000010), games and statements;
- for binaries, the processor model (note 000015) with the step (note 000007) and the call;
- in Model/, quantum algorithms, MLWE, SelfTargetMSIS, the game on ML-KEM and shares;
- the parameters of the lighter layer, among them the four bounds that the key test reads.

The theorems on function, on the printed text and on honest runs have further text to read: the specification on bytes (Moulin/Spec, Wire, [Enc](lean/Moulin/Enc.lean), Refines, Fits), layouts, the typed model, the transformers and the modules of Honest/ that hold statements. So have printers, macros and tactics. The reductions are read for their running time only. In chained-44, [Model/Iface](../chained-44/lean/Model/Iface.lean), [Problems](../chained-44/lean/Model/Problems.lean) and [P44](../chained-44/lean/Model/P44.lean) also hold definitions for ML-DSA-65 that no listed statement names, and the clauses of the model on found keys and shares hold under `Hinted` only and serve no listed theorem.

The trusted part of the calling program (moulin.c, system.c, system.h, glue.c, checks.c, sheet.h) has 540 lines. The verifier (Fips/) and ML-KEM (Kem/) are tied to the standards as [the proof on binaries](../../proofs/machine-code.md#9-the-models-origin-gap-evidence) describes. ML-KEM runs on Keccak itself, taken as independent of the three oracles, although inputs can meet: SampleNTT of FIPS 203 and ExpandA of FIPS 204 both give SHAKE128 an input of 34 bytes.

## 7. Limits of the statements

- The security notion is weak unforgeability. *Signed* tallies answers on (signers, $`\mathsf{pk}`$, $`M'`$), as opposed to batches or attempts. The vector $`\mathbf{t}`$ is published, and the distribution of signatures is not that of FIPS 204.
- `sure` and `hidden` cover classical queries only and lack a version with the clock. A paper argument shows that a calm play excludes any session without a good party, up to a guessed nonce.
- The running times of the reductions are obtained by reading and not proved. The samplers approximating the rational distributions of the lighter layer contribute their total distance. By reading, the draws number fewer than $`2^{76}`$ at $`n = 2^{59}`$, so a distance of $`2^{-276}`$ on each draw ($`2^{-212}`$ in chained-44) keeps the total below $`g\beta`$.
- For what the games leave to people and tools, see [Section 4 of RULES.md](RULES.md#4-what-rules-tools-and-games-leave-open).

## 8. The tests of the calling program

The calling program runs its tests on bytes through a second program of ten entries in the language, printed to [moulin/gen-caller](moulin/gen-caller) and lowered to two binaries by the tools of section 3. They read four strings, two of which can be secret, and the *sheet*, a single public array where the C text places files, a frame's head and a slot's state. The reply's first byte tells the C text what to do. The entries query no oracle and hash with SHA3-512 and SHAKE256, as FIPS 202 defines them. Names are relative to `Threshold`.

| Theorem | Statement | Definitions |
|-|-|-|
| `CCode.decides` | On all byte strings shorter than $`2^{32}`$, each entry leaves the sheet as it is, does not fault, and replies once: with the strings that its function in the statement names or, where this names none, with one byte of 16 or more. Of secrets it reveals at most whether a file is whole and the public parts of a whole file. So an entry accepts exactly what its function accepts. That the byte of a refusal is public follows from `checked`. | [Base](../shared/all/lean/Caller/Base.lean), [Stmt](../shared/chained/lean/Caller/Stmt.lean) |
| `Caller.Naming.unique` | A text is the text of at most one naming. | Stmt |
| `CCode.printed`, `printed_time`, `printable`, `checked`, `widths`, `loud`, `references`, `names_match`, `unlinked` | as for the printed program of a party | [Ship](../shared/all/lean/CallerProg/Ship.lean) |
| `CCode.On.carried`, `On.ended`, `On.runs`, `Caller.On.decides` | Both binaries carry out the entries, keep the sheet, run in a time that shows public data only, and leave stack, workspace and free registers zero. The last three are stated on the relation of runs, and the last has no premise on faults. | [CallerBinary/End](../shared/all/lean/CallerBinary/End.lean), [End](../shared/all/lean/Caller/End.lean) |
| `Caller.fronts` | For all families of committees and each adversary $`A`$ against calling programs, the adversary `front W A` wins the static game on forgery at least as often and keeps the five budgets of `secure`. So the bound of `secure` holds for $`A`$. | [Play](../shared/all/lean/Caller/Play.lean), [Served](../shared/chained/lean/Caller/Served.lean), [Fronts](../shared/all/lean/Caller/Fronts.lean) |
| `Caller.binds` | Two lines of approval under one mark and with one hash have the same entry, numbers and hash of the key, the same own naming and description (but for `leave`), and the same name, other naming and other description (but for `keygen`), unless one of nine named pairs of strings is a collision of SHA3-512. | [Binds](../shared/all/lean/Caller/Binds.lean) |
| `Caller.lists` | The signers that the start of a batch lists for the operator are the signers of the game. | Served |
| `Caller.reached`; `Caller.Control.refused`, `unapproved` | In one world with two committees and a stored share, written by hand, there are frames within the rules on which an honest party starts `keygen`, `batch`, `leave` and `join`, and calls `begin` and `step`. Tests that let each request pass without the values for the operator do not decide as stated, and under them, on a machine that answers each call, one move begins a phase that has no approval in the log. | Fronts; [Controls](../shared/chained/lean/Caller/Controls.lean) |

**The game with calling programs.** The adversary of `fronts` sends frames in the place of starts and calls. It writes the sheet, gives the operator's answer to each request and can put other files in the place of secret and stored share. The game then does what the switch in `serve_on` of [moulin.c](moulin/caller/moulin.c) does: it runs the tests and calls the entry, on the strings, that their replies name, with no list of allowed entries. Each yes to a request is logged with party, message and the three values that name it to the operator: the hashes of message and key, and the list of parties. The adversary wins as in section 1, by a fault or, while every session has a good party, by a signature under a reported key on an $`M'`$ that is not signed. Here $`M'`$ is signed if $`M' = 0 \Vert 0 \Vert M`$ and $`T - f`$ honest parties of one committee have approved $`M`$ under the hash of $`\mathsf{pk}`$ for one list of signers, in which they stand. A frame outside `Frame.Kept` ends the play without a win.

**What is left.** `Frame.Kept` states what C text and operator owe. The sheet shows the party and the process in the slot. A file is the party's own under the name in the task, or it is not whole, or it holds another mark (secret) or another name, number or index (stored share). The hash of the line at hand stands on the sheet only after a yes to a line with true descriptions (D2), with no collision between the two (`binds`). That moulin.c keeps this, and that its switch is `Frame.order`, rests on reading and on tests, and so does the claim that whole plays from set-up to signature stay within the rules ([demo.sh](moulin/caller/demo.sh)).

The proof of `fronts` uses the order of a frame, these tests on files, the hash of the line, the strings that a start puts together and the values of a request. All other tests (namings, valid and distinct keys, the place of the own key, sizes of runs, bound numbers, periods, lifetimes, the test of a sharing) guard duties that the game leaves to rules, and `decides` alone covers them. The adversary of `fronts` sees the events of the party's entries and none of the tests, whose leakage `decides` and `On.ended` bound.

`fronts` covers the static classical game on the program, with SHA3-512 as the function itself beside the three oracles (A1). No theorem joins the calling program to the games on binaries, with a clock, with quantum queries or with adaptive corruption, or bounds the chance of a collision. [The page on the calling program](moulin/caller/README.md) lists the tests that remain plain C.
