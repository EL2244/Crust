# Moulin on a quorum over a random permutation

These theorems restate the classical bounds on forgery for [Moulin on a quorum](../../../specs/moulin-quorum.md), modelling Keccak-<i>f</i>[1600] as one random permutation $`\pi`$. The bounds in [THEOREMS.md](../THEOREMS.md) model SHAKE128, SHAKE256 and cSHAKE256 as random oracles, with ML-KEM left on concrete Keccak. In this model the x86-64 and AArch64 binaries of the parties run the sponge code compiled into them, for ML-KEM too. Nothing but the function `keccak_f` is swapped for $`\pi`$, which the adversary can query in both directions. Programs and binaries are unaltered down to the last byte. [The proof page](../../../proofs/sponge.md) explains the bounds.

Both ML-DSA-65 and ML-DSA-87 are treated. Links lead to the ML-DSA-65 files. The ML-DSA-87 files go by the same names in [quorum-87/lean](../../quorum-87/lean) and [quorum-87/sponge](../../quorum-87/sponge), and modules that do not differ between the two are placed in [shared/quorum](../../shared/quorum/lean). Theorems without an explicit namespace belong to `Threshold.Moulin.Perm`.

## Setting

The games are played on the binaries and target weak unforgeability, with committees fixed in advance. [The rules for the caller](../RULES.md) and [the changes at ML-DSA-87](../../quorum-87/README.md) apply, as does the cap of $`2^{31}`$ bytes on strings ([`off`](../lean/MoulinBinary/Stmt.lean)).

There are no oracles for the adversary to query. Instead it issues $`q_\pi \le 2^{250}`$ calls to $`\pi^{\pm 1}`$ and makes $`n \le 2^{59}`$ moves of other kinds. Among the latter are $`k`$ moves that make ML-KEM keys (`make`), $`r`$ that start key runs, $`g`$ that start or clone key generations and $`u`$ that deliver a reply to round 1. Corruptions contribute to $`n`$, but clock ticks do not. The length of the forged message is bounded by $`\ell`$ bytes. Committee sizes are admissible ([`Fit`](../lean/Moulin/Game.lean)) and clock periods are positive. Committees all satisfy $`1 \le g_0 \le N - f`$, and $`\nu`$ is an upper bound on the number of sets whose corruption is still possible.

| Symbol | Value | In Lean |
|-|-|-|
| $`\hat{q}`$ | $`q_\pi + 2^{33}(n + 1)`$, with $`2^{34}`$ for $`2^{33}`$ under adaptive corruption | `few` |
| $`\hat{q}'`$ | $`\hat{q} + 3q_\pi`$ | `all` |
| $`V`$ | $`\hat{q} + \lfloor \ell/136 \rfloor`$ | `V` |
| $`\bar{g}`$ | $`\lfloor g/g_0 \rfloor`$ | `z.g / m` |
| $`\Lambda`$ | $`2^{26} + \lfloor \ell/136 \rfloor`$ | [`depth`](../../shared/quorum/lean/SpongeEnd/Red.lean) |
| $`\varepsilon`$ | $`\varepsilon_{\rm M} + \varepsilon_{\rm S}`$, for MLWE and SelfTargetMSIS on two oracles, whose table of SampleInBall the solver reads with no count | |
| $`\sigma`$, $`\delta'`$, $`\delta_A'`$, $`\chi`$ | the terms of [the static](../../../proofs/moulin-quorum.md#2-assumptions-and-counts) and [the adaptive proof](../../../proofs/moulin-quorum-adaptive.md#2-the-theorems); $`\sigma`$ at $`\hat{q}`$ queries, $`\delta'`$ and $`\delta_A'`$ at $`\hat{q}'`$ queries and $`\gamma = 2^{-255}`$ | [`seeds`](../lean/Moulin/Stmt.lean), [`delta`](../lean/Moulin/Stmt.lean), [`deltaA`](../lean/Adaptive/Stmt.lean), [`checks`](../lean/Adaptive/Stmt.lean) |
| $`\mathsf{sp}(Q)`$ | $`(Q + 1)\,2^{-254} + (Q + 1)^2\,2^{-509}`$ | [`term`](../../shared/quorum/lean/Sponge/Def.lean) |
| $`\mathsf{meet}`$ | $`k\hat{q}\,2^{-256} + \hat{q}^2 2^{-512} + 2^{-279}`$ | [`meet`](../lean/SpongeEnd/Stmt.lean) |

Both the function $`\mathsf{J}`$ of ML-KEM and $`\mu = H(tr \Vert M')`$ are computed with SHAKE256, and the two can be called on inputs of a common length. The first two summands of $`\mathsf{meet}`$ are due to this. The last arises from ExpandA streams that run out. The term $`1.05\,\mathsf{meet}`$ climbs to 1 by $`\hat{q} = 2^{249}`$ when $`k = 128`$, and by $`2^{246}`$ when $`k = 1{,}024`$ ([`reach`](../lean/SpongeEnd/ControlsC.lean)). For ML-DSA-65 the search among $`2^{225.3}`$ challenges falls within $`\varepsilon_{\rm S}`$. At [its price](../../../proofs/sponge.md#4-the-theorem) the bounds are trivial from $`2^{225}`$ calls at $`\bar{g} = 1`$ and from $`2^{215}`$ at $`\bar{g} = 2^{10}`$, and [the prices of MLWE and ML-KEM-768](../../../proofs/sponge.md#5-the-solvers-work) void them before that.

| | $`L`$ | $`\beta`$ | $`\vartheta`$ | $`\varepsilon_O`$ | Inputs that can coincide | KEM |
|-|-|-|-|-|-|-|
| ML-DSA-65 | 1.53 | $`2^{-195}`$ | $`\bar{g}\,2^{-194}`$ | $`2^{-290}`$ | 1,120 bytes | ML-KEM-768 |
| ML-DSA-87 | 1.36 | $`2^{-259}`$ | 0 | $`2^{-364}`$ | 1,600 bytes | ML-KEM-1024 |

## Theorems

Every theorem depends on Lean's three standard axioms. A call of a binary that never returns is a fault ([runs](../../../proofs/machine-code.md#6-runs-without-a-count-of-steps)). [SpongeEnd/Check](../lean/SpongeEnd/Check.lean), [ToCca](../lean/SpongeEnd/ToCca.lean), [Steady](../../shared/quorum/lean/SpongeEnd/Steady.lean) and [Sponge/FiveControls](../../shared/quorum/lean/Sponge/FiveControls.lean) print the theorems with their axioms.

### Forgery

| Theorem | Statement | Bound on the chance of a forgery |
|-|-|-|
| [`secure`](../lean/SpongeEnd/End.lean) | [Stmt](../lean/SpongeEnd/Stmt.lean) | static corruption: $`1.05\,(\bar{g}(L\varepsilon + \beta + \sigma) + \varepsilon_{\rm K}^O + \delta' + \mathsf{meet} + 2\varepsilon_O) + \mathsf{sp}(V)`$ |
| [`secureA`](../lean/SpongeEnd/End.lean), [`secureT`](../../shared/quorum/lean/SpongeEnd/EndT.lean) | [Stmt](../lean/SpongeEnd/Stmt.lean), [Clock](../../shared/quorum/lean/SpongeEnd/Clock.lean) | adaptive corruption, without and with the clock: $`\chi + \varepsilon_{\rm open}^O + \delta_A' + \varepsilon_O`$ in place of $`\varepsilon_{\rm K}^O + \delta' + 2\varepsilon_O`$ |
| [`priced`](../lean/SpongeEnd/End.lean), [`pricedA`](../lean/SpongeEnd/End.lean), [`pricedT`](../../shared/quorum/lean/SpongeEnd/EndT.lean) | [Priced](../lean/SpongeEnd/Priced.lean) | for $`V \le 2^{250}`$, $`k + r \le n`$, $`kr \le 2^{24}`$ and, if adaptive, $`u \le n`$: the terms besides the advantages add up to at most $`\vartheta + V(2^{-252} + \bar{g}\,2^{-259} + 17k\,2^{-260})`$, with $`5 \cdot 2^{-253}`$ for $`2^{-252}`$ if adaptive |

The solver of SelfTargetMSIS makes at most $`\hat{q}`$ queries. The six theorems also hold for SelfTargetMSIS with one oracle, under the same names in `Perm.OneOracle` ([EndOneOracle](../../shared/quorum/lean/SpongeEnd/EndOneOracle.lean), [EndT](../../shared/quorum/lean/SpongeEnd/EndT.lean)), for both classical forms of [Law](../lean/OneOracle/Law.lean). In that setting $`\varepsilon_{\rm S}`$ becomes a factor times the advantage $`\varepsilon_1`$ at $`\hat{q} + 1`$ queries, plus a loss in $`\hat{q}`$. This loss, multiplied by $`1.05L\bar{g}`$, is added to the last row of the table. In the first form the factor is 51/40, or 81/40 at ML-DSA-87. In the second form it is close to 1, and the solver draws an injection that Lean states as a distribution with no efficient program. The loss in that form is quadratic in $`\hat{q}`$ and already exceeds 1 at $`\hat{q} = 2^{191}`$ for ML-DSA-65. The values appear in [THEOREMS.md](../THEOREMS.md#4-selftargetmsis-with-one-oracle), and for both parameter sets in [the static proof](../../../proofs/moulin-quorum.md#fewer-guesses-and-one-oracle).

### ML-KEM over random tables

The advantages $`\varepsilon_{\rm K}^O`$ and $`\varepsilon_{\rm open}^O`$ are those of the ML-KEM games in the proofs over oracles, played for an ML-KEM whose hash functions read uniform tables $`O`$, separate at the standard lengths. Each is averaged over the tables ([Kem](../lean/SpongeEnd/Kem.lean)). The named adversary holds the tables and makes at most $`2^9 n`$ calls other than those for public keys, and, if adaptive, at most $`\hat{q}'`$ tests. It behaves as a program that reads at most $`\hat{q}'`$ points of $`O`$ ([`Reads`](../../shared/quorum/lean/SpongeEnd/Reads.lean)). This assumption is not the same as the one over oracles. No theorem reduces it to MLWE or bounds the failure rate $`\delta_{\rm K}`$ ([`fails`](../lean/SpongeEnd/Cca.lean)), and none leads to or from the theorems over oracles.

| Theorem | Statement | Content |
|-|-|-|
| [`single`](../../shared/quorum/lean/SpongeEnd/EndC.lean), [`singleA`](../../shared/quorum/lean/SpongeEnd/EndC.lean) | [Cca](../lean/SpongeEnd/Cca.lean) | $`\varepsilon_{\rm K}^O`$ ($`x`$ calls) and $`\varepsilon_{\rm open}^O`$ ($`x`$ calls, $`y`$ tests) are at most $`kr`$ advantages against IND-CCA over tables, for one key and one challenge, plus $`kr(\delta_{\rm K} + (r + x)\gamma)`$ or $`kr(\delta_{\rm K} + 2x\gamma + y\,2^{-256})`$, plus $`(kr + 1)\varepsilon_O`$. Each adversary decapsulates at most $`x`$ times and reads at most $`250(x + k)`$ more points. The count $`x`$ leaves out calls for public keys. |
| [`secureC`, `secureCA`, `secureCT`](../lean/SpongeEnd/ToCca.lean) | [ToCca](../lean/SpongeEnd/ToCca.lean) | `secure`, `secureA` and `secureT` with the row above in the place of $`\varepsilon_{\rm K}^O`$ and $`\varepsilon_{\rm open}^O`$, at $`x = 2^9 n`$ and $`y = \hat{q}'`$, for SelfTargetMSIS with two oracles. Each adversary against IND-CCA decapsulates at most $`x`$ times and reads at most $`\hat{q}' + 250(x + k)`$ points. The lemmas `secureC_of` and `underC_of` make this step for each form of SelfTargetMSIS. |
| [`spread`](../lean/SpongeKem/Spread.lean) | [Kem](../lean/SpongeEnd/Kem.lean) | Except on tables of chance $`\varepsilon_O`$, no ciphertext has a chance above $`\gamma = 2^{-255}`$ over the message, under any generated key. |

### From binaries to oracles

Let $`\mathcal{P}`$ be the parties' program with the hashes of ML-KEM asked from oracles ([`asking`](../../shared/quorum/lean/Sponge/Sha.lean)).

| Theorem | Statement | Content |
|-|-|-|
| [`carried`](../../shared/quorum/lean/SpongeEnd/Bin.lean), [`permutes`](../../shared/quorum/lean/SpongeEnd/Bin.lean), [`few`](../../shared/quorum/lean/SpongeEnd/Light.lean) | [Keep](../../shared/quorum/lean/SpongeEnd/Keep.lean), [FullDef](../../shared/quorum/lean/Sponge/FullDef.lean) | Take $`\pi`$ at the byte [`moulinK`](../lean/SpongeEnd/Place.lean), and calls that are set up by the rules and on which the program does not fault (commits succeed, `make` gets empty stores, strings have up to $`2^{32}`$ bytes). Over each $`\pi`$ with the fixed pair, the binary has the reveals, commits and replies of $`\mathcal{P}`$ on the sponge over $`\pi`$, and a named transformer (`showsOn`) gives its leakage. Its own code of `keccak_f` gives the run over Keccak-<i>f</i>, up to leakage on addresses. |
| [`steady`](../../shared/quorum/lean/SpongeEnd/Steady.lean) | [Steady](../../shared/quorum/lean/SpongeEnd/Steady.lean) | Take two calls of one entry at one layout, on strings of equal lengths, over any two functions with the fixed pair, on the premises of `carried`. If $`\mathcal{P}`$ leaks the same in both, so does the binary outside the code of `keccak_f`, whatever the reveals, commits and replies hold. That $`\mathcal{P}`$ leaks the same on different secrets is a premise. |
| [`same_marks`](../../shared/quorum/lean/SpongeEnd/Bin.lean), [`hashes`](../lean/SpongeEnd/Tied.lean), [`tied`](../lean/SpongeEnd/Tied.lean) | [Bin](../../shared/quorum/lean/SpongeEnd/Bin.lean), [TiedDef](../lean/SpongeEnd/TiedDef.lean) | Over Keccak-<i>f</i>, $`\mathcal{P}`$ has the reveals, commits, replies and faults of the program, the verifier hashes with Keccak, and ML-KEM over oracles is [Kem/Fips203](../../shared/all/lean/Kem/Fips203.lean) (for encapsulation, on keys up to the standard length). |
| [`Threshold.Moulin.Ora.refines_wiped`](../../shared/quorum/lean/SpongeProg/Top.lean), [`kem_inside`](../lean/SpongeEnd/Tied.lean), [`kem_back`](../lean/SpongeEnd/Tied.lean) | [Refines](../lean/SpongeProg/Refines.lean), [Spec](../lean/SpongeProg/Spec.lean), [TiedDef](../lean/SpongeEnd/TiedDef.lean) | $`\mathcal{P}`$ refines a copy of the Lean specification in which `first`, `hello` and `call` take ML-KEM over any oracle, and its stores are wiped. As over oracles, a start that reads a blank ML-KEM key (one whose vector $`\hat{\mathbf{t}}`$ is 0) is refused. On strings of standard length this ML-KEM reads only the tables. It returns the key if decryption returns the message. |
| `Threshold.Sponge.Five`: [`indifferentiable`](../../shared/quorum/lean/Sponge/FiveGames.lean), [`transfers`](../../shared/quorum/lean/Sponge/FiveGames.lean), [`brief`](../../shared/quorum/lean/Sponge/FiveBrief.lean) | [FiveStmt](../../shared/quorum/lean/Sponge/FiveStmt.lean), [Def](../../shared/quorum/lean/Sponge/Def.lean) | Five hash functions on one $`\pi`$. For each cap $`\Lambda`$, queries of at most $`\Lambda`$ calls each, SHAKE128 on fewer than 168 bytes, and $`Q`$ calls that cover the queries too, the real chance is at most the ideal one plus $`\mathsf{sp}(Q)`$. The step to games follows. The simulator asks at most four blocks of 64 bytes for a call and keeps paths of at most $`\Lambda`$ blocks. |

### Statements on the relation of runs

The relation [`RunsOn`](../../shared/quorum/lean/StepsSponge/Stmt.lean) defines the run of a call over $`\pi`$, and a machine that never terminates has no run, as in [the forms over oracles](../THEOREMS.md#8-binaries-under-any-program-that-plays-them). A call over $`\pi`$ asks no oracle, so the games above read its events directly and need no second statement. The theorems below belong to `Perm.Free`, and [StepsSponge/Check](../../shared/quorum/lean/StepsSponge/Check.lean) lists them, each with its axioms.

| Theorem | Content |
|-|-|
| [`ends`](../../shared/quorum/lean/StepsSponge/End.lean), [`permuted`](../../shared/quorum/lean/StepsSponge/End.lean) | on the premises of `carried` and `permutes`, the call has a run with the events stated there |
| [`follows`](../../shared/quorum/lean/StepsSponge/End.lean) | for all binaries, a call on [`machineP`](../lean/SpongeEnd/Stmt.lean), the machine of the three games, gives the events of its run, or a fault if it has no run, after [the test on the store](../THEOREMS.md#6-binaries) (`settle`); the proof unfolds the definition |

That the statements of `ends` and `permuted` follow those of `carried` and `permutes` is checked by reading. The theorem `steady` is not restated.

### Controls

[Controls](../../shared/quorum/lean/SpongeEnd/Controls.lean) and [ControlsB](../../shared/quorum/lean/SpongeEnd/ControlsB.lean) collect witnesses and controls for the games: the premises are satisfiable, the game with no corruption is the static one, a binary that does not run loses all three games, and `carried` fails if $`\pi`$ is applied at an address beyond the binary. [ControlsC](../lean/SpongeEnd/ControlsC.lean) evaluates the terms. `Control.added_is` and `addedA_is` in [ToCca](../lean/SpongeEnd/ToCca.lean) separate out, for the forms that end at IND-CCA, the terms other than the advantages and $`kr\delta_{\rm K}`$, and `tableC` evaluates their sums. In [Sponge/FiveControls](../../shared/quorum/lean/Sponge/FiveControls.lean), a simulator that queries no oracle fails the statement on five functions (`mute_fails`), and two functions with one suffix fail it for each rule of the simulator (`merged_fails`). If a distinguisher always terminates and respects the cap $`\Lambda`$, the two chances differ by at most $`\mathsf{sp}(Q)`$ in either direction (`both_ways`).

## Trusted base

These bounds trust what [the bounds on binaries trust](../../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller), with two exceptions: the oracles at the hash functions, and the premise on the maximum probability of any one ciphertext. First, $`\pi`$ is chosen uniformly at random from the permutations that share with Keccak-<i>f</i> the one pair that the cSHAKE256 code embeds as a table. On reaching `keccak_f`, the machine applies $`\pi`$ to 200 bytes, leaves registers, stack and workspace arbitrary as [an ideal hash call](../../../proofs/machine-code.md#2-the-machine) does, and leaks addresses ([Machine](../../shared/quorum/lean/Sponge/Machine.lean)). The sponge over $`\pi`$, its padding and Keccak-<i>f</i> are those of FIPS 202 in [note 000014](../../../../000014-standards/README.md), applied to bytes; `sponge_eq` ([FiveBytes](../../shared/quorum/lean/Sponge/FiveBytes.lean)) shows that the sponge absorbs the padded strings whose blocks the bounds count.

Besides the statements over oracles, these are the files to read.

| For | Files |
|-|-|
| the bounds (about 300 lines) | Stmt, Clock, Priced, Cca, Kem, Reads and Place in SpongeEnd; Def, Machine and OKemFips203 in Sponge; Fips203 in Kem, which the statements over oracles use too |
| the forms that end at IND-CCA | ToCca in SpongeEnd |
| the forms on the relation of runs | Stmt in StepsSponge |
| the step from binaries to oracles | Keep, Steady, TiedDef, and Shows with the definitions that it calls, in SpongeEnd; Kit, Spec and Refines in SpongeProg; Sha, FullDef, FiveStmt, FiveDef, Stmt and Sim in Sponge |
| the solvers, named in End, EndT and EndC | Red and TimeRed in SpongeEnd; Def and TimeDef in SpongeKem and in SpongeJoin |

## Layout and build

The Lean modules, 316 for ML-DSA-65 and 312 for ML-DSA-87, are spread over the `lean` folder of the parameter set and `shared/quorum/lean`.

| Folder | Content |
|-|-|
| SpongeEnd | statements, end theorems, and the step from a binary to $`\mathcal{P}`$ for each $`\pi`$ |
| Sponge | the sponge on $`\pi`$, the simulator, indifferentiability, the machine with $`\pi`$, ML-KEM on oracles |
| SpongeProg | specification and refinement proof with ML-KEM over an oracle |
| SpongeJoin | the step from the program to the typed model, for this KEM |
| SpongeKem | the step that separates $`\mathsf{J}`$ and $`\mathsf{PRF}`$ from the signer's hashes, and `spread` |
| StepsSponge | the statements on the relation of runs |
| [check](check) | the list of theorems whose binaries the build compares with the files, and the script for `--run` |
| [tests](tests) | runs over other permutations, with their results |

The proofs are part of the build of each parameter set. Run this from the folder `machine`:

```
for s in build audit basis lock replay generated signs; do ./check.sh $s WORK quorum-65 || break; done
```

WORK is a folder outside the tree. The stage `signs` also runs the default cases of the tests below, which add numba, llvm-objcopy and llvm-objdump to the dependencies.

## Tests

Two points have no theorem behind them: that an honest run over $`\pi`$ succeeds, and that a binary contains just one routine for Keccak-<i>f</i>. The tests are aimed at both.

```
tests/run.sh MOULIN WORK [CASES]
```

Here MOULIN is the `moulin` folder of one of the two parameter sets, and WORK a fresh folder. [The script](tests/run.sh) runs the binary for the local processor. The default cases, `scan twin 9 0 3`, finish in close to two minutes on two to four cores. The case `wide` lasts close to ten. The tests rely on gcc, as, llvm-mc, llvm-objcopy, llvm-objdump, and Python with numpy, numba and cryptography. The cases passed without exception on a Xeon and on an Arm virtual machine that reports part 0xd41, for ML-DSA-65 ([x86-64](tests/results-x64.txt), [AArch64](tests/results-a64.txt)) and for ML-DSA-87 ([x86-64](../../quorum-87/sponge/tests/results-x64.txt), [AArch64](../../quorum-87/sponge/tests/results-a64.txt)).

*Runs over four permutations* (cases 0–3, [play.py](tests/play.py) and [perm.c](tests/perm.c)). In the loaded binary, `keccak_f` is overwritten by a jump and traps. The jump leads to code that applies a permutation and fills free registers with junk. Case 0 uses Keccak-<i>f</i> itself. Cases 1–3 use other permutations, in which two values are swapped to preserve the pair of cSHAKE256. Both the Python reference and the compiled coordinator hash with that same permutation. With a 3-of-5 committee, a case runs `make`, a key generation, another with a modified ciphertext, the fingerprint table through the entry point `hear`, a batch, six phases and a resharing. Four of the phases sign messages whose hash input matches in length the input of $`\mathsf{J}`$ or of $`tr`$, one phase has a silent holder, and five or six finish with a signature. A party's 14 entry points are all exercised, 499 calls per case, and both parts of each reply agree with the reference. The reference's verifier, run over the permutation, accepts all the signatures. The standard verifier accepts them in case 0 and in no other.

*Controls.* In case 9 the fixed pair is not kept: `make` agrees, and the first start differs. If the reference uses a different $`\mathsf{J}`$, `first` diverges after the changed ciphertext. Case `twin` adds a second copy of `keccak_f`, and the scan detects it.

*A large committee* (`wide`): 85 of 128 with $`\kappa = 22`$ over permutation 3, two phases, on the binary alone. The heaviest single call, in both parameter sets a call of `step`, made 1,251,012 calls to `keccak_f` at ML-DSA-65 and 1,705,208 at ML-DSA-87. The figures were counted in these runs and are not bounds.

*The scan* ([scan.py](tests/scan.py)) inspects both binaries. The round constants with four or more bits set occur in one table, and nothing except `keccak_f` references it. The 58 rotations are all in `keccak_f`, and three direct calls, from `sponge_absorb` and `sponge_squeeze`, target it.

The tests make no comparison of stores, reveals or leakage. No test covers corruptions, the entry point that assembles a signature, the coordinator's binaries or $`\kappa = 1`$. The scan examines constant tables, rotate instructions and direct calls and nothing else, and the runs exercise the paths they take.

## The solvers' work

The theorems bound query counts rather than time, and they carry no content without the running time of the five reductions: `reduction` and `reductionA` in [End](../lean/SpongeEnd/End.lean), `reductionT` in [EndT](../../shared/quorum/lean/SpongeEnd/EndT.lean), and `reductionC` and `reductionCA` in [EndC](../../shared/quorum/lean/SpongeEnd/EndC.lean). The parts these reductions have in common with the reductions over oracles are in [REDUCTIONS.md](../REDUCTIONS.md). The counts here are estimates worked out by hand from the definitions, and [the proof page](../../../proofs/sponge.md#5-the-solvers-work) explains what they mean for how far the bounds reach. Sizes are given for ML-DSA-65, and the ML-DSA-87 sizes appear in brackets.

| Part | Function | Work |
|-|-|-|
| [`joined`](../../shared/quorum/lean/Sponge/FiveDef.lean), `step`, `capped`, `parse`, `block` | answers a call of $`\pi`$: finds a stored pair or a node, drops paths of more than $`\Lambda`$ blocks, reads the path as function, input and output block, and asks four blocks of 64 bytes | three look-ups and 200 random bytes; for paths see below |
| [`wrapP`](../../shared/quorum/lean/SpongeEnd/Red.lean), [`showsOn`](../../shared/quorum/lean/SpongeEnd/Bin.lean) | `wrap` of the reductions over oracles; runs the hash code on zeros, with `keccak_f` as one step | one call of the code, with its leakage for each block of 136 bytes |
| [`text`](../../shared/quorum/lean/SpongeEnd/Red.lean), [`asking`](../../shared/quorum/lean/Sponge/Sha.lean) | the procedure `kem_sha` asks oracles; $`\mathsf{H}`$ and $`\mathsf{G}`$ first ask SHAKE256 and drop the answer | further queries in each call of ML-KEM |
| [`askR`](../lean/SpongeJoin/Def.lean), `answerT`, `red`, `redA`, [`redTA`](../../shared/quorum/lean/SpongeJoin/TimeDef.lean) | as over oracles; inputs of SHAKE128 under 1,800 bytes, which include the names of $`\mathsf{H}`$ and $`\mathsf{G}`$, and second blocks of $`\mathsf{PRF}`$ go to the table $`O`$ | one test more |
| [`turn`](../lean/SpongeKem/Def.lean), `ahead`, `turnA`, [`turnT`](../../shared/quorum/lean/SpongeKem/TimeDef.lean) | answers first blocks on inputs of 33 and of 1,120 [1,600] bytes from $`O`$, unless they start with an answer on 1,952 [2,592] bytes; asks $`\mu`$ ahead | one look-up; two queries for a request |
| [`tblLaw`](../lean/SpongeJoin/Def.lean), `plantT` (lattice solvers) | draw the uniform strings and $`O`$, and plant the streams of ExpandA | one NTT and 1,024 random bytes for a stream, also for those of the solver's own ML-KEM |
| [`envOf`](../lean/SpongeJoin/Def.lean) (against ML-KEM) | reads a matrix from $`O`$ | 480 [896] points for each $`\rho`$ |
| [`mlkemAt`](../lean/SpongeEnd/Kem.lean), [`ccaOf`](../../shared/all/lean/Model/SK/CcaOf.lean), [`ccaA`](../../shared/quorum/lean/Model/AK/CcaDef.lean) | ML-KEM on $`O`$ | at most 250 points for a call or key, with repeats cached |

The definitions draw tables in full, whereas a solver draws them as it reads them. The new parts do not use `choose` or `epsilon`, their classical tests are over finite data, and they reach only one value of Keccak-<i>f</i> ([`pinned`](../../shared/quorum/lean/Sponge/Def.lean)) and no table of $`\pi`$. The counts assume that the following values are kept once computed: that state, the lowered functions, streams, matrices, entries of SampleInBall, and the committees after corruptions. Events are streamed. Without such caches, [the adaptive solvers](../../../proofs/moulin-quorum-adaptive.md#6-the-work-of-the-solvers) need work exponential in the number of corruptions. The proof of the bound on the lengths that honest code hashes covers runs of the program only.

### Long paths

A call of $`\pi`$ is 200 bytes long, yet its path may run to $`\Lambda`$ blocks, and at $`\ell = 2^{32}`$ that is $`2^{26.6}`$. The theorem `brief` proves that a new node has $`\Lambda`$ blocks at most and that the strings queried are shorter than $`168(\Lambda + 1)`$ bytes. Following the definitions, a string is approximately $`136\Lambda`$ bytes long, which means that the four queries of a call write out $`544\Lambda = 2^{35.1} + 4\ell`$ bytes. $`H`$ receives the first blocks of SHAKE256, and `parse` passes over a path some 30 times although once would suffice.

There is an adversary that incurs this cost. It chains $`\Lambda - 1`$ calls and then, with each further call, appends a last block, all blocks ending in the byte 0x9F. About $`544\Lambda q_\pi - 272\Lambda^2`$ bytes are then asked, a quarter of them from $`H`$, and a table in list form compares as many as $`68\Lambda\hat{q}'^2`$ bytes among its $`\hat{q}'`$ entries. The cap ceases to bind from $`\ell = 136q_\pi`$ onward, and the three counts are then $`272q_\pi^2`$, $`68q_\pi^2`$ and $`363q_\pi^3`$. Nothing in the premises keeps $`\ell`$ below this. The figures under the cap are valid for forgeries on short messages or for verifiers that refuse long ones, where a long one is no win.

Paths can be shared (a sketch). A string is stored as a node of a tree of blocks, which keeps the flags of `parse` and the state of the parser in [`route`](../lean/Moulin/JPtDef.lean). A second tree does without block number and key. Below `route`, strings are only keys of look-ups.

### Time

The table counts steps on bytes. These are added to the time of the adversary, to $`O(\ell)`$, and to $`h`$ honest calls with each move, where $`h`$ is about 6, or $`2j + 8`$ for a run that is patched $`j`$ times at corruptions. [Table 1 of the proof page](../../../proofs/sponge.md#4-the-theorem) computes the first two rows for static corruption, with $`\ell = 2^{32}`$.

| Form | Steps |
|-|-|
| one list, with the caches above | $`68\Lambda\hat{q}'^2`$ |
| maps, with strings written out | $`O(\hat{q}')`$ look-ups and $`544\Lambda q_\pi`$ |
| shared paths: distinguisher for MLWE, adversary against ML-KEM | $`O(\hat{q}')`$ look-ups and about $`2^{13}`$ for a call |
| shared paths: solver of SelfTargetMSIS | as the row above, and $`136\Lambda q_\pi`$ bytes sent to $`H`$ |

The passes of `parse` and `route` multiply the second row by between 8 and 16 when strings are arrays. The form with one oracle doubles both the strings and the fourth row. On our reading, the named solver outputs a $`\mu`$ of 64 bytes, which makes its check read $`H`$ on 832 [1,088] bytes. A solver that itself answers other lengths wins equally often, as answers of $`H`$ are independent. It runs in the time of the third row, but it is not the named term. Memory scales as in the second and third rows. The forms with one oracle add [the costs that they have over oracles](../THEOREMS.md#4-selftargetmsis-with-one-oracle). No theorem writes out the forms on maps or trees.

The predicate `Reads` limits how far the adversaries against ML-KEM depend on $`O`$ but not their work, and the proof selects its witness. Their game can be won with few reads and unbounded time, by a search for the secret key, and this is why the assumptions are made on the named terms.

## Limits

- *Claims not transferred.* They comprise quantum queries, the static game with the clock, a corruption that reveals the coins of `make`, consistency, shares and disputes (`sure`, `hidden`, `heard`, `aligned`, `locked`, `parted`), counts of signatures, the guess of the corrupt sets, the claims on output, the coordinator, the entry that assembles a signature, and the printed C and Rust. Over $`\pi`$, wiping of registers, stack and workspace is not restated, and time is restated only through `steady`.
- *From $`\pi`$ to Keccak-f.* This step is heuristic. A binary containing a second Keccak-<i>f</i> routine could satisfy every statement; neither the scan nor the runs found any.
- *Single stage.* The committees and the adversary are fixed before $`\pi`$, and $`q_\pi`$ also counts earlier calls. Neither calling programs nor leftover values make calls to $`\pi`$. The calling program in [moulin/caller](../moulin/caller/README.md) uses compiled Keccak-<i>f</i> to hash secrets, links and approvals ([hash.h](../moulin/caller/hash.h); its SHA3-512 is ML-KEM's $`\mathsf{G}`$). None of these calls is counted. They lie outside all theorems, as do coins from a Keccak-based generator and other programs or parameter sets on the same $`\pi`$.

## Related work

Sources for the proofs are listed on [the proof page](../../../proofs/sponge.md#credit). Further treatments of schemes over an ideal primitive include [Bellare, Davis and Di, 2023](https://eprint.iacr.org/2023/298), [Chiesa and Orrù, 2025](https://eprint.iacr.org/2025/536) and [Fehr, Huang and Kastner, 2025](https://eprint.iacr.org/2025/1749). Separation by length is covered in [Davis et al., 2022](https://eprint.iacr.org/2022/246), Appendix B, and IND-CCA in another model in [Duman et al., 2021](https://eprint.iacr.org/2021/1351), Theorem 3.1.
