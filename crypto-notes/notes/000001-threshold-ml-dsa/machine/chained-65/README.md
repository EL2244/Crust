# Chained Moulin at ML-DSA-65

This folder provides [chained Moulin](../../ideas/test-hidden/moulin-quorum.md#chained-moulin), a threshold signer for the unmodified ML-DSA-65 verifier, in three forms: a program, binaries for x86-64 and AArch64, and Lean proofs about both. A committee of $`N \le 128`$ parties shares a key, working through an untrusted coordinator. The threshold is $`T \ge 2f + 1`$, with at most $`f \ge 1`$ of the parties corrupt. The parties generate the key without a dealer. They then prepare packed batches of 32 nonces on [the lighter layer](../../specs/moulin-lighter-layer.md) under [the sealed layer](../../specs/moulin-majority.md#15-the-sealed-layer), sign in online phases of three rounds in which all signers of the batch answer, and reshare the key to a new committee. ML-KEM-768, running inside the proved code, supplies the pair keys.

For the protocol see [the specification](../../specs/moulin-quorum.md#11-chained-moulin), and for its statement on bytes see [SPEC.md](moulin/SPEC.md). The claims are explained in [the proof file](../../proofs/moulin-quorum.md#10-chained-moulin) and stated with all their conditions in [THEOREMS.md](THEOREMS.md). The rules for callers, operators and users under which they hold are collected in [RULES.md](RULES.md). Costs are reported in [the benchmarks](../../benchmarks/designs/moulin-quorum.md).

[chained-44](../chained-44/README.md) is the same program, instantiated at ML-DSA-44. The two programs share THEOREMS.md and RULES.md. Each folder is built separately, as modules with the same name can differ between folders. Keys are not transferred between programs.

## Theorems

Lean proves the theorems below from its three standard axioms. SHAKE128, SHAKE256 and cSHAKE256 are taken to be random oracles, and the committees, with their corrupt parties, are fixed beforehand. The adversary plays the network and the coordinator, picks the coins of all runs and clones processes between calls. A party is *good* in a session when it is honest and is not cloned or reset in that session. The claims assume that each batch has a good signer and that each key run (a key generation or a resharing) has a good party.

If the adversary makes $`q_H \le 2^{120}`$ classical hash queries and $`n \le 2^{59}`$ other moves, of which $`g`$ start or clone a key generation at a party, then its probability of forging or causing a fault is at most

```math
1.05\,\bigl(g\,(1.52\,\varepsilon + 2^{-195} + \sigma) + \varepsilon_{\rm K} + \delta\bigr),
```

where $`\varepsilon`$ sums the advantages against MLWE and SelfTargetMSIS at the parameters of ML-DSA-65, $`\varepsilon_{\rm K}`$ is an advantage against ML-KEM-768 on many keys, and $`\sigma`$ and $`\delta`$ are [small terms](../../proofs/moulin-quorum.md#10-chained-moulin). The term $`\delta`$ contains a bound on the largest chance of one ciphertext, which is a premise. Apart from `On.secureCca`, the bounds reduce to the game on ML-KEM under this premise, and those on forgery and on shares also reduce to the two lattice problems. They count queries rather than time.

The bound for quantum queries has the same cap on queries but ends before it. A search among the $`2^{225.3}`$ challenges lies inside $`\varepsilon`$ and, [priced with no bound on depth](THEOREMS.md#forgery-with-quantum-queries), makes the bound trivial from $`2^{109}`$ queries at $`g = 25`$. At the cap the small terms reach $`2^{-5}`$ and grow with $`g`$.

The main theorems appear in the table below, under the namespace `Threshold.Moulin`. The Check files for [the program](lean/Moulin/Check.lean), [the binaries](lean/MoulinBinary/Check.lean), [honest runs](../shared/chained/lean/Honest/Check.lean) and [the forms on the relation of runs](../shared/chained/lean/StepsChained/Check.lean) print the axioms behind the main ones among the 250 listed theorems, with the other modules named in [THEOREMS.md](THEOREMS.md).

| Theorems | Claim | Statements |
|-|-|-|
| `secure`, `secureQ` | A bound on the chance of a fault or, while every session has a good party, of a signature under a key that a key generation has reported, on a message for which no set of $`T`$ or more signers has answered a request at all its honest parties; for classical and for quantum queries. | [Game](lean/Moulin/Game.lean), [Stmt](lean/Moulin/Stmt.lean), [QStmt](lean/Moulin/QStmt.lean) |
| `secureT`, `secureTQ` | The same bounds under a second premise, in a game that keeps a clock: with at most $`f`$ corrupt, at most $`2f`$ parties of a committee are corrupt or [act twice](../../proofs/moulin-quorum.md#the-clock) in each window. Either premise suffices. | [Clock](lean/Moulin/Clock.lean), [ClockQ](lean/Moulin/ClockQ.lean) |
| `sure`, `hidden` | Bounds on the chance that the following fails while every session has a good party: reported sharings hold one sound key, and no whole share of $`\mathbf{s}_1`$ of an honest party in a reported sharing is found; classical queries. | [Sound](lean/Moulin/Sound.lean), [Hidden](lean/Moulin/Hidden.lean) |
| `refines`, `tied_all`, `fits_exists` | Each call of the game follows the specification in Lean, does not fault, and wipes the listed parts of the store. | [Refines](lean/Moulin/Refines.lean), [Wire](lean/Moulin/Wire.lean), [Wiped](lean/Moulin/Wiped.lean), [Fits](lean/Moulin/Fits.lean) |
| `blank_refused`, `On.blank_refused` | On the inputs of the game, a start of a key run that reads a blank ML-KEM key, one whose vector $`\hat{\mathbf{t}}`$ is 0, gives an empty reply, reveals nothing and starts no process; on the program and on both binaries. | [Moulin/Blank](../shared/chained/lean/Moulin/Blank.lean), [MoulinBinary/Blank](../shared/all/lean/MoulinBinary/Blank.lean) |
| `Hon.honest_*` | With no corrupt party and no blank key in a key run, runs end and an online phase gives its outcome, outside listed exceptions; on the program text only. | [Code](lean/Honest/Code.lean), [Signs](lean/Honest/Signs.lean), [Links](lean/Honest/Links.lean) |
| `On.secure`, `On.secureQ`, `On.secureT`, `On.secureTQ`, `On.sure`, `On.hidden` | The games above on both binaries, with the same bounds, for calls that keep [section 3 of RULES.md](RULES.md#3-calls-of-the-binaries), with hash calls as oracles and with branches and addresses revealed. | [Call](../shared/all/lean/Processor/Call.lean), [Stmt](lean/MoulinBinary/Stmt.lean) |
| `On.secureCca` | The classical bound on forgery down to IND-CCA of ML-KEM, at a factor of keys times ciphertexts and under a premise on failures of decapsulation. | [CcaEnd](lean/MoulinBinary/CcaEnd.lean) |
| `On.carried`, `On.shown`, `On.joins` | At valid layouts, and where the program does not fault, a call of a binary has the events of the program, reveals only what public values determine, and returns with stack, workspace and the free registers that its code can name set to zero. The caller clears the other registers. | [Keep](../shared/all/lean/MoulinBinary/Keep.lean), [Time](../shared/all/lean/MoulinBinary/Time.lean), [Shown](../shared/all/lean/MoulinBinary/Shown.lean), [Joined](../shared/chained/lean/MoulinBinary/Joined.lean) |

A call that never returns is a fault, which makes it a win for the adversary ([runs](../../proofs/machine-code.md#6-runs-without-a-count-of-steps)). The games under `On` take a program chosen to give the events of each call. The namespace `Free` restates the six games for every program giving the events of the calls that end, and restates `carried`, `asm_carried` and `shown` on the relation of runs ([Stmt](lean/StepsChained/Stmt.lean), [Hidden](lean/StepsChained/Hidden.lean)).

Controls show [a machine with a known key](lean/Moulin/Loses.lean) losing the game, [honest key generations and batches](lean/Honest/Plays.lean) as plays of the game, [starts on blank keys](../shared/all/lean/Honest/BlankControl.lean) passing the other tests on task, room and keys, and [small binaries with planted leaks](../shared/all/lean/MoulinBinary/Controls.lean) satisfying no statement about single calls. Controls for the other games are listed in [THEOREMS.md](THEOREMS.md#controls-of-the-game).

The definitions under the statements, which [section 6 of THEOREMS.md](THEOREMS.md#6-text-to-be-read) identifies, have to be read. For the reductions, only their running time needs reading. The file [claims.lock](../claims.lock) stores a hash per statement, computed over the statement and the definitions under it.

## Building and running

    for s in build audit basis lock replay generated signs; do ../check.sh $s WORK chained-65 || break; done
    make -C moulin/binary OUT=DIR                        # calling program and coordinator on the binary for this processor
    make -C moulin/caller GEN=../gen OUT=DIR             # the same on printed C
    moulin/caller/demo.sh DIR WORK                       # key generation, test, resharing, test, retiring

The first command builds 2,527 modules in a folder `WORK` outside this tree. Its steps are described in [the guide to machine/](../README.md). For each `make`, `DIR` is an empty folder given by its full path, and the demo's `WORK` is a new folder. The demo requires flock, the Python cryptography package with ML-DSA support, and a large `ulimit -l` (or, for tests only, `MOULIN_UNLOCKED=1`). The commands `moulin` and `coord` are documented on [the page on the calling program](moulin/caller/README.md).

[The tests](moulin/tests/README.md) check printed C, printed Rust and both binaries against a second program in Python. They also measure acceptance rates, trace timing and residue, and inject faults. The command `bash moulin/tests/all.sh OUT full` runs the tests in the folder `OUT`, and `quick` in place of `full` runs the short ones. Individual scripts can leave files next to them, which is why they run in a copy of the tree. The binaries have run on Xeon and EPYC servers ([results](moulin/tests/results-x64.txt)) and on an Arm virtual machine that reports part 0xd41 ([results](moulin/tests/results-a64.txt)).

## Layout

This folder's Lean modules are located in lean/ and in [shared/](../shared) under all and chained, as listed in [claims.txt](../claims.txt). Both places use the same module names.

| Place | Content |
|-|-|
| Lang, Processor, Small | [the language](../LANG.md) with its leakage, logic and printers; calls on the processor model; the back end |
| Fips, Kem | FIPS 202, 204 and 203 as definitions, and ML-KEM-768 as a program with its proof |
| Moulin | games, the specification on bytes, statements, reductions and final theorems |
| MoulinProg, Prog | the program and the proof that it refines the specification |
| MoulinBinary, Steps, StepsChained | statements and proofs on the binaries |
| Honest | honest runs |
| Caller, CallerProg, CallerBinary | the tests of the calling program: statements and the game with calling programs; the program and its contracts; the binaries |
| Model | the typed model of the protocol and its proof |
| Calls, Oracle | calls, encodings and samplers; oracles and streams |
| [moulin/gen](moulin/gen) | C and Rust printed from the program |
| [moulin/binary](moulin/binary) | the binaries (437,760 bytes on x86-64 and 321,328 on AArch64, with 1,152,624 bytes of workspace), headers, [maps for their listings](../README.md#reading-the-binaries), Makefile |
| [moulin/gen-caller](moulin/gen-caller) | the tests and hashes of the calling program, in C printed from a proved program |
| [moulin/caller](moulin/caller) | the rest of the calling program, and the coordinator, written in C by hand |
| [moulin/ref](moulin/ref) | a second program in Python, for comparing replies only |
| [moulin/tests](moulin/tests), moulin/honest/tests, moulin/binary/tests | tests, on the drivers and leakage tools of [kit/](../kit) |
| moulin/check, moulin/check-binary, moulin/binary/check | what build.py runs to compare the binaries with the terms and to sign |

Modules named Tool generate code and hints and are not trusted by any theorem. Proofs use neither the tests nor the Python.

## Trusted components

[The proof file on machine code](../../proofs/machine-code.md#8-assumed-trusted-and-owed-by-the-caller) lists what the binaries assume and trust: Lean's kernel, the processor model, the script that compares the proved bytes to the files, the linker, the processors and the standards in note 000014. Three of those entries appear here in a particular form.

- The C text of the calling program has 540 lines (moulin.c, system.c, system.h, glue.c, checks.c, sheet.h). It is responsible for storage, coins, approvals, clock and links. Its tests on bytes and its hashes are the entries of a second proved program with separate binaries. A theorem extends the bound on forgery to a model of the calling program ([section 8 of THEOREMS.md](THEOREMS.md#8-the-tests-of-the-calling-program)). The C text's match to this model rests on reading and tests. [Its page](moulin/caller/README.md) shows which rules it complies with and where it falls short.
- Leakage aside, the syntax trees of the printed C and Rust produce the same events as the program in runs that do not fault. The bounds, however, are not stated for them, and the printers and compilers are trusted. The build in moulin/binary, and no other, runs the entries without trusting a compiler. rustc can compile masks into jumps, as [at ML-DSA-44](../chained-44/README.md#printed-rust) (cf. [Pornin, 2025](https://eprint.iacr.org/2025/435), section 2), and in compiled code, values that depend on secrets can remain in registers.
- ML-KEM is built on Keccak itself and is assumed independent of the three oracles, even though its inputs can coincide with theirs.

The coordinator need not be trusted against forgery, and it comes with no proof. It can halt any run, and no theorem addresses its findings on cheaters in batches. Between online phases it spends one extra round trip waiting for the empty answers to the reclaim.

## Limits

**Corruption.** The corruption model is static. A party that is corrupted or read at any time belongs to the $`f`$ from its set-up onward, and $`f + 1`$ such parties of a committee, current or old, expose the key. A machine that is restored or resumed from a snapshot, and each party it hosts or decides for, belong to the $`f`$, for its approvals replay. Flipping one bit of a store can reveal a share.

**Clones and repeated coins.** Unread clones of processes, made between calls, and reused coins of runs (never those of a party's set-up, D1) accumulate. The theorems allow for them at $`T - 1 - f`$ parties of each committee throughout the lifetime of the keys, or else, for forgery and using the clock, at $`f`$ parties in each window. The same one of the two counts has to cover all committees, current and old, and a clock failure at any party or at any time voids the second count retroactively. Moreover, any session with no good party makes the bounds trivial for all keys of the family.

**Used stores.** The program does not check that a start receives an all-zero store (D4). A nonzero public part lets two valid signatures share a nonce, from which the key follows ([stale.py](moulin/tests/stale.py)).

**Dither.** The bound of the layer is valid only if the dither stays hidden. From the transcript and any one of the secret, a stored share or a store of a party, its dither can be computed.

**Silence and cheating.** One signer that goes silent or sends false values aborts an online phase, which burns up to three nonces or the whole batch. Online phases, key runs and loading the key among $`2f + 1`$ signers attribute no blame.

**Sizes.** A packed batch with packing factor $`\kappa \ge 2`$ must have both $`T`$ parties and $`2(f + \kappa - 1) + 1`$. At 3 of 5, and at 17 of 25 with $`\kappa = 5`$, this amounts to the whole committee, and in those cases one silent party stops the batch. The program issues a key to a committee of fewer than $`2f + 3`$ parties even though such a committee cannot sign. The calling program refuses it, and nothing else does.

**Rules outside the games.** No game models the rule that old shares be erased (D9) or the binding of persons and use to a key (D2).

**Notion.** The notion is weak unforgeability with public $`\mathbf{t}`$. Signatures are not distributed as in FIPS 204, and no theorem states a rate of signatures. The count of requests spans the batches of one set of signers, which is more lenient than the count of [majority Moulin](../../specs/moulin-majority.md), a design that differs also in taking its pair keys from ML-KEM-1024. SelfTargetMSIS treats SampleInBall as a second oracle.

**Caps.** Each call of each party counts toward the caps, which cover fewer than the $`2^{60}`$ attempts of a [long-term key](../../map.md#overview). No code tracks them.
