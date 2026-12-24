# Second kernels

A Lean proof trusts Lean's kernel. To reduce that trust, the [proofs](../../README.md) of [this note](../../../README.md) on P-384 and P-521 can be replayed in three other kernels, separately from [the full run of `verify.sh`](../../README.md#build). These replays do not include [the proofs against Sail](../../sail/README.md#checking). Two of the kernels work module by module: [lean4lean](https://github.com/digama0/lean4lean), which reimplements Lean's kernel in Lean, and [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel written in Rust. The third is con-leche, a kernel shipped with [a later release of Lean](../../../REQUIREMENTS.md). It handles the headline theorems of our [C and Rust](../../../code/small/README.md) and [Go](../../../go/README.md) implementations, the theorems that [the list of theorems](../../THEOREMS.md) states in words together with their axioms.

A few theorems outside these implementations, including the exact step count of the inversion for 384 bits, rely on [compiled evaluations](../../../SOUNDNESS.md#t2-compiled-evaluation). These are checks that compiled code performs through `native_decide`, and they trust Lean's compiler. The kernels lean4lean and nanoda take them as axioms without checking them.

## The C, Rust and Go implementations

The checks for [the C and Rust implementations](../../NistP/Small/README.md) and [the Go implementation](../../NistP/GoSmall/README.md) replay the modules on those implementations in `leanchecker` (Lean's own kernel), lean4lean and nanoda. They also replay every module in `NistP` (the project's Lean directory), in `Isa` (the processor model) and in note 000014 (the standards) that those modules depend on, including the modules on the [routines](../../NistP/Routines/README.md). They reject any module that declares an axiom ([replay.py](../../NistP/GoSmall/gate/replay.py)). The check for C and Rust does not replay its controls (injected faults and other tests on which no theorem depends). `Fastp`, the Lean translation of the Rust implementation's crate, and Aeneas's library are not replayed by these checks: `verify.sh aeneas` replays them in `leanchecker`, and nanoda takes the constants of these libraries as given.

In both checks, con-leche acts as a fourth kernel, counting Lean's own, and checks the headline theorems in `NistP/Small` and `NistP/GoSmall` together with everything they depend on, including Mathlib. `verify.sh third` runs only this step, after the `audit` stage, which audits the build and writes out the list of theorems.

[REPLAY.txt](../../REPLAY.txt) records which modules each kernel has accepted. It has no complete run of con-leche over the headline theorems of these files and none of `verify.sh second` or `third`. con-leche has a bound on steps, and the long evaluations in these proofs can reach it. In that case con-leche gives no verdict, `replay.py` reports `refused`, and the stage fails.

## All modules: `second.py`

`leanchecker` runs the compiled modules through Lean's kernel once more. `second.py` applies two other kernels to them, and to the library modules they depend on, Aeneas's among them. The first kernel, lean4lean, follows the design of Lean's kernel. The second, nanoda, reads the [lean4export](https://github.com/leanprover/lean4export) format. The note's claims [do not count this optional run](../../../SOUNDNESS.md#reducing-trust-in-lean).

    python3 tools-machine/second.py          # build, controls, run, link; or sh tools-machine/verify.sh second
    python3 tools-machine/second.py run I N  # a part of the modules, on one of N machines

A run of `second.py` succeeds if the build matches the one that `verify.sh audit` recorded, if lean4lean and nanoda accept every module, if the link step (which checks the constants that nanoda takes as given from other modules) reports no fault, and if the controls give the expected outcomes.

A successful run does not cover the compiled evaluations (both kernels treat them as axioms), Lean's loader for compiled files, the primitive operations on literals, unsafe and partial constants, or the drivers in this directory, which pass the modules to the two kernels.

Aeneas's library declares ten axioms, which `second.py` lists in `AENEAS` and admits only in the modules that declare them; the module [`Audit`](../../NistP/Small/Aeneas/README.md#checking) and `scripts/basis.py` check that our theorems do not rest on them. The list comes from reading the library, and no run over its modules is recorded.

## Sources and drivers

The sources are fetched at pinned commits or taken from the directory `SECOND_SRC`, and their SHA-256 is compared with `SOURCES` in `second.py`. [`edit.py`](../edit.py) changes two of them by files that name their lines by number and hold only our text; it checks the hash of each file before and after, and `--diff` prints the changes.

* [`lean4lean.edits`](lean4lean.edits) substitutes the quick conversion test of Lean 4.34 (two terms are the same term, or this pair was found equal before) for the original one. The driver is [`Replay.lean`](Replay.lean).
* [`Xport.lean`](Xport.lean) produces a file for each module, in which constants from other modules are listed as given. With [`nanoda.edits`](nanoda.edits), nanoda accepts such constants as given and carries out some steps of its conversion check the way Lean's kernel does. In those steps nanoda is not independent of Lean's design.
* con-leche reads the output of the exporter whose source comes with its release of Lean. [replay.py](../../NistP/GoSmall/gate/replay.py) compiles a copy of that exporter which prints long numerals by halves but leaves what is exported unchanged.
* [`feed.py`](feed.py) computes hashes of the input to nanoda. `second.py link` confirms that every constant taken as given is checked, with the same statement, in an earlier module.
* `second.py controls` checks that sound modules pass and that a false theorem, a forged axiom, `sorry` and altered proofs fail.
