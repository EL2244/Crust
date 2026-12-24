# Lean

This folder holds the proofs about the x86-64 and AArch64 binaries of ML-DSA-44, -65 and -87 (Algorithms 6 to 8 of FIPS 204, with bounded loops). The binaries, which run on the processor model of [note 000015](../../000015-processor-model/README.md), and a C source are generated from one program in a small language defined in Lean.

The first theorems bound the chance of a forgery against the binaries by the advantages of explicit reductions to MLWE, SelfTargetMSIS and MSIS. The adversary may be classical or quantum, and each SHAKE call is one step of a random oracle. A classical variant runs the sponge code over a random permutation. Further theorems give completeness against classical adversaries and, for single calls, agreement with the [transcription](FIPS.md) under SHAKE, clearing of workspace, stack and the registers that a call may leave changed, and constant time for an observer with all rules of the model but those on reloads and on vector multiplication.

Each parameter set has 41 [main theorems](common/Challenge.lean) and 80 pins ([Pins](common/Pins.lean), [PinsWork](common/PinsWork.lean)), claims that test the definitions. The proofs rely on Lean's three standard axioms and never on compiled evaluation. The three sets come to around 139,000 lines between them, 76,000 of them shared. Beyond the bytes of the binaries, the parameter lists of the entry points and the reductions, the meaning of the main forgery bounds is fixed by about 800 lines of definitions, plus 256 for complex amplitudes, and by the definitions that they take from other notes ([trusted base](../SOUNDNESS.md#trusted-base)).

## The machine

Theorems in note 000015 relate the model, which fetches and decodes bytes, to the Sail models. [Machine](shared/Machine/) adds the registers of the two C conventions, ranges of memory, the observer and a list of the instructions that may run: moves, unsigned arithmetic, logic, shifts, rotations, multiplication, division, comparisons, conditional moves, jumps and calls, and, on 128-bit registers (SSE2, Neon), lane-wise addition, subtraction, 16-bit products, logic, shifts by a constant and broadcast. Other instructions fault. [Processor](common/Processor/), [Runs](common/Runs/) and [Sponge/Machine](common/Sponge/Machine.lean) define calls, callbacks, hash calls, runs and the step for a permutation, which takes the place of Keccak-f.

These definitions are trusted. Pins restate what an instruction and a callback show and may touch; entire calls are [tested](models/README.md) against processors. For a hash call the pins restate only that it shows its address, and are silent on the step for a permutation. The claim `carried` computes the leakage of the hash code from what the hash call shows.

The proofs show that validated bytes make public the same values as the program and return the same result, provided that the program does not fault and that the call is set up as required. They compute with a [small machine](shared/Small/Core.lean), each of whose steps is [proved](shared/Small/Bridge/Step.lean) to be, from related states, a step of the model. No statement relies on the meaning of this machine. Its operations are read by the leakage transformers, the maps from the leakage of the program to that of a binary. The page on tests [lists](models/README.md#the-models-in-this-repository) the models that the notes use.

## Sources

The games, the reductions with their proofs, the bounded forms of Algorithms 6 to 8 and of the samplers, the language with its logic and compiler, calls on the processor model, and the model of quantum algorithms are written for these notes. The development imports the processor model from note 000015, the standards from [note 000014](../../000014-standards/README.md), and distributions and programs that query oracles from [note 000010](../../000010-single-framework/README.md). The [bridge](bridge/) also reads files of [note 000003](../../000003-fast-mlkem-mldsa/README.md) (fast ML-KEM and ML-DSA). The analysis of rejected attempts and what depends on it import [Mathlib](https://github.com/leanprover-community/mathlib4), as does the ranking of words, for binomial coefficients.

The methods derive from works that the [paper](../writeup/verified-ml-dsa.pdf) cites, including leakage in the security game, leakage transformers, validation of register allocation, one-way to hiding, adaptive reprogramming, the regularity theorem for modules over a split ring, the classical step to one oracle, the swap-or-not shuffle and cycle walking under the step that also admits quantum queries, and the bound for single-block inputs to a sponge.

[Note 000001](../../000001-threshold-ml-dsa/README.md), on threshold ML-DSA, imports the folder [shared/](shared/) and uses a larger version of the language, the model of calls into a binary and the compiler. Its machine-code proofs also share with ours the modules for oracles, for the sponge and for the step from SelfTargetMSIS with two oracles to its usual form with one. In the rest of its proofs, several steps are proved separately.

## What is not covered

- No theorem bounds the total running time of the reductions or composes calls with runs of Sail.
- A processor's timing is assumed to depend only on what the observer shows. Fault injection, power, transient execution and prefetching are outside the proofs.
- The games have no keys that the code did not generate. The proofs omit the calling C code (the shell), Algorithms 1 to 3, HashML-DSA and verification on μ.
- No claim about unforgeability or clearing is made for the generated C, whose compiled form is covered only by tests.

[SOUNDNESS.md](../SOUNDNESS.md) sets out the claims, the trusted base, the limits and the checks.

## Layout

The development uses the Lean of [lean-toolchain](lean-toolchain) and the Mathlib of [lake-manifest.json](lake-manifest.json). A parameter set is built from `shared/`, `common/` and one of `44/`, `65/` and `87/`, which hold the modules where the sets differ. Machine, OnLists, Keccak and the small machine with its bridge lie in `shared/`. [tools/build.py](tools/build.py) builds the modules, and the [shared checks](../../../tools/lean/README.md) read [claims.txt](claims.txt), [basis.txt](basis.txt) and [claims.lock](claims.lock).

| folder | content |
|---|---|
| Challenge.lean, Pins.lean, PinsWork.lean, Solution.lean, SolutionWork.lean, Params.lean | the results, the pins, their proofs, and the constants that they name |
| Fips, OnLists, Keccak | the [transcription](FIPS.md), adapters to note 000014, and forms for proofs with their equality theorems |
| Signer, Game, Problems | specification, game, lattice problems, reductions and their proofs |
| Leaky | the signer that shows rejected attempts |
| Rejected | the Fourier bound for rejected attempts and its mean over matrices |
| Complete | completeness over random oracles and over a random permutation |
| Prob, Orc, Quant | probability, random oracles, quantum algorithms, one-way to hiding, reprogramming and complex amplitudes |
| Target | SelfTargetMSIS with one oracle: the classical step and the step by a shuffle |
| Sponge | indifferentiability, and the binaries over a permutation |
| Lang | the language: semantics, program logic, type check, erased run (zeros in place of secrets), C |
| OnProgram, Routines | the program and its proofs |
| Machine, Processor | steps and calls [on the processor model](models/README.md), and leakage transformers |
| Small, Lanes | the small machine and its bridge to the model, the lowering, the validator, and the untrusted allocator, assembler and map for the listings (Tool*) |
| OnBinary | the bytes of the binaries and their validation |
| Runs | runs as a relation, and the theorems on single calls and games stated on it |
| Pins, Timing | definitions, small programs and proofs for the pins |
| Basic, Ring | finite types, the ring, and the real numbers under complex amplitudes |

Modules whose names end in `Test` hold examples and controls that the build runs; no claim is stated with them, and the proofs of some pins use their lemmas. The folder [bridge/](bridge/) relates the transcription to note 000014 and the leakage of key generation and signing to the leakage that the contracts of note 000003 permit; [models/](models/) tests calls on the processor model. Each of `44/`, `65/` and `87/` also holds `counts.txt`, with the sizes behind the running time of the reductions. The files one.txt, fips.txt and lang.txt name smaller sets of claims for single stages of the check, and mutants.txt and the three files survivors*.txt belong to the [mutants](../SOUNDNESS.md#mutants). The programs in [tools/](tools/) are these.

| tool | purpose |
|---|---|
| build.py, with Reductions, Counts, Print, Image and Compile | build, scan of the reductions for steps that a fast program cannot take, comparison with `code/` |
| lines.py | the lines of definitions in the trusted base |
| parse.py | the C as clang reads it, against the trees under the theorems |
| listing.py | the binaries as assembly, beside the lines of the generated C |
| controls.py, probes.py | planted faults; the small programs under the pin `probes` |
| vectors.sh, Vectors.lean | test vectors through the transcription |
| exprs.sh, Exprs.lean, Stmts.lean | the semantics of C expressions and statements against gcc and clang |
| cost.sh, Cost.lean, Fast.lean; reduce.sh, Reduce.lean | compiled runs of the simulated leakage and of the classical reductions |
| source.py, pieces.py | the generated modules of OnBinary |

The compiled runs (vectors.sh, cost.sh, reduce.sh and [models/native.py](models/native.py)) edit the C that Lean's compiler emits, to evaluate constants at first use and to keep some values, and Reduce.lean resets two internal tables of that compiler. They serve tests; no theorem rests on them.

## Changing the program

After a change of the program, `source.py` lists its procedures, `Compile.lean` writes the binaries and the hints for the validator, and `pieces.py` writes the modules that run the validator and puts the offset of Keccak-f into `65/Sponge/SignerPlace.lean`. Next, `build.py --write` updates `code/` and `counts.txt`, and the shared check writes `claims.lock`. The commands for ML-DSA-65 run in this folder, with OUT and BIN as folders outside the note:

    python3 tools/build.py build --sets 65 --only OnBinary.ToolBuild,OnProgram.Entry,Lang.PrintOnce
    export LEAN_PATH=$PWD/build/65; ulimit -s 1000000
    python3 tools/source.py OUT lean
    cp OUT/Src.lean 65/OnBinary/; cp OUT/SrcA.lean OUT/SrcB.lean OUT/SrcOk.lean common/OnBinary/
    lean --tstack=1000000 --run tools/Compile.lean BIN x64 nocheck
    python3 tools/pieces.py BIN OUT X64 65/OnBinary/Src.lean
    rm 65/OnBinary/Bin/BinX64A*; cp BIN/BinX64.lean BIN/BinX64Data.lean OUT/BinX64A* 65/OnBinary/Bin/
    cp OUT/BinX64B.lean OUT/BinX64C.lean OUT/BinX64Ok.lean common/OnBinary/Bin/
    python3 tools/build.py build reduce images --sets 65 --write
    sh bridge/build.sh build 65 && python3 ../../../tools/lean/check.py --part 65 --write lock

Before the last two commands, the four lines beginning with the one for `Compile.lean` are repeated with `a64`, `A64` and `BinA64`, in a new empty folder BIN. The other sets are regenerated in the same way. The modules copied to `common/` serve all three sets, so they have to come out as the same text. With the program left unchanged, the commands reproduce the files in the note. New binaries also need new runs of the [tests of calls](models/README.md#running) and of the [code](../code/tests/README.md).
