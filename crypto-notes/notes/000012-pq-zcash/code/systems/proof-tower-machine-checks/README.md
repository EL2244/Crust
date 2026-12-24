# Running the test of the tower's circuit files

These programs compile the tower's circuit file, make advice for it, and run the test and the checks of [A verified test of what a proof tower's circuits say](../../../notes/systems/proof-tower-machine-checks.md). The test itself is in [the Lean folder](../../../lean/systems/proof-tower-machine-checks) and the modules that it imports. The code says *image* for the circuit file, *top* for the block proof and *leaf* for a wallet proof.

`bash run.sh MATHLIB WORK` builds everything in `WORK` and writes the `.out` files. `MATHLIB` is the path of [the folder `lean`](../../../lean), after `lake exe cache get` has been run there. The run needs gcc, Python 3, Rust and a processor with AVX-512, GFNI and VPCLMULQDQ. It takes about an hour on 20 cores, in 60 GB of memory. Steps can be named after `WORK`, as in the first column.

| Step | Program | Output | What it does |
|-|-|-|-|
| `build` | `build.sh`, `build.py` | | Checks the Lean modules under the test, compiles them with Mathlib's C code, and links the drivers |
| `image` | `image/compile.py` | `image/main.out` | Derives the circuit file from `image/main.txt` and the circuits of [the wallet's statements V and S](../../../notes/systems/tower-specification.md), twice, and compares the two |
| `test` | `Test.lean` | `test.out` | Runs each part of the test, the side tests, and then `imageBase` whole |
| `rounds` | `Rounds.lean`, `rounds.py` | `rounds.out` | Lists every round and commitment level, as Lean's references have them for this file |
| `shapes` | `Shapes.lean` | | Prints the levels of the block and batch formats with their certificates, and compares them with [the list that the kernel tests](../../../lean/systems/proof-tower-machine-checks/TowerChecks/LevelTable.lean) |
| `layout` | [layout-facts](layout-facts) | `layout_facts.out` | Checks what Section 5 of the page leaves to a script |
| `proofs` | `../tower-specification/proofs` | | Proves 6,144 payments and their batches |
| `compare` | `Verify.lean`, `compare.py` | `compare.out` | Runs the C verifiers and Lean's checks on honest and altered proofs, in transmitted and long form |
| `resident` | `resident.py` | `resident.out` | Times the resident form of Lean's check |
| `mutants` | `mutants.py` | `mutants.out` | Alters the file in one place at a time, and lists the parts of the test that refuse it |
| `hollow` | `hollow.py` | `hollow.out` | Compiles files whose circuit for S is empty or lacks the signature verifier, and proves blocks without signatures |

## The circuit file

A header of 128 words gives the shapes and the lengths of the sections, and `image/pack.py` lists their names. The compiler calls [the wallet proofs' tools](../../shared/wallet-proof) for the programs, the union and the schedule, and [the block proof's](../../short-proofs/short-tower-block) for its program and formats. `image/levels.py` finds the certificates of the commitment levels. The file also holds the verifiers' source, which `image/sources.txt` lists, so any change to those files changes the circuit digest. `image/hashes.py` computes that digest with Python's BLAKE2b, and the test compares it with Lean's.

## Advice

Nothing in `Advice/` is trusted. `Decompile.lean` reads the batch's verifier back from the op list of the block proof's program, and `Batch.lean` and `Top.lean` give the matcher its advice; they need only the circuit file. `Leaf.lean` reads the files that the wallet proofs' compiler writes. `Circuits.lean` and `Child.lean` take the operations from Lean's statements, and their layout from the circuits' compiler. The drivers `Circuits.lean` and `History.lean` write those statements out for [that compiler](../tower-specification/circuits), and `Members.lean` runs the decoders on filled tables.

## Parts of the test

| Part | What it tests |
|-|-|
| `raw`, `digest`, `hdLanes`, `headTop` | Counts, the circuit digest, the header and ranges, the network and the tag of the item hash |
| `okN`, `okBack`, `renOk`, `checkL` | The block proof's program: Lemmas 1 and 2, and the tie to the list |
| `t2`, `u3`, `disj` | The batch: body against reference (Lemma 4); layout, levels, schedule and union |
| `format0` to `format6` | Levels and pads of the block proof's formats |
| `V.c2` to `S.c5` | The wallet proofs' programs: reference, matcher, gate tables, sizes |
| `checkS`, `checkP` | The constraint test on S and on V |
| `checkAsk`, `words`, `okAll`, `omOk` | The history proof's verifier in V |
| `flag`, `setB`, `tie`, `cids`, `okZ` | Outside `imageBase`: lists as multisets, digests off the slices, distinct formats, free pads |
