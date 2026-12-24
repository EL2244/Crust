# The circuits of V and S

These programs compile the two statements of [the tower design](../../../../notes/systems/tower-specification.md) into the circuit files that [the wallet proof](../../../shared/wallet-proof) loads, and fill their tables. Section 4 of [the inner protocols](../../../../notes/short-proofs/tower-inner-protocols.md) describes blocks and glue. None of this is trusted: [the Lean test](../../../../notes/systems/proof-tower-machine-checks.md) checks the files.

`sh make.sh OUT` needs only C and C++ compilers. `bash run.sh WORK` runs the steps below and writes the `.out` files. It also needs Rust, AVX-512 with GFNI, and, for the last two steps, Lean with Mathlib.

| Step | What it does |
|-|-|
| `make` | Compiles the circuits, and prints their sizes and digests |
| `calls` | Finds what each circuit forces on the length, flags, counter and chaining value of its BLAKE3 calls (`calls.py`) |
| `fill` | Fills tables for 64 payments, tests them against the circuit files, and plants faults in inputs and tables (`faults.c`) |
| `altered` | Changes fields of true witnesses, recomputes the hashes above them, and compares the verdicts of `S`, `graded-S`, `V0` and `V` with the library's (`altered.py`). Each check of the statements, apart from the two on virtual actions, refuses some witness alone, and the first three circuits take that witness once the check is left out. Five forged signatures are tried in the same way |
| `proofs` | Proves and verifies eight tables of each kind |
| `lean` | Writes the statements out again from Lean, compares them with `text/`, and runs the Lean test on each circuit file |
| `members` | Tests in Lean that tables lie in the wallet relations, decodes them, and tests the clauses on the result. The last table has a false item |

`times.sh` times the proof of `V0` and the filler (`times.out`, one core).

## Circuits

| Name | Statement | Blocks | Calls | Lean test |
|-|-|-|-|-|
| `S` | S with two signatures | 2,720 | 2,719 | `check` |
| `V` | V with the verifier of a history proof of 4,096 reads | 2,512 | 2,510 | `checkC` |
| `V0` | V with its ports left free | 300 | 298 | `Rel.check`, `fullL` |
| `graded-S` | S with the 24-byte signer and the bound on anchors | 3,360 | 3,358 | `checkS` |
| `graded-V` | V with a history proof of 16,384 reads | 3,096 | 3,095 | `checkC` |
| `graded-W` | The same, with D and the anchor as public words | 3,096 | 3,094 | `checkCWide` |

Block 0 holds the public words and no call.

## The compiler

Lean runs each statement on symbols, and `Circuits.lean` in [the test's folder](../../proof-tower-machine-checks) and `GradedCircuits.lean` in [the graded tower's](../../../short-proofs/graded-tower-seal/proofs/lean) write the resulting operations as text. `compile.cpp` then works in five steps.

1. It finds operations that correspond in 4 or 8 *lanes*: the layers and trees of the signatures, the actions, and the queries and layers of the history proof. A row that is the same in all lanes is stored once, and costs the verifier one evaluation.
2. It gives each call and adder a block.
3. It writes down the constraints of each operation, as Lean's test will, and solves linear ones for their symbols where that shortens the rows.
4. It puts the remaining symbols into free words.
5. It packs three constraints over GF(2^64) into each row.

It writes four files. `NAME.circ` is the circuit file, `NAME.adv` the layout that the test takes as advice, and `NAME.wit` the witness program. `NAME.vars` lists the variables of the history proof's verifier.

## Filling a table

`witness.h` is the filler's interface, and `fill` runs it on files of 64-bit words.

    fill S.wit TABLES s.vars s.sig:2
    fill V.wit TABLES v.vars child.vars

`s.vars` and `v.vars` hold six words for each index of Lean's witness: a 32-byte word, a number and a bit (`vecK`). `s.sig` holds the key, the message, the signature with the ends of its chains, and the routing of the steps (`ChainSigSet.varsOf`). The ledger's program `payments` writes these three. [history](history) proves the reads and writes `child.vars`. A table lists the words of each block from the counter on.

## Limits

`calls.py` reads the text, which the Lean test ties to the circuit file. It shows that no witness changes the length, flags or kind of a call. It does not show that the arithmetic interprets no program. A prover can switch on a block that holds no call. This only adds constraints, since no row reads that block's control word or the four words of its digest.

The filler branches on secret bits.
