# The tower design's recursive module

Code for [A recursive module lets the tower design merge at any depth](../../../notes/recursion/tower-recursive-module.md): the eight circuits, their provers, the validator's check, and the mechanical check of the circuits. It joins [the tower's ledger](../../systems/tower-specification) to [the proof system and circuit compiler](../../shared/recursive-proof) of the recursive design.

`bash run.sh MATHLIB WORK` builds everything in `WORK` and writes the `.out` files. `MATHLIB` is a Lake project in which Mathlib is built, at the versions that `lean/` pins. The run needs Rust, g++, Python 3 and an x86-64 processor. After the Lean build it takes about 25 minutes on 12 cores. Steps can be named after `WORK`.

| Step | Program | What it does |
|-|-|-|
| `circuits` | `lean/Export.lean`, `lay` | Writes out Lean's statements, and compiles them into circuits |
| `check` | `lean/Check.lean` | Runs the mechanical check on the circuit files, as compiled code, outside Lean's kernel |
| `controls` | the same | Empties one constraint in every circuit, and lists the circuits that the check refuses |
| `steps` | `steps` | Counts the steps that the provers take for each operation, without proofs, on lists of up to 4,095 bundles, for comparison with [plans](plans) |
| `chain` | `chain` | Pays, lifts, merges, unmerges and seals with real proofs, and offers the validator altered proofs and statements |
| `node` | `lean/Node.lean` | Replays that chain with Lean's validator, with its simplest transparent pool (`lane0`), and runs `sealOk` and `nodeR` on the same proofs. In mempool form the driver puts this registry's id, 6, for the proof of one bundle |
| `faults` | `faults` | Proves false steps by force, and checks that the verifier refuses them. Offers the validator true proofs for lists and anchors that it must refuse |
| `times` | `times` | Times each kind of step and the check, on one core |
| `block` | `block` | Proves, merges and seals 4,095 payments |

The saved times are from one core of a Xeon Platinum 8375C, and `block.out` from twelve.

## Circuits

The circuit ids are `null` 1, `sgx` 2, `sgt` 3, `sig` 4, `pay` 5, `mg` 6, `mv` 7 and `seal` 17. Parameters come from the tower, and the history proof has 16,384 rows. Most programs are run with `five` or `eight`. `five` selects the variant that omits `null`, `sgx` and `sgt`, and the check is then `rec5`, the hypothesis of `rec5_end` in [the shared Lean](../../../lean/shared/recursive-ledger/LedgerRules/SpanBackEndIds.lean). `eight` uses `rec8` in `lean/Module.lean` as the check. `rec8` runs the same tests as `rec5` on the five circuits. On the other three it runs the tests that `Gl.Good`, `row_met` and `sgt_app` assume. `lean/Sound.lean` derives the conclusion of `sgt_app` from `rec8`, for linked satisfying assignments whose signatures verify (`sgt_sound`), but no theorem connects all eight circuits to the ledger.

For each id, the folder of a variant gets the statements `p.ID`, the circuit `c.ID`, the advice `a.ID` and `t.ID`, and the prover's plan `w.ID`. The registry key `key` hashes the shapes and the constraints. The check trusts neither the compiler nor the advice.

## Provers

`witness.rs` fills the statements from the ledger's witnesses, `host.rs` plans the steps, and `system.rs` has the provers and the validator's check. Each step expands its masks with BLAKE2b from strings of the system's generator. The payers' keys and notes come from fixed seeds, and the cheating prover of `faults` uses fixed masks. The groups of a bundle share one count of signatures. When one `mv` cannot unwind far enough, `host.rs` splits the operation: it shortens the lists by the words that the `mv` would reach, builds the rest of the target from the shortened lists, and then puts the words that the `mv` would keep back on top of that result. [plans](plans) counts the same operations on symbolic hashes.

`chain` and `block` also write what [the terminal block proof](../../short-proofs/recursive-backend-block-proof) reads: a statement `N.list`, the seal's assignment `N.assignment`, and from `chain` the files `spec`, `tail` and `tag`. In the block that `chain` makes, a stamp's evidence is the digest of the byte 1 and the seal, as in `sealOk`.
