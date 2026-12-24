# Mutation runs

A mutation run makes small changes one at a time and checks whether a judge refuses each. The repository's shared tools, run as `check.sh mutants`, make the changes that the crate's tests judge, and those to the specifications in `lean/Spec/` and to the statements in `lean-rust/`. [tools/mutants.py](../mutants.py) makes the changes that need a judge of this note: a Lean proof on changed bytes, Verus, Kani or the check on branches and addresses. It prints a verdict on each; [tally.py](tally.py) condenses these verdicts into one record per kind of change. A record names the runs, gives the verdicts by source file, and lists the surviving mutants, each under the reason that [reasons.txt](reasons.txt) assigns to it. The reasons were found by reading the code.

In the table, the routines are the 40 assembly functions and the wrappers the Rust functions that call them. [SOUNDNESS.md](../../SOUNDNESS.md#reading-guide) describes the Lean files.

| File | Changed | Judged by |
|---|---|---|
| [guards.txt](../../results/mutants/guards.txt) | every value barrier, fence, wipe, clearing of stack or registers, setting of MXCSR or DIT, and `#[inline(never)]` in the library's Rust, taken out | `cargo test` on either architecture; for the value barriers, then 16 cases of [tools/ct](../ct/) in its four builds and the configuration `icx` |
| [code.txt](../../results/mutants/code.txt) | 10 places in each routine | the Lean proofs, and `cargo test` |
| [planted.txt](../../results/mutants/planted.txt) | up to 2 planted faults of each kind in each routine | the Lean proofs, and `cargo test` |
| [kani.txt](../../results/mutants/kani.txt) | every place in the wrappers | the Kani harnesses |
| [verus.txt](../../results/mutants/verus.txt) | up to 3 places in each definition of the Verus specifications | [tools/spec](../spec/), then the proofs |
| [clauses.txt](../../results/mutants/clauses.txt) | every place in the `requires` and `ensures` of the routines, the permutations, the interface and the lemmas on decapsulation | Verus, with [verus-client.rs](../verus-client.rs), [verus_ranges.py](../verus_ranges.py) and [verus_draws.py](../verus_draws.py) |
| [contracts.txt](../../results/mutants/contracts.txt) | every place in the Verus text that `lean/Gen/Verus.lean` prints | the Lean proofs of the contracts, and `Witness/VerusCalls.lean` |
| [claims.txt](../../results/mutants/claims.txt) | every place in `Challenge.lean` and the files of `lean/Spec/` that state regions and calls and contracts | what `lean/Witness/` derives for a caller, then the proofs |

## Columns of a record

- `possible` counts the changes that the tool can make.
- `drawn` counts the distinct changes that it made. Two in `Spec/Verus.lean` produce identical text and are counted once.
- `invalid` counts those that fail to compile or, in `code.txt`, alter a routine's length or leave its bytes unchanged.

The heads of `mutants.py` and `mutants_*.py` explain the other columns. The 40 survivors in `planted.txt` are not listed. They are of the kind `none`, one change without effect in each routine, which has to survive.

## What keeps a record current

`check.sh quick` fails when the number of possible changes differs from the number recorded, or when a file differs from the one that the record was made from. The files compared are those that were changed and these judges, which `tally.py` lists:

- the Kani harnesses with the wrappers;
- the sources that Verus reads, with the programs named above and the known answers;
- the script that prints the contracts;
- the files of `lean/Witness/` that are run;
- the working model of the Lean proofs, with the theorems on each routine stated in it.

The four records judged in Lean also store a hash of the 162 claims with the definitions under them, as pinned by [claims.lock](../../lean/claims.lock). The check also compares the counts of all eight records with the [table](../../SOUNDNESS.md#evidence-that-the-statements-have-content) in SOUNDNESS.md. It does not notice a change in the other Lean proofs, the crate's tests, tools/ct or the scripts that make and run the changes.
