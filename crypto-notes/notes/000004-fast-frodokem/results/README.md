# Recorded runs

All records but the last two have the [common form](../../../tools/check/README.md#records): each starts with a hash of the files it was made from (for `mutants/`, those [listed here](../tools/mutants-log/README.md#what-keeps-a-record-current)). `../check.sh quick` fails if these files have changed, except for the records of `check.sh` itself.

| File | Written by |
|---|---|
| `check-quick.txt`, `check-one.txt`, `check-full.txt` | `../check.sh LEVEL --record`: for each stage the verdict, the time, the memory and what it counted |
| [taint-compiled.txt](taint-compiled.txt) | the stage taint/compiled, which runs [tools/ct](../tools/ct/README.md) |
| `guards-*.txt`, `sanitize-*.txt`, `miri-*.txt`, `fuzz-*.txt` | the stages tests/guards, sanitize and fuzz, on each architecture or for each selection of routines |
| `mutants-*.txt`, `translation.txt` | `../check.sh mutants --record` |
| [mutants/](mutants/) | [tools/mutants.py](../tools/mutants-log/README.md), for the changes that proofs, Kani and the check on branches and addresses judge |
| [processors.txt](processors.txt) | [native.sh](../tools/native.sh): the tests and the [hashes of fuzz/](../fuzz/README.md#stages) on five processors |
| [liboqs.txt](liboqs.txt) | the stages `reached` and `liboqs` of [fuzz/run.sh](../fuzz/README.md#stages) |

Some records come from runs made before the last edits of the files they name, and carry the hash of the present files. These are `mutants-rust.txt`, `mutants-x86-64.txt`, `mutants-aarch64.txt`, `miri-*.txt`, the records in `mutants/` that tests, Kani and Verus judge, and the stages tests/aarch64, vectors/specification and generated/translation in `check-full.txt`. Since those runs, the two error types have changed their names and messages and lost a conversion that nothing called, and Lean definitions that tests read as text have been renamed; no other compiled code differs. The mutants of the assembly ran on the same assembly and the same tests of the routines, before heap blocks had unused ends.
