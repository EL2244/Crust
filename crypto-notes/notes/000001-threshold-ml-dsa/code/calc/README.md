# Calculations

Most of the numbers that the pages mark as computed or estimated are produced by a script in this folder, kept in the subfolder for its family. [The folder terms](terms/README.md) holds short scripts for terms, ranges and costs that proofs and security pages state in passing.

## Layout and requirements

The first lines of each script NAME.py give the command to run it. Its expected output is stored in NAME.out, where None means that there is no value. Files with a leading underscore in their names contain shared modules or data.

Python 3.11 to 3.13, with its standard library, is required. The few remaining packages are pinned in requirements.txt ([install lines](../README.md#how-do-i-run-it)). The stored outputs are those of x86-64. The file `_x86-64.txt` of a folder names the scripts whose last digits, seeded samples or searches come out otherwise on AArch64. On another processor run.py runs these and reads their checks, but does not compare their output. The four marked `only` are skipped there: one uses AVX2, one the 80-bit long double, and two compare a search with stored outputs. Some scripts compile a C helper with cc (gcc or clang), and two modules call the lattice estimator under SageMath ([margins](margins/README.md)). Scripts with worker pools need processes started by fork, as is the case on Linux under Python 3.11 to 3.13. In other environments some of these scripts fail or keep starting workers indefinitely.

## Running and checking

Running `bash check.sh calc [FAMILY...]` from code/ reruns the scripts and compares their output to the stored NAME.out. A new NAME.out is written by `python3 calc/run.py --write FAMILY/NAME.py`. Because code for wider vectors rounds sums in a different order, run.py configures NumPy, its BLAS and Numba to use their AVX2 code. The stored outputs were generated under this configuration. Outside run.py, or on a processor lacking AVX2, scripts that search or sample in floating point may print different final digits.

A failed check is not always reflected in a script's exit code. That is why run.py also searches the printed lines for words like FAIL, MISSED, WRONG and NOT SEEN. A printed ok is not always the result of a test. Some checks restate a formula or compare constants, and for those the figure is guarded solely by the comparison with the stored output. Many control checks are expected to print a verdict like False, no or fails. If such a verdict changes, the change shows up as nothing more than a differing line, which `--write` will store. Review the changed lines before storing a new output.

## Scope of the scripts

Some scripts are toy simulations that run a protocol together with a list of attacks within one process, using Python values. The specifications call for checks on the form, type and range of messages everywhere. The simulations implement only a subset of these checks, chiefly those on places, lengths and ranges through which one key could count twice or a test could be skipped. For 185 models, variants/range_tests.py plays against one such check or one line of checks, once with it and once without; seven plays also switch off another rule of the model and name it. In many files an error that Python raises on a malformed message ends a step the way a refusal does, which makes such an attack count as stopped. A simulation run shows resistance to the attacks on its list. It gives no information about other messages. Floating point is used throughout the scripts and their C helpers, even on test values representing secrets.

The cost models consist of counts derived from formulas. The best-checked of their figures are the bytes per subsequent signature. Less precise are the totals for disputes, first batches, key generation, memory and core-seconds. Where no implementation measures them, they may be off by tens of percent. Core-seconds for signers that use seeds may be off by more. For each signature, [Serac](../../ideas/test-hidden/serac.md)'s runs took between a quarter and a half of its count on slots, and a sixth of its count in small groups without slots (variants/moulin_cores_costs.py, which prices Serac and reads its runs from benchmarks/rows/serac.jsonl).

variants/glaze_format.py, variants/glaze_format_87.py and variants/glaze_format_65_finer.py simulate Glaze's format share and hint share. The Lean claims about the signing rate bound the format share in terms of the hint share and take the hint share as measured.
