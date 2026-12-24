# Running the Lean validator

These files belong to [the page on the recursive design's validator](../../../notes/systems/recursive-design-theorem.md).

- `chain-files` runs the test scenario of [the prover](../../shared/recursive-proof/) at the 128 kB variant, and writes the blocks and every witness. It also proves the first block's witness a second time, under another cipher.
- `sh run.sh WORK` builds it in a copy of the code, whose compression function can flip a bit of the counter. It gives the files to [the Lean program](../../../lean/systems/recursive-design-theorem/tools/Run.lean), and `run.out` is its output.
- `python3 step_bound.py` evaluates the bound of Step, and `step_bound.out` is its output.
