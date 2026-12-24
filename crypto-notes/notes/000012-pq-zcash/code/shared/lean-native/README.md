# Running the Lean validators as native programs

The validators of [the logged design](../../../notes/systems/logged-design.md) are Lean code that imports no Mathlib. This folder compiles such code, and holds what its drivers share. [The validator with its safety theorem](../../systems/lean-validator-trust/), [the supply reduction](../../systems/lean-supply-reduction/) and [the further theorems](../../systems/validator-further-theorems/) use it.

    python3 build.py UNIT MAIN.lean OUT [-j JOBS] [--clmul]
    python3 build.py UNIT MAIN.lean -      # prints what Lean prints on MAIN.lean

`UNIT` is a line of [`lean/builds.txt`](../../../lean/builds.txt), which says where imports are found. The build needs `lean` and `leanc` of the pinned version, and an x86-64 processor.

| File | What it holds |
|-|-|
| `build.py` | Compiles each module with `lean -c` and `leanc`, and links them |
| `Oracle.lean`, `native.c` | The oracle $G$ as one-block BLAKE2b-512, the validator's random coins, and bytes |
| `ChainFile.lean` | The prototype's chain files, and a replay that sets a validator's verdicts beside the recorded ones |

All of this lies outside the theorems. With `--clmul`, the processor's carry-less multiplication replaces the compiled product in $\mathrm{GF}(2^{128})$, which shortens long runs, and the products are counted. The two products are compared on 20,480 inputs when a program first multiplies. The validator's coins come from a fresh seed on each run. The variable `QUIET` makes a replay print only the blocks that differ. The variable `GSALT`, of 32 hex digits, is added to the last two words of BLAKE2b's initial value.
