# Tools

These programs check and measure the crate, our Rust implementation, with its routines (the 40 assembly functions) and its wrappers (the Rust functions that pass slices to them). [A page of terms](../writeup/names.md) defines the other shared names. Each script explains at its top, or in its folder's README, how to run it. [check.sh](../check.sh) runs all of them except the timing measurements, the full mutation runs and `native.sh`; for the first two, it compares the recorded results with the code and the result tables. The tools for the Lean proofs are in [lean/tools](../lean/tools/), and the checks common to all notes in the repository's [tools](../../../tools/).

| For | Files |
|---|---|
| the Verus proofs of the Rust | [verus.sh](verus.sh) runs Verus for x86-64 and aarch64 (libraries for aarch64: [verus-aarch64](verus-aarch64/)) |
| what Verus assumes | [verus_trusted.py](verus_trusted.py) writes [verus-trusted.txt](verus-trusted.txt), and is tested on [verus-canary.rs](verus-canary.rs) |
| what Verus reads | [verus_same.py](verus_same.py) compares its code with that of rustc, with the calls of [verus-same.rs](verus-same.rs) |
| what Verus refuses | [verus_broken.py](verus_broken.py), broken versions of the crate; [verus_draws.py](verus_draws.py), wrong uses of the random source |
| what the contracts give | [verus-client.rs](verus-client.rs), callers of the interface; [verus_ranges.py](verus_ranges.py), calls of the routines at the ends of their ranges |
| the Verus specifications | [spec](spec/) runs them on known answers |
| the Lean specifications and the printed Verus text | [../lean/tools/vectors.py](../lean/tools/vectors.py) runs them on the same answers |
| the Rust wrappers of the routines | [kani.sh](kani.sh) runs Kani on the source for both targets, against the calls that the Lean claims are about |
| branches and addresses of compiled code | [ct](ct/) |
| floating point and targets | [guards.sh](guards.sh) finds no floating-point arithmetic in the compiled crate, and sees the build refused for big-endian and 32-bit-pointer targets |
| control-flow protection | [guards.sh](guards.sh) checks landing pads and a shadow stack at each branch of the tests that generate a key, encapsulate and decapsulate, and of a call of each routine, and on aarch64 runs all tests with BTI enforced and return addresses signed |
| loaded words on Zen 3 and Zen 4 | [reload](reload/) |
| counts of shifts in the routines | [shifts.py](shifts.py) |
| timing of instructions | [optime](optime/); routines and operations are timed in [bench/ct](../bench/ct/) |
| instruction orders | [schedule](schedule/) |
| changes that proofs, Kani and [ct](ct/) judge | [mutants.py](mutants.py), with more kinds in `mutants_*.py`; [mutants-log](mutants-log/) describes them |
| counts | [lines.py](lines.py) writes the line counts of SOUNDNESS.md |
| runs on other processors | [native.sh](native.sh) |

Tests, benchmarks and searches draw their noise from SplitMix64, Marsaglia's xorshift or Knuth's MMIX generator, with the published constants.
