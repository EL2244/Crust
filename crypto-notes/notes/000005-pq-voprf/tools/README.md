# Tools

The tools in this directory tie the Rust source to the Lean proofs, and the proofs to the claims, the 22 theorems of [SOUNDNESS.md](../SOUNDNESS.md). Charon and Aeneas translate the library. Most of the other tools check one of four things: that the translation is faithful, that no proof has holes, that the proved theorems are the claims as stated, and that the documents match the code they quote. They add to the [checks that all notes share](../../../tools/README.md). Sections 4 and 7 of SOUNDNESS.md state what each check supports.

[check.sh](../check.sh) runs the shared checks and, at the level full, those listed below, most of them as parts of `tools/gate.sh`. The benchmarks, the PDF build and what the levels mutants and timing run are not part of full.

The tools run on x86-64 Linux with the packages of the [Dockerfile](../Dockerfile). `tools/setup.sh`, run once per machine, installs the tools pinned in tools/pins.toml. It also builds, separately from the tree, Aeneas's library and a copy of the files of note 000014 that the proofs read (tools/standards.list), so that every check uses the same build and compares its sources with the pin. Any other tool is obtained from a pinned nixpkgs with `tools/pkg NAME`. check.sh and gate.sh find the tools themselves; every other script expects `~/.cache/sylvanite/bin` at the start of the PATH. `tools/lk` runs `lake` with the pinned tools and reads paths as relative to lean/, for example `tools/lk build Sylvanite.Proof.Impl.Zq`.

## Sources

| Path | Contents |
|---|---|
| crates in tools/verified-crates | Translated Rust: code/core, the logic of code/tokens, code/pw (passwords) and code/bridge (the client that counts rejected responses), and code/reduce (reductions as programs) |
| crates in tools/proof-crates | code/reduce again, for the proofs of running time; not part of the library |
| code/ct | Value barriers, one constant-time selection, the dispatch macro `avx2!`, `guarded` (DIT, MXCSR, erasure of stack and registers), `ssbd` (store bypass disabled for a thread), the allocator `Wiping`, and `drain`, the 64 stores of zero that `guarded` and `Wiping` make on x86-64 |
| code/{sylvanite,wasm} | Untranslated code: public API, browser bindings and the hosts of the two applications, tokens and passwords |
| lean/Challenge, lean/Sylvanite/Solution | The claims, without and with proof |
| lean/Sylvanite/Spec, Proof | Definitions, and theorems about them (Proof/Impl on the translated code in Gen, Proof/Leak on its traces of branches, indices and allocations) |
| lean/Sylvanite/Gen | Output of Aeneas, never edited |
| lean/Sylvanite/TCB | Ct/Prim.lean (trusted) and Model/, which give the values that code/ct returns; Lib/, a reference semantics for the models of Rust's library; Traces/, the lists of functions given to the commands of lean/Meta |
| lean/Sylvanite/Witness | Known answers, objects that meet the premises of the claims, attacks on weakened schemes and controls for mutation testing |
| lean/Meta | Commands that derive traces, simulators and versions with injectable faults from Gen, the term `num(..)` for constants, and tactics |

The branch-free base64url of code/tokens uses the offsets by ranges of Steve Thomas's ConstTimeEncoding, as base64ct does. Tests and benchmarks draw their inputs from published generators: Marsaglia's xorshift, SplitMix64 and Knuth's MMIX generator.

## Checks

### Translation from Rust to Lean

| Check | Description | Command |
|---|---|---|
| Translation | Translates `src/a/b.rs` to `Gen/A/B.lean` (functions) and `Gen/T/A/B.lean` (types, traits), with unpatched Charon and Aeneas | `tools/translate.sh` |
| Second translation | Requires a second translator, which shares rustc's front end, the types and the models with the first, to return what the translation returns in every translated crate; lean/Second/Tactic.lean is not trusted | `tools/second/run.py [PATTERN]` |
| Library models | Probes each model of Rust's library that the translation uses (tools/models.tested) | `tools/models/run.py` |
| Probes of the translation | Runs small programs, one for each construct of Rust, in rustc and through Charon, Aeneas and Lean. The results must agree except where a check of the allowed Rust subset (below) refuses the program; tools/probes/refused lists the programs that have no result to compare | `tools/probes/run.py [PATTERN]` |
| Blocks | Runs Aeneas's tests of its elaborator for `do`, which replaces Lean's, and proves each block of Gen, TCB, Spec, Witness and Challenge that it reads equal to Lean's own reading | `tools/do/run.py [PATTERN]` |
| Models of code/ct | Translates lib.rs, pins the other files, tests the models and probes the barriers | `tools/ct_models/run.py` |
| Co-simulation | Runs the cases of tools/cosim/cases in Rust and in Lean, with 64-bit and 32-bit `usize`. The `fast_*` cases are compiled over a substitute library (tools/cosim/fast); in all runs, tools/cosim/wrap adds small suites, lower limits and injected hash faults that trigger rare events. The program is linked from the C that Lean emits for the cases, Aeneas's library and Mathlib, with two edits that run.py explains | `tools/cosim/run.py [PIECE...] [PATTERN]` |
| Stored results of the cases | Runs the same cases in Rust alone and compares hashes of their results with vectors/cases.txt, so that a change of behaviour shows without Lean | `tools/cosim/run.py known [write]` |
| Coverage by cases | Refuses a line or condition outcome of the translated crates that is run only by `fast_*` cases or by none, unless uncovered.allow names the theorem whose statement or proof excludes it (two places there can be reached: one by a string of 2 GiB, one by printing an error) | `tools/cosim/run.py cover` |

### Proofs and claims

| Check | Description | Command |
|---|---|---|
| Lean source | Refuses holes, `bv_tac`, `#` commands, new syntax, instances of algebraic classes, and any tactic, notation, attribute or option outside tools/syntax.allow; compiles each module in a sandbox (tools/confined); checks the axioms and names of every declaration; generates traces and simulators again and compares the functions opened to faults with Gen (tools/Regen.lean). The files of note 000014 are held to the same list of words (three lines excepted), the sandbox and the checks of imports and instances, and a second build of them must give the same compiled files | `tools/gate.sh lean [MODULES]` |
| Reductions | Finds the reductions, simulators and other programs under the claims by their types, and refuses a definition that names a constant without code (choice, a classical decision, a distribution), an enumeration of a finite type or a probability. tools/closure.allow lists the exceptions: with a reason where a program reaches the definition, and otherwise as a part of a game | `tools/gate.sh lean` |
| Claims | Compares lean/pins.lock with the built Lean and with the export for other kernels, and writes the witnesses of lean/claims.txt; tools/comparator checks Solution against Challenge | `tools/claims.py` |
| Outside references | Checks the theorems that relate definitions under the claims to those of VCVio (oracle programs, random oracle, query bounds, advantages for Module-LWE and the PRF, Merkle openings), replays them in con-leche and nanoda, and tests that changed definitions break their proofs; references/lock lists the theorems, and item T1 in SOUNDNESS.md gives their scope | `tools/references.py [selftest]` |
| Kernels | Replays the proofs in other kernels | `tools/kernels.sh` |
| Arena | Runs these kernels on the good and bad exports of the Lean Kernel Arena; arena.allow lists the unexpected results | `tools/kernels/arena.sh` |
| Coverage by proofs | Writes results/coverage.md and refuses any function, file or dependency under code/ without a class ([lists](coverage/README.md)) | `tools/coverage/run.py` |
| Trusted files | Compares the hashes in tools/trusted.sha256, the packages that Cargo links with Cargo.lock, and rustc with its pin | `tools/links.py` |
| Planted faults | Requires gate.sh to refuse the faults in tools/selftest; [mutate](mutate/README.md) and [mutate-spec](mutate-spec/README.md) mutate code and definitions | `tools/gate.sh selftest` |

### Binaries, constants and documents

| Check | Description | Command |
|---|---|---|
| Constant time | Tests native binaries on the cases of tools/ct/src/cases. A value derived from secrets is treated as secret until it passes through `public_bool`, `public64` or `public_slice`; tools/public.list names these calls. count.py counts them, along with the branches and functions that the cases run. Secrets are followed by Valgrind's memcheck, in the [shared build](../../../tools/ct/valgrind/README.md), which valgrind.sh makes at first use from the pinned source. wide.py checks the one AVX-512 function, which memcheck cannot run. Marking secrets for memcheck follows Langley's ctgrind. | `tools/ct/run.sh [x86 a64 dit div wide count profiles stable] [-- CASES]` |
| Timing, taint tracking, leftovers, floating point, landing pads | The same cases under the shared tools; see [bench/ct](../bench/ct/README.md) | `bench/ct/time.sh`, `taint.sh`, `guards.sh` |
| Speed | Times tools/bench/cases natively, in node, Chrome and Firefox, and compares checksums, including those of aarch64 under qemu; dispatch-check.sh confirms that older CPUs never reach the newer instructions | `tools/bench/run.sh [FILTER [COLUMNS]]` |
| Parameters | Compares the Rust constants, their Lean copies and the tables of SPEC.md and params/bounds.md with params/suites.json, and the table of the Gaussian sampler in Rust and Lean and the reference values for the field (tools/fp_vectors.py) with their generators (`params/regen.sh keep` writes them). Reruns costs.py, published.py and consts.py in params/evidence/prf, and quasipoly.py in params/evidence/mlwe | `params/verify.sh`, `tools/lean_consts.sh check`, `tools/consts/check.py` |
| Compiled modules | Compiles each module again and compares it with the one in a cache that comes from another machine (tools/Same.lean) | `CACHE=FOLDER ONLY=^build ./check.sh full` |
| Sanitizers | Runs the tests under the address sanitizer, and those of code/ct, the latch and the coins under Miri, on a target without our assembly | `ONLY=sanitize ./check.sh full` |
| Fuzzing | Runs the parsers on generated inputs, and compares hash functions, Base64, JSON and arithmetic with the crates sha2, sha3, base64ct, serde_json and num-bigint at each level of vector instructions, under the address sanitizer | `ONLY=fuzz ./check.sh full` |
| Paper | Fills in values, checks Lean names and builds the PDF | `writeup/build.sh` |

The generators tools/gen/steps.py (the steps of a test in the reductions) and tools/cosim/grow.py (inputs for co-simulation) are run by hand, as their headers describe. The other generators in tools/gen are run by tools/lean_consts.sh.

## Translated subset of Rust

The translated crates use only the subset of Rust below; code adapted from them should stay within it.

- Code is safe Rust, no_std with alloc, and loops are while loops that contain no break or early return.
- Closures, iterator adapters, recursion, `Drop`, floats, statics, `size_of`, const blocks, tuple structs, hand-written `Clone`, bounds on `Clone` or comparisons, `&mut` in a struct field or type alias and cycles of calls between files are excluded.
- A value holds at most 2^14 scalars, and no call is repeated with equal arguments, of which Aeneas keeps one, outside tools/merged.list.
- Macros, attributes and library paths are drawn from the lists in tools/subset.rs, which reads the source with the lexer and parser of rustc. Strings are plain and in printable ASCII, and no cfg appears other than `#[cfg(test)] mod tests` at the end of a file.
- Hashing is done only through the public items of src/sponge.rs in core, with output capped at 136 bytes.
- Names follow the rules of tools/translate.py, nesting does not go beyond column 60, and every library function used has a probed model.
