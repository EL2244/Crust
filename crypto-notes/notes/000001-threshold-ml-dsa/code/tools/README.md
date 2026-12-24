# Translating the Rust code to Lean

The translation and its trusted parts come first, followed by [mutation testing](#mutation-testing-of-proofs-and-tests), [the runs under sanitizers](#sanitizers-and-miri) and [the other scripts](#other-scripts) of this folder.

Proofs about the crates concern Lean translations of their Rust source, not that source directly. Running `bash translate.sh CRATE` in code/ writes a crate's translation under `lean/ties/Rust`. The variant `bash translate.sh --check CRATE` fails if the files there differ from a fresh translation. All edits made by the script are listed in the header of [translate.py](translate.py).

To check the proofs, Lean is sufficient, and [the page on lean/](../../lean/README.md) describes how. Regenerating the translation needs Python 3.11 or later and two programs on the path:

| Program | Commit | Change |
|-|-|-|
| [Charon](https://github.com/AeneasVerif/charon) 0.1.254 | `b104e24fea7d721b71e6c39fd70f26ff20bc0980` | one line added, which sorts a table (see below) |
| [Aeneas](https://github.com/AeneasVerif/aeneas) nightly-2026.09.17 | `86158eb2e18944c5225959712efb96bce188f40d` | one line removed |

The line taken out of Aeneas switches off the pass that merges identical calls. No call in the Rust source is then folded into another one in Lean:

    sed -i '/^ *(None, "simplify_duplicate_calls", simplify_duplicate_calls);$/d' src/pure/PureMicroPasses.ml

Among the tables in Charon's output file, the one holding the short names used for printing has an order that is not stable across runs. The order does not affect the translation, because Aeneas looks entries up in this table by key. One added line sorts the table, which makes the files written by two runs identical:

```sh
sed -i '/^        for (short, found) in short_names {$/,/^        }$/ s/^        }$/&\n        ctx.translated.short_names.sort_keys();/' charon/src/transform/add_missing_info/compute_short_names.rs
```

Build Charon from upstream source, with upstream's forks of `serde_state` and `tracing-tree` at the commits in Charon's lock file and with this line added. To read the code, Charon uses the nightly compiler that comes with it.

Aeneas is written in OCaml 5 (the commands below use 5.5.0), and its makefile fetches Charon at the commit above and builds it with rustup:

```sh
git clone https://github.com/AeneasVerif/aeneas && cd aeneas
git checkout 86158eb2e18944c5225959712efb96bce188f40d
opam switch create 5.5.0 && eval $(opam env)
opam install calendar core_unix domainslib easy_logging menhir ocamlformat.0.27.0 ocamlgraph odoc \
  ppx_deriving ppx_deriving_yojson progress unionFind visitors yojson zarith
make setup-charon    # the second sed line runs in charon/, before this line is run again
make                 # after the first sed line
export PATH=$PWD/bin:$PWD/charon/bin:$PATH
```

Aeneas's flake.lock pins one set of its OCaml packages, for builds with Nix.

## Trusted components

The proofs take Charon, Aeneas, translate.py, the Rust compiler and the models in `lean/ties/Rust/Std` on trust. Some crates add crate-level models in `Models`, beside the generated files, and a `prepare` script that edits the copy of the source that Charon reads. Where a crate has them, they are among the things the proofs trust.

The machine in the models is a simplified one: allocation cannot fail, the stack cannot overflow, and drops do nothing. The model of `ct::wiped!` is the body it wraps, and in mldsa the model of `hidden!` is its argument. Both are effects of the flag `--cfg=lean`, with which the code is read.

Several other changes are due to the same flag:

- Some types that wipe their whole blocks are read as `Box` and `Vec`. glaze/core, glaze/helped, glaze/lasting, glaze/shared and moulin/mpc are among the crates where this happens.
- The flag removes some depths and some wiping operations. It also removes other barriers like `ct::wiped!` and `hidden!`, zero-filled fields used as padding, and some compile-time checks.
- Tables that moulin/core keeps in a static, formed at first use, are read as formed at each use, and `Prep::long` of moulin/mpc is read as `Prep::new`, whose body it shares.
- In glaze/keygen and graupel/keygen, the runners of parallel jobs are replaced by simple loops, so the proofs do not cover these runners.

## Mutation testing of proofs and tests

[mutants.py](mutants.py) mutates a crate's source to test its proofs, and [test-mutants.py](test-mutants.py) does the same to test the crate's tests.

### Against the proofs

In the lists read by `mutants.py`, a mutation marked kill must break at least one proof, and one marked pass must not break any. A pass mark does not show that a mutation is harmless. Some mutations pass because no claim constrains what they change. *Seeded* mutations appear in no list; the script draws them from a seed, among comparisons, constants, operators and checks.

[mutants-short.py](mutants-short.py) and its Lean counterpart [mutants-short.lean](mutants-short.lean) give a fast test of the marks. The script feeds the lists in [mutant-lists.tsv](mutant-lists.tsv) through a shortened form of the `mutants.py` procedure. It records each verdict, along with the module that failed, in the crate's `runs/mutants.txt`. A mutation under which a proof ends at a limit of time, memory, steps or depth gets the verdict `stopped`, which satisfies a kill mark and is counted separately. Where a crate's README says that a change breaks or fails a proof, this verdict is included. With the `--check` flag, it runs nothing; instead it tallies the verdicts in such reports, names those that disagree with their marks, and counts by list those that are missing or no longer match the Lean text, which `translate.sh --check` ties to the source.

The procedure is cut short in two places. For a mutation marked kill that changes no type or signature, Aeneas receives only the changed functions, and the rebuild covers just the modules that name a changed constant or depend on one. One mutation in 50, selected by a hash of its name, is rerun with full translations and with all modules above the change.

The stored reports list all 7,950 mutations, in 63 crates; those of chain-handshake, -links, -core, -locked, -prepared and -relay do not cover the present source. Of the 7,403 marked kill, 7,308 make a proof fail; the other 95 stop a proof at Lean's limit on steps or depth, which shows less. No proof fails on the 207 marked pass. Of the 340 seeded ones, 281 make a proof fail, 7 stop one at that limit, 14 do not compile or translate, 18 leave the translation as it was, and 20 pass the proofs. [mutants-survived.tsv](mutants-survived.tsv) explains each of the 20; `--check` fails on any other. A failing proof shows that it reads the changed line; it does not show that its statement is then false. A full run needs roughly 1,000 core-hours.

### Against the tests

The lists for the tests are `tests/mutants.tsv` in 74 crates and `tests/lean.tsv` in two. Together they hold 15,693 chosen mutations, each caught by a test. A further 195, in the lists `tests/mutants-laws*.tsv` of 17 crates, probe the tests of the laws that the Lean ties assume, each caught by the test that its row names. Another 135 mutations, 127 of them in nunatak and nunatak-stateless and most on wipes, appear in the lists as comments under a reason; the files `runs/test-mutants-comments.txt` show that they escape every test.

Called with `--report`, `test-mutants.py` pairs a mutation with a test that passes on the original source and fails on the mutant. A crate keeps the pairs in `runs/test-mutants.txt`, plus sibling files for the laws and for rows that need another build. The first line of a report is its command. `bash check.sh mutants` runs in under a minute and fails unless each report holds for the current source and the reports cover the lists. `bash check.sh mutants run` first runs the rows whose lines no longer hold. All rows need roughly 600 core-hours without a report, and about 200 once the reports name the tests.

Most lines of the reports come from runs on AArch64. The rows that a test of the stack catches also ran on x86-64, with the same verdicts. Ten rows on wipes of the stack and on inlining are caught only on x86-64, as are the rows on code for its vector instructions, some of which need VPCLMULQDQ.

### Drawn at random

Chosen mutations reveal little about faults that no one anticipated. For that reason [random-mutants.py](random-mutants.py) draws up to 40 mutations from a crate's source without regard to its tests. Each turns a comparison, an operator, a number or a truth value, disables a refusal or drops a call. Of the crates, 74 keep such a list in `tests/mutants-random.tsv`, with its report in `runs/test-mutants-random.txt`. Of the 2,952 rows, 249 do not compile, while 198 pass all tests and are marked none, the reason given in the last column. Almost all of these leave every result unchanged or alter only space, speed, the depth of a wipe or test code; a small number change a private value or a rare path that no test reaches. Tests written without seeing the draw catch 2,355 rows, and the 150 rows marked added are caught by tests written for them. Tests that had not seen the draw hence catch 94% of the rows that some test catches, which estimates their reach on unlisted changes of these kinds. No drawn list exists for the provers of the aggregates, their vector kernels, the experiments, the network emulator, the crates that test the Lean models of libraries or a few others.

## Sanitizers and Miri

Outside tests, experiments and prototypes, the crates have unsafe code in [aggregate](../aggregate/README.md), in common/clmul and graupel/fhe, in the allocator of common/harness, and in the build of common/ct for Valgrind. No theorem covers any of it. Under AddressSanitizer, ThreadSanitizer and Miri, [sanitize.py](sanitize.py) runs the tests that [sanitize.tsv](sanitize.tsv) lists for all of these but the last; no fault appears in [the stored runs](../../results). The table counts the unsafe blocks in the source that some test entered. Blocks in a macro, or in a file shared by several builds, are counted only once. Three blocks in const functions are excluded, including the two in aggregate/list. The unsafe code and assembly of note 000002's fastp, which commonware links, are checked in that note.

| Crate | Unsafe blocks | AddressSanitizer | Miri |
|-|-:|-:|-:|
| aggregate/buffers | 13 | 11 | 4 |
| aggregate/circuits | 51 | 51 | 46 |
| aggregate/flat-prove | 14 | 14 | 5 |
| aggregate/flat-verify | 71 | 71 | 71 |
| aggregate/prove | 366 | 364 | 216 |
| aggregate/simd | 217 | 215 | 125 |
| aggregate/verify | 222 | 222 | 195 |
| common/clmul | 21 | 21 | 19 |
| common/harness | 4 | 4 | 0 |
| graupel/fhe | 31 | 31 | 23 |
| all | 1,010 | 1,004 | 704 |

- **AddressSanitizer**, with its check for leaks, runs the crates' default tests, less two and less the test of the arena's pages. Every build of the provers and circuits runs for Ice Lake with AVX-512. The main ones also run for AArch64 and for x86-64 or x86-64-v3. The verifiers and simd run for three to six targets; fhe runs for Ice Lake, testing all of its kernels there.
- **ThreadSanitizer** runs the tests of the buffers and of the main builds of the provers, circuits and verifiers, on a processor with AVX-512. Because it skips accesses wider than 16 bytes, the build first splits those into parts.
- **Miri** also detects reads of unset memory, misaligned accesses and writes through a pointer that may only read. Being thousands of times slower, it runs single tests on small inputs under one schedule of two processors, and makes no whole proof. It uses Tree Borrows, because rayon's queues break the stricter aliasing model; it also lets pointers pass through integers and ignores leaks. The rows marked miri-long omit its test that each value is valid for its type, and 247 of the blocks in its column are entered nowhere else.

The tests run with debug assertions, on a patched copy of the crates. [The first patch](sanitize.patch) allocates each large buffer as a heap block of its exact size rather than as a part of the arena, and rewrites gathers, streaming stores and one memory operand in assembly as plain accesses. [The second](sanitize-pools.patch), which ThreadSanitizer goes without, does the same for the provers' kept scratch memory and, under AddressSanitizer, for the parts of the verifier's. [A third](sanitize-miri.patch) replaces what Miri cannot run (assembly, CPUID, some AVX-512 instructions and the verifier in C), shortens tests and drops slow comparisons. As a result, these runs leave the fences after streaming stores untested; the arena is exercised only by its unit tests, and never under Miri. An access that strays from one part of another buffer into the next, or into the spare room of a vector or of fhe's pooled buffers, is not caught. Two lists name the ignored reports, covering all leaks under [tests that leak on purpose](sanitize-leaks.txt) and [a race inside rayon's queue](sanitize-races.txt).

Each tool reports the [faults planted](sanitize-plants.tsv) for it: accesses past a buffer (including by a gather and by a streaming store), a leak, two threads writing to the same place, a write through a shared reference, unset bytes and a misaligned block.

    rustup toolchain install nightly-2026-11-14 --profile minimal -c miri -c rust-src    # for thread and miri
    python3 tools/sanitize.py address x86-64-v3
    python3 tools/sanitize.py check

A run under address or thread needs a processor with the named instructions; the longest last around two hours on 12 cores. Miri runs each build on any processor (for AArch64 with the C compiler aarch64-linux-gnu-gcc), with a row needing anywhere from seconds up to four hours. `check` fails if a stored run is missing, or if the sources of the crates with unsafe code (not counting their tests, manifests and dependencies), the patches, the lists or the options have changed since. It also compares the table and names the blocks that no test entered under AddressSanitizer.

## Other scripts

Each script states its options in its first lines. The commands run from code/.

| Command | What it does |
|-|-|
| `bash tools/pages.sh [figures]` | makes the pages, tables and data that programs write, and with `figures` the figures (Node 22.12) |
| `bash tools/offline.sh [CRATE...]` | runs the checks on a copy of the note with the network cut |
| `bash tools/compilers.sh [CRATE...]` | runs the tests on vectors under several compilers and settings |
| `python3 tools/variants.py EXPERIMENT` | plays the attacks of an experiment on the crates as built and with one rule dropped |
| `python3 tools/machine-code.py` | tells whether tests against faults stand in the machine code, against [machine-code.out](machine-code.out) |
| `python3 tools/sanitize.py TOOL PROCESSOR` | runs the tests of the crates with unsafe code under [a sanitizer or Miri](#sanitizers-and-miri) |
| `python3 tools/pins.py` | tests that the literals in the Lean vector of range keys are the values of the crate's vector file |
| `python3 tools/labels.py [--list]` | lists the labels of hashes and signatures, and looks for labels that serve two uses |
| `python3 tools/labels-planted.py` | tests labels.py on copies in which two labels are made equal ([output](labels-planted.txt)) |
| `python3 tools/altered.py CRATE...` | runs `ct.sh` on an example with one bit of one message flipped, once for each way in which the run then ends ([output](../common/ct/runs/altered.out)) |
| `python3 tools/lines.py [--check]` | renews the counts of lines in the table of crates; with `--cover` it runs Reached.lean on the ties |

`check.sh` calls reference.py, which runs the second programs (some rows through calc_values.py and cargo_test.py), and wiping.py, which names the tests that look for leftover secrets. `float.sh` reads float.txt, the functions that may compute in floating point.
