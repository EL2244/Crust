# The Rust code

Each design with Rust in [the list of designs](../designs.md) has its crate here. The crates are written from scratch, for others to adapt. (Programs whose proofs apply to their binaries are kept in [machine/](../machine/README.md).) A crate contains the party and coordinator logic of the design, a demo, tests and vectors, and, for the designs covered by [the benchmarks](../benchmarks/README.md), a benchmark. For a design that outputs stock signatures (signatures of unmodified FIPS 204 ML-DSA), the demo finishes by handing the signature to the public ML-DSA verifiers ml-dsa and fips204 and, restricted to the empty context, to aws-lc-rs. The crates contain no network code. The list of crates is followed by [What "verified" means](#what-does-verified-mean-here), on what the Lean proofs and the timing checks cover, and by [Security considerations](#security-considerations), which collects the limits that a builder needs to know. [The list of terms](../terms.md) defines the names that recur.

## How do I run it?

The prerequisites are [rustup](https://rustup.rs), a C compiler and CMake for aws-lc-rs, and Python 3.11 to 3.13. `check.sh reference` and `check.sh calc` further require the packages listed in calc/requirements.txt. The [second program](../terms.md#second-program) for majority and helped Moulin depends on Go 1.27, and the one for unaided Moulin on a Python built against OpenSSL 3. The toolchain file pins Rust 1.99.1, which rustup downloads the first time cargo runs. The crates and their proofs expect a 64-bit target.

Two further settings matter. On x86-64, `.cargo/config.toml` sets the flag `-Cllvm-args=-x86-cmov-converter=false`, which prevents the compiler from [replacing a conditional move with a jump](https://discourse.llvm.org/t/rfc-constant-time-coding-support/87781), because a jump that depends on a secret is observable in the timing. On AArch64 the file sets two flags with the same purpose, `-Cllvm-args=-disable-cgp` and `-Cllvm-args=-aarch64-select-opt=false`. Any project that depends on these crates must set these flags for itself, and must repeat them in `RUSTFLAGS` if it sets that variable, since `RUSTFLAGS` overrides the flags from a config file of this kind. That project's release profile must contain `overflow-checks = true`, and this must not be switched off for dependencies under `package."*"`, which in that project covers these crates. Cargo disregards the profiles of dependencies, and the proofs treat the code as built with these checks.

    python3 -m venv ~/venv && . ~/venv/bin/activate
    pip install -r calc/requirements.txt

Run these commands, and those that follow, from this folder.

    cargo run --release -p rime --example demo  # one signature by a group, checked by stock verifiers
    bash check.sh rime                          # format, lints, tests, demo and a quick benchmark
    bash check.sh long earned-without-lab       # whole runs on builds for real keys, which take minutes to an hour
    bash check.sh reference rime                # a second program, in Python, against the vector files
    bash check.sh calc rime                     # the scripts of calc/rime, against their stored output
    bash check.sh patches                       # each patch in prototypes/ and fuzz/ applies
    bash check.sh mutants rime                  # the stored reports on changed source hold for this source
    bash vectors.sh ACVP WYCHEPROOF SHA3        # the full set of vectors for ML-DSA (common/mldsa/vectors)
    bash fuzz/run.sh campaigns 60 rime          # libFuzzer on the messages of whole runs
    bash bench.sh rime 3-of-5                   # the rows in ../benchmarks
    bash ct.sh rime                             # branches, addresses, divisions and floats that depend on secrets
    bash float.sh                               # floating point in the machine code of the libraries
    bash translate.sh --check rime              # the Lean translation matches this source

`ct.sh` further requires x86-64-v3 (or AVX, with `CT_CPUS=x86-64`) or AArch64, objdump and Valgrind (a Valgrind built as [common/ct](common/ct/README.md#running-the-check) describes is needed on AArch64 and also catches divisions and floating-point operations), and `translate.sh` requires Charon and Aeneas at the commits given in [tools/README.md](tools/README.md).

The argument of `check.sh reference` names a row in [tools/reference.py](tools/reference.py), and for `check.sh mutants` it is a crate's folder. In other cases a script is given a crate's package name, the name that [the table of refinement proofs](../lean/TIES.md) uses as well. Often this name is the path with a hyphen for the slash (`graupel-fhe` for graupel/fhe), or the final component of the path (`mldsa` for common/mldsa). Five are exceptions: `aggregate` (aggregate/api), `glaze` (glaze/core), `graupel` (graupel/core), `kem-bytes` (common/kem) and `pingo` (glaze/shared). When no crate is named, `check.sh` covers all crates in its workspace; `ct.sh` covers those with a demo or examples/ct.rs, leaving out the experiments and the crates that declare no secret; `bench.sh` covers those with a benchmark, in both workspaces; and `translate.sh` covers none.

`check.sh` and `translate.sh` require bash and the POSIX utilities. `bench.sh`, `ct.sh` and the scripts in `tools/` require Linux and the GNU utilities. None of the scripts has been tested on anything but Linux. On AMD Zen 4, wherever a README asks for `-Ctarget-cpu=native`, use `-Ctarget-cpu=icelake-server` in its place (for `bench.sh`, by setting `BENCH_FLAGS`). The Commonware crates form a second workspace, at [../commonware](../commonware).

## What form do the crates share?

- **Bytes in, bytes out.** A party is a value with calls that map a coordinator message to a reply. The coordinator is untrusted, and every party checks what it receives as its specification prescribes.
- **Randomness passed in.** A call that draws random values takes a seed, which makes every run repeatable and every call a function that Lean can describe.
- **One meter.** In tests, demos and benchmarks the messages travel through [harness](common/harness), apart from those that a driver merely counts. The harness counts rounds, bytes and time according to [one set of rules](../benchmarks/README.md), and it can tamper with messages to act as a hostile network.
- **Simple, safe Rust.** Most loops are indexed, and closures and iterator chains are rare, because the simpler forms translate into Lean. Looser rules apply to the provers, the homomorphic engine, the code that uses processor instructions behind the Cargo features `instruction`, `clmul` and `vector`, and the crates without a theorem. Each of them flags its unsafe code.

Hash labels start with the name of their design. The prefix `moulin-m/` marks majority Moulin and the forms built on it, `moulin-u/` marks unaided Moulin, `moulin-core/` the layer common to all forms of Moulin, and `serac/` Serac. Forms of Glaze keep the labels of the forms they build on, and other crates use the labels of the designs whose steps they take: ogive, for instance, uses those of Rime's key generation, and rime-earned some of Glaze's and rime-wider's.

## Which crates are there?

<!-- crates -->
The line counts cover the source under src, leaving out blank lines, comments and modules under `cfg(test)`. Tests are nevertheless counted in three places: tests that a crate keeps in src behind a feature, inline test modules declared `pub(crate)`, and tests under a compound condition like `cfg(all(test, ...))`. The last column gives the number of lines reached by the statements of finished refinement proofs. Each count is a link to one folder. A crate's other folders are listed in [the table of refinement proofs](../lean/TIES.md), and only some counts include them. A theorem may cover these lines only for some parameter sets or options, or may only show that their calls return, and the README of each crate tells which. Many theorems also hold only [within bounds](#bounds-under-the-theorems) on streams, lengths and counts.

**Shared parts**

| Crate | What it holds | Lines | Lines under a theorem |
|-|-|-:|-:|
| [common/mldsa](common/mldsa) | ML-DSA and the Keccak hashes, with the parts that a threshold signer needs laid open | 1,624 | [1,447](../lean/ties/Refine/Mldsa) |
| [common/gauss](common/gauss) | a constant-time sampler of discrete Gaussians | 709 | [589](../lean/ties/Refine/Gauss) |
| [common/kem](common/kem) | ML-KEM on bytes and from seeds, over the crate ml-kem | 122 | none |
| [common/clmul](common/clmul) | the carry-less product of 256 bits, in software or by the processor's instruction | 583 | [157](../lean/ties/Refine/SeedEngine) |
| [common/ct](common/ct) | markers for the timing check | 237 | none |
| [common/harness](common/harness) | stock verifiers, the meter, benchmark rows, seeds and hostile messages | 1,271 | none |
| [common/model-test](common/model-test) | cases that compare Rust's library with its models in Lean | 1,954 | none |
| [fuzz](fuzz) | targets for libFuzzer, and a driver that lets it run the campaigns of altered messages | 113 | none |
| [yardsticks](yardsticks) | FROST, threshold and aggregate BLS, stock ML-DSA and a plain list, under the same meter | 1,302 | none |

**One long-term key**

| Crate | What it holds | Lines | Lines under a theorem |
|-|-|-:|-:|
| [rime](rime) | local rejection on replicated pieces, for a handful of parties | 11,236 | [6,596](../lean/ties/Refine/Rime) |
| [rime-wider](rime-wider) | local rejection stretched to larger groups with few corrupt parties | 5,654 | [4,439](../lean/ties/Refine/RimeWider) |
| [rime-earned](rime-earned) | local rejection with a credit in memory in place of counts, in both formats, for a fixed set, replicated pieces or small groups, up to 17 of 25; it also compiles two files of rime-wider | 15,139 | [9,865](../lean/ties/Refine/RimeEarned) |
| [glaze/core](glaze/core) | local nonces under one joint test, with T - 1 corrupt parties, on a dealt key | 6,160 | [5,265](../lean/ties/Refine/Glaze) |
| [glaze/proof](glaze/proof) | the argument that a Glaze signer gives on a released attempt | 3,099 | [1,573](../lean/ties/Refine/GlazeProof) |
| [glaze/engine](glaze/engine) | Glaze's pool of coins on the engine of unaided Moulin | 786 | [704](../lean/ties/Refine/GlazeEngine) |
| [glaze/centred](glaze/centred) | a program that writes the public file that Glaze's centred row reads | 551 | none |
| [glaze/keygen](glaze/keygen) | key generation with no dealer for Glaze at N > T, in five rounds | 4,530 | [2,205](../lean/ties/Refine/GlazeKeygen) |
| [glaze/joined](glaze/joined) | Glaze with its cheaper parts joined: a shorter proof, links inside the engine, challenges from the coordinator | 9,410 | [6,212](../lean/ties/Refine/GlazeJoined) |
| [glaze/groups](glaze/groups) | lasting keys on small groups for the joined form | 1,618 | none |
| [glaze/lasting](glaze/lasting) | Glaze on a lasting engine key: one store for all parties, and any listed set signs on a small pool; it compiles files of glaze/joined | 9,619 | [8,096](../lean/ties/Refine/GlazeLasting) |
| [glaze/lasting-samples](glaze/lasting-samples) | commitments by one sample for all verifiers: samples, set-up, store and the proof of a score; it compiles files of glaze/lasting, glaze/joined and moulin/core | 4,728 | [3,828](../lean/ties/Refine/GlazeSamples) |
| [glaze/lasting-levers](glaze/lasting-levers) | the signer on these commitments, with six levers on the session; it compiles files of the two crates above, glaze/joined and moulin/core | 4,574 | [4,027](../lean/ties/Refine/GlazeLevers) |
| [glaze/shared](glaze/shared) | Pingo: Glaze with a check on shares, for an honest majority of each signer set | 11,467 | [8,642](../lean/ties/Refine/Pingo) |
| [glaze/helped](glaze/helped) | Pingo with helpers: f + 1 or more holders approve, and the other signers check, on seeds or on dealt masks, or leave deposits ahead of time | 13,889 | [9,255](../lean/ties/Refine/PingoHelped) |
| [moulin/core](moulin/core) | the signing layer that all forms of Moulin share | 3,946 | [3,079](../lean/ties/Refine/MoulinCore) |
| [moulin/mpc](moulin/mpc) | the computation with one honest party that unaided Moulin runs on | 8,105 | [6,126](../lean/ties/Refine/MoulinUnaided) |
| [moulin/unaided](moulin/unaided) | the rejection test in MPC, with T - 1 corrupt parties | 4,854 | [3,756](../lean/ties/Refine/MoulinUnaided) |
| [moulin/block](moulin/block) | unaided Moulin with one large block of attempts for each session | 1,254 | [1,033](../lean/ties/Refine/MoulinBlock) |
| [moulin/majority](moulin/majority) | the rejection test in MPC with an honest majority, plain and packed | 8,498 | [6,522](../lean/ties/Refine/MoulinMajority) |
| [moulin/majority-full](moulin/majority-full) | a fuller library of majority Moulin, with approvals and key files | 17,027 | [14,617](../lean/ties/Refine/MoulinMajorityFull) |
| [moulin/helped](moulin/helped) | T signers, T - 1 of them corrupt, on batches that helpers prepared | 1,996 | [1,288](../lean/ties/Refine/MoulinHelped) |
| [moulin/lines](moulin/lines) | a nonce from fewer secret signs, for majority Moulin | 2,709 | [433](../lean/ties/Refine/MoulinLines) |
| [graupel/core](graupel/core) | the nonce from an encrypted seed, and the test under encryption | 3,271 | [2,511](../lean/ties/Refine/Graupel) |
| [graupel/fhe](graupel/fhe) | the homomorphic engine of Graupel | 7,225 | [1,206](../lean/ties/Refine/GraupelFhe) |
| [graupel/reshare](graupel/reshare) | resharing for Graupel | 1,201 | [1,099](../lean/ties/Refine/GraupelReshare) |
| [graupel/keygen](graupel/keygen) | key generation for Graupel with no dealer | 3,491 | [3,083](../lean/ties/Refine/GraupelKeygen) |
| [gyre](gyre) | the response that wraps, with robust openings | 5,627 | [5,295](../lean/ties/Refine/Gyre) |
| [gyre-helped](gyre-helped) | the Gyre circuit with helpers, with T - 1 corrupt parties | 7,298 | [6,721](../lean/ties/Refine/GyreHelped) |
| [nunatak](nunatak) | two of three sign, on an adder that the third deals | 8,154 | [7,470](../lean/ties/Refine/Nunatak) |
| [nunatak-stateless](nunatak-stateless) | any three of four sign and keep no record between requests, with key generation | 14,103 | [12,557](../lean/ties/Refine/Stateless) |
| [seed-engine](seed-engine) | shared bits, residues and values modulo 2^n from seeds, with a check and a verdict for each party | 34,123 | [30,664](../lean/ties/Refine/SeedEngine) |
| [nunatak-cores](nunatak-cores) | Nunatak for f + 1 signers among 2f + 1 or 3f + 1, in two forms | 6,093 | [5,167](../lean/ties/Refine/NunatakCores) |
| [serac](serac) | Serac: a shared Gaussian nonce, a rounding on cores and a secret test on one number | 7,141 | [6,057](../lean/ties/Refine/Serac) |
| [frazil](frazil) | Frazil: a nonce on two shared tables, an open commitment, a late coin and a chain of attempts | 9,766 | [7,994](../lean/ties/Refine/Frazil) |
| [frazil-robust](frazil-robust) | robust Frazil: signing continues with f cheaters among 3f + 1 | 8,826 | [7,648](../lean/ties/Refine/FrazilRobust) |
| [large-engine](large-engine) | shared bits, residues and values modulo 2^n for up to 200 holders, from words dealt on pair keys | 8,410 | [7,684](../lean/ties/Refine/LargeEngine) |
| [frazil-large](frazil-large) | Frazil for 7 to 100 holders on that engine, with key generation | 4,386 | [3,574](../lean/ties/Refine/FrazilLarge) |
| [outside-tables](outside-tables) | Frazil for any T of N outside signers, up to N = 64, on batches that helpers hand over | 3,909 | [3,426](../lean/ties/Refine/OutsideTables) |
| [yedoma](yedoma) | Yedoma: the standard's own tests, run in secret among 2f + 1 or more | 8,607 | [7,465](../lean/ties/Refine/Yedoma) |
| [all-live](all-live) | local rejection when all N parties answer | 2,685 | [2,420](../lean/ties/Refine/AllLive) |
| [ogive](ogive) | nonces on pairs, a late coin and a chain that stops at the first pass, for three or four parties with one cheater | 5,984 | [5,252](../lean/ties/Refine/Ogive) |

**Short-lived keys**

| Crate | What it holds | Lines | Lines under a theorem |
|-|-|-:|-:|
| [nilas](nilas) | exactly T parties make a key and sign in two rounds | 2,165 | [1,985](../lean/ties/Refine/Nilas) |
| [nilas-root](nilas-root) | a long-term key certifies the short-lived ones | 321 | [301](../lean/ties/Refine/NilasRoot) |
| [range-keys](range-keys) | a key dealt with all its nonces, for a range of heights | 3,109 | [2,865](../lean/ties/Refine/RangeKeys) |
| [freshet](freshet) | one signature from the two votes of a view | 4,468 | [3,896](../lean/ties/Refine/Freshet) |

**Seeds and timelocks**

| Crate | What it holds | Lines | Lines under a theorem |
|-|-|-:|-:|
| [varve](varve) | a seed for each view, from hashes and Shamir sharing | 3,032 | [2,796](../lean/ties/Refine/Seed) |
| [varve-keys](varve-keys) | an ML-KEM key for each view, opened by its votes | 1,357 | [1,287](../lean/ties/Refine/Seed) |
| [own-key-timelock](own-key-timelock) | a timelock with no joint key generation | 1,080 | [986](../lean/ties/Refine/OwnKeys) |

**Aggregates**

| Crate | What it holds | Lines | Lines under a theorem |
|-|-|-:|-:|
| [aggregate/api](aggregate/api) | registration, proving and checking behind one interface, with demo and benchmark | 50 | none |
| [aggregate/digest](aggregate/digest) | the extractable digest of many signatures | 595 | [546](../lean/ties/Refine/Digest) |
| [aggregate/hash](aggregate/hash) | the keyed hash behind the oracles of Moraine | 931 | none |
| [aggregate/registry](aggregate/registry) | the commitment to a list of keys | 350 | [318](../lean/ties/Refine/Registry) |
| [aggregate/verify](aggregate/verify) | the verifier of two-layer Moraine, also built as verify-clmul and verify-portable | 17,060 | [6,994](../lean/ties/Refine/Aggregate) |
| [aggregate/circuits](aggregate/circuits) | its circuits, also built as circuits-gf128, -gf192, -narrow and -ring | 21,778 | none |
| [aggregate/prove](aggregate/prove) | its prover, also built under the same four suffixes | 30,662 | none |
| [aggregate/reference](aggregate/reference) | a second verifier, written from the specifications alone | 5,183 | none |
| [aggregate/variants-reference](aggregate/variants-reference) | a second verifier of the four variants of two-layer Moraine | 1,379 | none |
| [aggregate/flat-reference](aggregate/flat-reference) | a second verifier of flat Moraine, with Derive | 2,897 | none |
| [aggregate/flat-verify](aggregate/flat-verify) | the verifier of flat Moraine | 12,504 | [3,418](../lean/ties/Refine/Flat) |
| [aggregate/flat-verify-registered](aggregate/flat-verify-registered) | the same source for registered keys | shared | [5,303](../lean/ties/Refine/FlatRegistered) |
| [aggregate/flat-verify-203](aggregate/flat-verify-203) | the same source at a higher level of security | shared | [6,011](../lean/ties/Refine/Flat203) |
| [aggregate/flat-prove](aggregate/flat-prove) | the prover of flat Moraine | 4,423 | none |
| [aggregate/flat-prove-registered](aggregate/flat-prove-registered) | the same source for registered keys | shared | none |
| [aggregate/flat-prove-203](aggregate/flat-prove-203) | the same source at a higher level of security | shared | none |
| [aggregate/simd](aggregate/simd) | vector instructions with emulations, for the provers and the check of a plain list | 4,241 | none |
| [aggregate/buffers](aggregate/buffers) | large buffers for the provers | 222 | none |
| [aggregate/vectors](aggregate/vectors) | valid and false aggregates that the verifiers of the two-layer forms read | 207 | none |
| [aggregate/list](aggregate/list) | a plain list checked on vector kernels, the yardstick for the checks of aggregates | 622 | none |

**Experiments**

| Crate | What it holds | Lines | Lines under a theorem |
|-|-|-:|-:|
| [quorum-lock](quorum-lock) | a payload that T votes on one message open | 682 | [609](../lean/ties/Refine/QuorumLock) |
| [experiments/leak-demo](experiments/leak-demo) | a signer of FROST's shape, and the averaging attack on it | 464 | none |
| [experiments/reshare-leak](experiments/reshare-leak) | a verdict that leaks key bits in one step of a flawed resharing protocol, and its repair | 172 | none |
| [experiments/resets](experiments/resets) | repeated randomness and cloned processes, played against these crates | 557 | none |
| [experiments/attacks-range-keys](experiments/attacks-range-keys) | attacks on range keys, as built and with rules dropped | 17 | none |
| [experiments/attacks-rime](experiments/attacks-rime) | attacks on the crate rime, as built and with one rule dropped or one fault added | 1 | none |
| [experiments/attacks-yedoma](experiments/attacks-yedoma) | copies, repeats, later reads and dropped rules, played against Yedoma and the engine on seeds | 8 | none |
| [experiments/link-copies](experiments/link-copies) | what a copied dealer shows in the link of the engine on seeds, counted on nunatak-cores and serac | 999 | none |
| [experiments/attacks-graupel](experiments/attacks-graupel) | attacks on the crates of Graupel, as built and with one rule dropped | 31 | none |
| [experiments/attacks-gyre](experiments/attacks-gyre) | attacks on Gyre, played on a copy of its crate with single rules dropped, and on the variant for copied processes | 1,755 | none |
| [experiments/attacks-frazil](experiments/attacks-frazil) | attacks on the crates of Frazil and Serac, each with one rule dropped, one duty of a host broken or one step outside the model | 100 | none |
| [experiments/attacks-general](experiments/attacks-general) | faults of implementation (samplers, stores, arguments, joins, flags, guards, compilation), played against these crates as built and with one rule dropped | 7 | none |
| [experiments/attacks-stateless](experiments/attacks-stateless) | attacks on the stateless signer for four parties, played against its crate as built and with one rule dropped or one fault injected, and replays on Rime with hashed nonces | 1,535 | none |
| [experiments/attacks-gyre-helped](experiments/attacks-gyre-helped) | attacks on helped Gyre, played against its crate with one rule dropped or one event added; it builds three files of the tests of gyre-helped | 261 | none |
| [experiments/attacks-lists](experiments/attacks-lists) | an attack on the key generation for threshold BLS of the yardsticks, as built and with one rule dropped | 6 | none |
| [experiments/attacks-moraine](experiments/attacks-moraine) | attacks on flat and two-layer Moraine, played against their crates as built and with one rule dropped | 45 | none |
| [experiments/attacks-moulin-helped](experiments/attacks-moulin-helped) | attacks on packed and helped Moulin, as built and with one rule dropped | 95 | none |
| [experiments/attacks-moulin-unaided](experiments/attacks-moulin-unaided) | shared streams and a false mark, played against unaided Moulin and its core, as built and with rules dropped | 47 | none |
| [experiments/t0-recovery](experiments/t0-recovery) | the low bits of a public key, computed from signatures | 430 | none |
| [experiments/attacks-aggregates](experiments/attacks-aggregates) | a second accepted aggregate on one statement, played against the crates of Moraine | 59 | none |
| [experiments/unit-times](experiments/unit-times) | kernels and libraries timed on one core, for the units of the cost scripts | 412 | none |
| [experiments/aggregate-without-vector](experiments/aggregate-without-vector) | whole runs of aggregate/api against its vectors, on a build of the verifier with no feature | 5 | none |
| [experiments/party-heap](experiments/party-heap) | the heap that a party holds in a session of unaided Moulin, majority Moulin, Gyre and robust Frazil | 272 | none |
| [prototypes/graupel-acyclic](prototypes/graupel-acyclic) | a patch that runs Graupel's engine on a list with no key cycle | a patch | none |
| [prototypes/graupel-stages](prototypes/graupel-stages) | a patch that times Graupel's block by stages, with look-ups on cosets and with two residues from each inner product | a patch | none |
| [prototypes/stream-count](prototypes/stream-count) | a patch that counts what a holder of frazil-large reads from Keccak | a patch | none |
| [prototypes/graupel-moduli](prototypes/graupel-moduli) | a patch that certifies Graupel's blocks at other moduli, key distributions and error widths | a patch | none |
| [prototypes/aggregate-tables](prototypes/aggregate-tables) | a patch that makes the provers write the table of each outer proof, for [aggregate-forms.sh](../lean/run/aggregate-forms.sh) and [aggregate-sample.sh](../lean/run/aggregate-sample.sh) | a patch | none |
| [prototypes/frazil-sets](prototypes/frazil-sets) | a patch that makes Frazil sign for ML-DSA-44 and ML-DSA-87 | a patch | none |
| [prototypes/timed-changes](prototypes/timed-changes) | a script that times one program on builds with and without a small change | a script | none |
| [prototypes/serac-sets](prototypes/serac-sets) | a patch that makes Serac sign for ML-DSA-87 | a patch | none |
| [prototypes/moulin-modules](prototypes/moulin-modules) | a patch that runs unaided Moulin and its blocks on the engine over modules | a patch | none |
| [prototypes/yedoma-sets](prototypes/yedoma-sets) | a patch that makes Yedoma sign for ML-DSA-44 and ML-DSA-87 | a patch | none |
| [experiments/joined-without-lab](experiments/joined-without-lab) | vectors of glaze/joined and glaze/groups, and signatures in each form, on a build with no test feature | 112 | none |
| [experiments/earned-without-lab](experiments/earned-without-lab) | descriptions, keys and signatures of rime-earned, on a build with no test feature | 4 | none |
| [experiments/earned-check-share](experiments/earned-check-share) | the share of draws that pass a part of the key check of rime-earned; it builds files of rime-earned | a program | none |
| [experiments/shared-without-dealer](experiments/shared-without-dealer) | whole runs of glaze/shared against its vectors, on a build with no test feature | 10 | none |
| [experiments/helped-without-dealer](experiments/helped-without-dealer) | whole runs of glaze/helped against its vectors, on a build with no test feature | 10 | none |
| [experiments/lasting-without-lab](experiments/lasting-without-lab) | whole runs and a few refusals of glaze/lasting and lasting-levers, on builds with no test feature | 54 | none |
| [experiments/table-from-keys](experiments/table-from-keys) | the time to hash a table that follows the key list, beside a plain list | 15 | none |
| [experiments/nibble-sums](experiments/nibble-sums) | sums over seeds of bits and of values modulo 16, timed for nine slots among 25 | 175 | none |
| [experiments/attacks-earned](experiments/attacks-earned) | attacks on Rime on a ramp and Rime with earned responses, played on rime-wider and rime-earned, with some on all-live, which the first builds on | 150 | none |
| [experiments/attacks-glaze](experiments/attacks-glaze) | attacks on Glaze, played against its crates | 4,413 | none |
| [experiments/attacks-moulin-majority](experiments/attacks-moulin-majority) | attacks on majority Moulin, played against its crate at the sizes of ML-DSA-65 | 1,101 | none |
| [experiments/attacks-nunatak](experiments/attacks-nunatak) | attacks on Nunatak and Nunatak on cores, played against their crates as built and with one or two rules dropped | 2,989 | none |
| [experiments/attacks-pingo](experiments/attacks-pingo) | attacks on Pingo, its forms with helpers and Ogive, with one rule dropped or with copies, repeats, faults and more than f stores | 927 | none |
| [experiments/attacks-varve-freshet](experiments/attacks-varve-freshet) | attacks on Freshet, Varve, Varve keys, the own-key timelock and the quorum lock, played against their crates | 77 | none |
| [experiments/frazil-opened](experiments/frazil-opened) | whole runs of frazil with nonces, kits and test values opened and compared with the formulas of the proof | 911 | none |
| [experiments/freshet-without-parts](experiments/freshet-without-parts) | what freshet shows in a build with no feature | 1 | none |
| [experiments/quorum-lock-without-lab](experiments/quorum-lock-without-lab) | what a build of the quorum lock with no feature shows | 1 | none |

<!-- end of crates -->

## What does "verified" mean here?

[Charon and Aeneas](tools/README.md) translate the source of a crate into Lean definitions. A refinement theorem over them says that each step it covers returns on all byte strings from other parties (at certain steps, only strings no longer than a stated length) and computes the same result as a Lean specification, assuming stated premises about values from the caller, about hashes and about calls to outside code, not all of which are proved. In many signers, that specification is also the model on which the security theorem is stated, and some proofs take its bound across to a game over the translated code. In other crates it is a short specification private to the proof, and no bound results. At certain steps a theorem goes no further than showing that the step returns or upholds stated rules, or it assumes that the step returns. A crate's theorems appear in its README, and [the table of ties](../lean/TIES.md) says which of them come with a bound.

### Bounds under the theorems

Many of these theorems hold only within a bound. [BOUNDS.md](../lean/BOUNDS.md) lists such places, with what happens past each bound and what pays for it. The bounds are of four kinds.

- **Streams that do not run short.** A theorem assumes that a hash stream holds enough of the values that its sampler accepts. For ML-DSA these are [256 bytes for the challenge](../lean/BOUNDS.md#s101) and, for a matrix entry, [336 triples](../lean/BOUNDS.md#s29) in the crates that use the sampler of mldsa and [in range keys](../lean/BOUNDS.md#s81), [448 triples or 1,344 bytes](../lean/BOUNDS.md#s24) in rime, in moulin/core and in [the fuller library of majority Moulin](../lean/ties/Refine/MoulinMajorityFull/Main/BaseHash.lean), and 2^20 triples for [unaided Moulin](../lean/BOUNDS.md#s28). Other theorems read at most 336 triples for a matrix entry, 481 bytes for a key polynomial and 256 bytes for each challenge ([all-live](../lean/BOUNDS.md#s60), [its verifier](../lean/BOUNDS.md#s68), [glaze/joined](../lean/BOUNDS.md#s76)). Some assume that every position below 2^56 in a stream has a usable string within 1,024 bytes of it ([dense streams](../lean/BOUNDS.md#s17)). The nonces of [Pingo with helpers](../lean/BOUNDS.md#s41) and of [its dealt form](../lean/BOUNDS.md#s40) need the same bound as Pingo's own.
- **Loops that end.** Where the code does not bound a sampling loop, the theorem covers only the runs in which the loop ends. Among these loops are [Ogive's coin](../lean/BOUNDS.md#s34), [the kept points of rime-earned](../lean/BOUNDS.md#s44), [Graupel's dealt points](../lean/BOUNDS.md#s52), [Varve's hashes](../lean/BOUNDS.md#s82) and [the sampler of ML-KEM](../lean/BOUNDS.md#s69). The theorems on [the signer of claims](../lean/BOUNDS.md#s58) in seed-engine need a later try of ML-DSA-87, below a 64-bit count, to give a signature, and those on robust Frazil need one in each 256 tries.
- **Full values.** Some games on bytes draw a hash output only among those that hold enough usable values, among them the games for [Freshet](../lean/BOUNDS.md#s88) (values of 2^18 bytes), [Gyre](../lean/BOUNDS.md#s89), [Nilas's pads](../lean/BOUNDS.md#s99) and [the own-key timelock](../lean/BOUNDS.md#s100). If an output falls short, the code of Gyre and of the timelock reads on and Nilas fills zeros, and the theorems say nothing about that run.
- **Lengths and counts.** Several theorems apply only under a limit on calls, batches or input bytes, for example [2^20 calls of the parties](../lean/BOUNDS.md#s32) or [2^62 bytes in a message](../lean/BOUNDS.md#s6). The games on translated code for [range keys](../lean/BOUNDS.md#s80), [Freshet](../lean/BOUNDS.md#s94), [majority and helped Moulin](../lean/BOUNDS.md#s102) and [Gyre](../lean/BOUNDS.md#s96) refuse inputs above a length that lies between 2^58 and 2^62 bytes and that each row gives; Gyre's crate sets no such limit. In [Graupel's game on bytes](../lean/BOUNDS.md#s97) a coin whose list of pieces has 2^61 bytes or more keeps the model's answer, and no party forms such a list. These games go on after such an input and say nothing of what the crate does with it. In the three forms of Glaze on a [lasting engine key](../terms.md#engine-key), [the theorems on a signer's calls](../lean/BOUNDS.md#s93) hold only for strings shorter than 2^32 bytes, and in glaze/lasting-levers for replies of a session under 2^31 bytes; they say nothing of a call past these limits or of what follows it. Those on [signing in glaze/joined](../lean/BOUNDS.md#s75) apply only to strings shorter than 2^32 bytes and to calls with fewer than 2^32 seeds or picks. The theorem on the names of views and labels in large-engine holds below [2^16 rounds](../lean/BOUNDS.md#s103); the code writes the round in two bytes, so past that point numbers repeat in pads and in the chain.

Some theorems also assume [the checks on lists and files](../lean/BOUNDS.md#premises-that-a-program-tests) that scripts in lean/run and lean/ties/test carry out.

### Compiled code and trusted parts

The proofs concern the source code. A compiled program is outside them, and a compiler may delete a second check against machine faults. A [comparison of machine code](tools/machine-code.py) on x86-64 (rustc 1.99.1, release profile, default features) examines five such checks in `moulin/majority-full` and `rime-earned` that sit behind a barrier. All five are present in [each of four builds](tools/machine-code.out), namely the default build, a build with one codegen unit, and two builds with fat link-time optimization. Once the barrier is taken out, three of the checks in `moulin/majority-full` vanish from all four builds.

The proofs take on trust the Rust compiler, the translation, and the external crates that the code calls (chiefly ML-KEM, called largely from a file `src/ext.rs`). [One list](../ideas/methods/formal-methods.md#trusted-base-and-limits) sorts the trusted parts by kind, and the README of each crate gives the ones specific to that crate. For four crates, the translators read a copy that a script in the folder `translate` has edited, and the proofs take those edits on trust. The proofs are silent on timing and on the wiping of secrets. [Theorems on binaries](../ideas/methods/machine-code.md) address these points, for separate programs located outside this folder.

### Timing

`ct.sh` traces the paths of one run under Valgrind. Over the code in this tree that the examples reach, not counting the experiments, it flags no secret-dependent branch, address, division or floating-point operation, in [226 runs](common/ct/runs/all.out) on builds for x86-64 and x86-64-v3 and in [96 runs](common/ct/runs/all-aarch64.out) on AArch64.

Most runs are honest and never get to a path that refuses. [tools/altered.py](tools/altered.py) covers some of those paths by flipping one bit of one message at a time, in up to 40 kinds of message of an example. It sorts how the run then ends (its *ends*) and traces one run per end; places in the example itself or in the harness do not count. In the 44 crates whose examples pass messages through the meter it flags nothing, in [852 such runs](common/ct/runs/altered.out) on the two x86-64 builds and in [426](common/ct/runs/altered-aarch64.out) on AArch64. Apart from two changes of one message, after which the example of gyre runs past the script's limit on time, these are all the ends it found. [common/ct/runs/all.sh](common/ct/runs/all.sh) cuts these runs into parts, which take about 340 core-hours on x86-64 and 56 on AArch64.

These checks do not consider secret any value that the code marks as public. Such values include the rejections in uniform sampling (their count and, in many crates, where they fall), the results of some tests on secrets, which show in the running time, and, in some examples, a coordinator's coins. Some examples leave variable-time code out, for instance the cleartext models of Graupel's engines, and some generate their inputs in floating point and mark them afterwards. Except for floating point and system calls, a location flagged inside a crate from crates.io or note 000002's fastp goes into a separate report and does not make the check fail. Overflow checks on secret values get the same treatment, because a correct program never takes their branch.

The verdict is for builds with the pinned compiler, the release profile and the flags given under [How do I run it?](#how-do-i-run-it). On x86-64 some masked selections become branches when its flag is absent. Many masks pass through no barrier, so a profile-guided build, or one optimized at link time, may turn them into jumps even with the flag, and such builds are checked for a few programs only. Serac's run in one profile-guided build [branches on a mask](experiments/attacks-general/compiled.out) in seed-engine, a mask that no barrier shields. On AArch64, when its flags are left off, a 128-bit multiplication that carries an overflow check branches on the size of its operands. The flags do nothing for a mask held constant over a loop, and such masks go through `black_box` instead.

The check observes branches and addresses and is blind to the processor. Some cores still have data-dependent timing, and compiled Rust need not keep to the rules on loads that avoid it; [note 000002](../../000002-fast-p521-p384/writeup/A-lifting.md#processors) sorts the effects by core and says where to disable speculative store bypass (SSBD) or to set Arm's data-independent timing (DIT). [Timing tests](../bench/ct/README.md) measure 43 calls on secrets, in the shared crates and in Rime, Nilas, Glaze, Moulin and Gyre, on special classes of inputs against random ones. On five of thirteen cores no call differs; elsewhere some do, most by under three cycles, the largest by 88 in 30,000.

`float.sh` reads the machine code of the libraries, on x86-64 or AArch64, without running it. Floating point occurs only in the functions of [tools/float.txt](tools/float.txt), where its operands are public. Excluded are the experiments, the harness, the yardsticks, the crates that declare no secret, crates from crates.io and generic or inline code that only a test, example or caller instantiates.

## How else is the code checked?

The tests modify messages one at a time and require that nothing panics and that no signature is issued on a different message. Most of these campaigns have a 20-second limit. That leaves a default run with a sample of its cases, and on long protocols a small one (`HOSTILE_SECONDS=0` runs all). Runs of every case are kept as `runs/hostile.txt`, among others for [rime](rime/runs/hostile.txt), [nilas](nilas/runs/hostile.txt), [moulin/majority](moulin/majority/runs/hostile.txt), [moulin/unaided](moulin/unaided/runs/hostile.txt), most campaigns of [frazil](frazil/runs/hostile.txt) and the verifiers of [two-layer](aggregate/verify/runs/hostile.txt) and [flat](aggregate/flat-verify/runs/hostile.txt) Moraine.

In [fuzz](fuzz), libFuzzer picks the changes by coverage and checks the verifiers against independent ones. [Small mutations of the source](tools/README.md#mutation-testing-of-proofs-and-tests) probe the proofs and, for many crates, the tests. Tests of the crates with unsafe code also run under [sanitizers and Miri](tools/README.md#sanitizers-and-miri), which report no fault.

Saved outputs are in a folder `runs`, the majority stored under the command that produced them. [tools/compilers.sh](tools/compilers.sh) compares most vectors across several compilers and settings, and [tools/labels.py](tools/labels.py) prints a list of the hash labels for readers. That script is a reading aid. A clean run does not mean that two uses are separated.

External crates are fetched from crates.io and pinned in Cargo.lock; commonware also takes one by path from note 000002. Scripts for the computed figures are in [calc](calc), and [tools](tools/README.md#other-scripts) lists the programs that check the tree or generate its pages.

## Security considerations

Wiping is a best effort. It is sized and tested for the pinned compiler at optimization levels 2 and 3, and it touches neither registers nor the copies a caller makes by moving a value. In [runs of the examples](common/ct/README.md#running-the-check) most steps of a party return with secrets in vector registers, up to 240 bytes on x86-64 and 384 on AArch64, not counting the yardsticks. With the same exception, a step of a party leaves up to 480 such bytes in dead frames before the message is known and 40 after it; in Rime, whose states move by value with a token and digests in them, it leaves up to 1,128. At other optimization levels, or with other flags or link-time optimization, a wipe of the stack can fall short, a mask can be compiled as a branch, and a test that is repeated against faults can be [folded into its first instance](tools/machine-code.py).

A moved or boxed value can hold stale bytes from the stack in its padding and unset parts, and a drop wipes them only where the value's type has been written to do so. An allocation failure ends the process, and no wiping takes place. The proofs assume that allocation succeeds, and blocks holding public values, or messages in wire form, are freed without wiping.

The models assume a machine that computes and stores correctly. Some crates, as their READMEs record, test some values twice to catch a single transient fault. No crate is hardened against all faults, or against a system that copies memory to swap or to a core dump. Lengths, places, parameters and other values that come from the caller can make a call panic by falling outside their stated ranges, and the calling program must then drop the state the call held. Beyond this, the calling program has duties that nothing in the code enforces. [The definitions](../specs/definitions.md#duties-of-the-calling-program) cover the ones on dealt keys, a dealer's links, committees, inputs, stores, builds and counts, and each specification and each crate lays down further ones.

ML-KEM, AES, large integers, Commonware, the stock verifiers and the other crates from crates.io are trusted as-is. In the proofs their calls are functions that return, and `ct.sh` reports places inside them separately. Both treat [note 000002's crate](../../000002-fast-p521-p384/code/small/rust/README.md#proofs) for P-521 in the same way, and the proofs take its ECDH to give a value on each tested point; its own proofs and tests stand in that note.

The features `testing`, `lab`, `cheat`, `dealer`, `trial-rows`, `vectors` and `insecure-engine` disable security, as do the mocks in the crates for Commonware. The features `parts`, `inner` and `internals` give access to inner calls, and the duties of those calls fall to whichever crate enables the feature. Cargo unifies features across all the crates of a build, so a feature that disables security or gives access to inner calls is active for every one of them once one crate enables it. Many crates enable such a feature in all of their tests, and for some of them a crate in experiments, with "without" in its name, runs a build without it.

Variants built on vector or carry-less instructions, chosen by the processor or by a feature, lie outside the proofs and are tested against the variants that use no such instructions. Valgrind does not run the 512-bit ones. Those that handle secrets, the lists of clmul and the AES streams of seed-engine, are [traced by single steps](../bench/ct/wide) instead.

The timing check tests the paths of some runs and does not rule out side channels. Constant time was not a design goal for the Python programs, calc, the experiments, the prototypes, tests, benchmarks, some demos and examples, or the code gated behind features that disable security. In places they branch on secrets or handle them in floating-point arithmetic.

Tests, vectors, timing checks, some demos and the Lean witnesses frequently run on substitutes that provide no secrecy or that leave a step out (dealers, engines in the clear, small parameter sets, fixed matrices, short key checks, in-memory hosts and links, toy KEMs). Their networks are mostly simulated. Several crates hold a trusted dealer in their default build, in place of key generation (glaze/core, glaze/joined, graupel/core, all-live and quorum-lock among them) or beside it (serac and frazil-large among them). Where a crate's default build or measured rows use a substitute, this is stated in the opening of its README, further down among its limits, or in the header of its benchmark.

Tests, vectors, demos and benchmarks use fixed seeds, or seeds computed from one text that the run and each panic print. This makes their keys public. A calling program must take its seeds from the system's source of randomness. Unless the README of the crate says otherwise, each call that draws gets a fresh seed, and the state of a party is neither copied nor set back. In several designs a repeated seed or a copied process [gives a forgery](experiments/resets).
