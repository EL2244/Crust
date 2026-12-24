# The Rust signer and verifier, proved equal to their models

Lean proves that the crate [faest](../../potluck/rust/crates/faest), as Charon and Aeneas translate it, computes the model's schemes with AES-128 and SHAKE128: FAEST v3 of [Faest/Spec](../Faest/Spec/Scheme.lean) and FAEST′ of [Potluck/Spec](../Potluck/Spec/Scheme.lean). This holds for the four 128-bit parameter sets and all keys, messages, coins and signatures, down to their bytes, and these calls return without a panic or an overflow unless the table says otherwise. The theorems rest on Lean's three standard axioms.

| Statement | What the code does |
| --- | --- |
| `Generates` | `SecretKey::new` refuses a key whose two low bits are set, and otherwise gives a valid pair of keys, whose public key encodes as `x ‖ y` |
| `Signs` | `sign_with` gives the model's signature under every valid pair of keys, with $H_3$, which derives the signer's coins, hashing the key without $x$, and panics only if no counter is admissible |
| `Verifies` | `verify` gives the verdict of the model's verifier on every string of bytes |
| `SignaturesVerify` | `verify` accepts what `sign_with` returns under a key from `SecretKey::new` |
| `SignsWithCoins` | for FAEST′, `sign_with_coins`, the reference for threshold signers, gives the model's presignature, finished on the digest; the model has no such signer for v3 |

The statements are in [FaestRefine/Spec/Statement.lean](FaestRefine/Spec/Statement.lean), roughly 70 lines, which instantiates the random oracle with SHAKE128. [Main.lean](FaestRefine/Main.lean) proves them from a single contract per function in [FaestRefine/Proof](FaestRefine/Proof); [FaestRust](FaestRust) contains the output of Aeneas. The crate's constant tables belong to the translation and are proved equal to those of [Faest/Spec/Tables](../Faest/Spec/Tables).

## What is trusted

- **The translators and the compiler.** Charon, Aeneas and the models of Rust's library in Aeneas's Lean library give the meaning of the source. No theorem relates it to the binary that rustc produces.
- **The models of tf-core**, described below. [outside.txt](FaestRust/outside.txt) lists the ones the crate calls, with `usize::trailing_zeros`, `black_box` and `OnceLock`, which Aeneas's library lacks. [The model of `OnceLock`](FaestRust/FunsExternal.lean), the cell holding the tables, computes its value on every call. That is correct since each of the two cells has a single call, whose closure captures nothing; this is read from the source and tested by comparing the tables.
- **What is not translated.** These are `generate` and `sign`, which draw the coins, the names, lists and getters of the sets, `from_id`, `embed`, the search for a counter under a caller's test and unused derived traits. Aeneas omits the calls of `drop`, which wipe values; the clearing of [spare bytes](../../potluck/rust/docs/testing.md#erasure-and-durability) is taken to change no value.

The proofs say nothing of timing, of hardware faults or of what stays in memory. Memory allocation is taken to succeed and the stack to suffice.

## The models of tf-core

The crate [tf-core](../../potluck/rust/crates/tf-core) reaches AES, carry-less multiplication, bit matrices and eight parallel Keccak states through intrinsics and raw pointers, which Aeneas does not read. None of it is translated, the plain code around them included. [TfCore](TfCore) defines what each called function returns, in terms of the binary fields, the key schedule and the rounds in [Faest/Spec](../Faest/Spec) and of AES, Keccak and SHAKE in [note 000014](../../../000014-standards/README.md). These models span roughly 250 lines in `Types`, `Funs`, `Field`, `Cipher` and `Matrix`, while `Basic` and `Loops` hold lemmas and `Compiled` speeds up the tests. [Note 000008](../../../000008-threshold-mpc-in-the-head/lean/ties/README.md) uses them for its signer.

## Checks

    ONLY=ties ../../check.sh full
    ONLY=ties ../../check.sh mutants

| Stage | What it does | Minutes on 8 cores |
| --- | --- | --: |
| `generated/sums` | compares the Rust sources with the sums stored at their translation | 0 |
| `generated/ties` | translates the crate again and compares | 1 |
| `build/ties` | fetches Aeneas's library and Mathlib's cache, and builds the proofs | 10 |
| `audit/ties`, `lock/ties`, `replay/ties`, `kernels/ties` | the [shared checks](../../../../tools/lean/README.md) on axioms, loops, unused declarations, statements and other kernels | 20 |
| `tests/ties` | runs the models and the translation in Lean on cases that the Rust code prints; whole signatures only for the fast sets | 15 |
| `mutants/ties` | makes 77 small wrong changes to the Rust code, one at a time; the proofs must fail on each ([record](test/plants.out)) | 40 |

The stages need Lean, Rust, and notes 000005 and 000014 beside this one. `generated/ties` and `mutants/ties` also need Charon and Aeneas. For `tests/ties` Lean's compiler compiles the models and the translation, and one function of Aeneas's library (`ListN.fromList`) is replaced at link time by a version in C ([build.sh](test/build.sh)).

## Tools

[tools/aeneas/get.sh](../../../../tools/aeneas/README.md) lays the Lean library of [Aeneas](https://github.com/AeneasVerif/aeneas) at commit `86158eb2`, edited for Lean 4.34.1. The library requires Mathlib; nothing else in this note uses it. Afterwards, `lake exe cache get` and `lake build` build the project.

`translate.sh` runs Charon (`b104e24f`) and Aeneas, both unmodified, which must be on the path; [tools/toolchain.sh](../../../000005-pq-voprf/tools/toolchain.sh) in note 000005 builds them. Charon reads a copy of the crate with overflow checks on and an empty function per module name. The script changes the output only in comments, which lose line numbers and the name of the temporary folder. Translated code uses indexing and `for` and `while` loops without early exits, and no iterator adapters.
