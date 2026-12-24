# The Rust code in Lean

The crate's safe Rust is translated into Lean and proved to compute KeyGen, Encaps and Decaps of the draft ([C6 to C10](../SOUNDNESS.md#rust-code)). Lean's kernel checks the proofs from its three standard axioms. Verus proves the same claims on the source.

## What is proved

[Charon](https://github.com/AeneasVerif/charon) and [Aeneas](https://github.com/AeneasVerif/aeneas) write the public methods, and everything they call, as Lean functions that return a value or fail ([Gen/Funs.lean](Rust/Gen/Funs.lean)). Panics, overflows and out-of-bounds indices count as failures. The specification is the Verus transcription, printed by [verus_to_lean.py](../lean/tools/verus_to_lean.py) into [Gen/Kem.lean](Rust/Gen/Kem.lean). The few definitions of vstd, Verus's library, that it uses are printed from vstd with it. [Challenge.lean](Rust/Challenge.lean) states the claims. Decapsulation reads as follows.

```lean
def DECAPSULATE : Prop := ∀ [Unspecified] [Outside] [Contracts] key seed c, Private key seed →
  let p := params (paramSet key.alg)
  key.decapsulate c ⦃ r => OkIff (c.val.length = ct_len p)
    (fun ss => by8 (held ss) = decaps p (by8 c.val) (skOf key.key) ∧ (held ss).length = p.len_sec / 8) r ⦄
```

- `f x ⦃ r => P r ⦄` says that the call ends without failure and returns `r` with `P r`.
- The functions that reach `rng::fill` have the number of reads of the random source as a state ([`Drawing`](Rust/Spec/Outside.lean)). `(f x).run n ⦃ r m => P r m ⦄` is said of a call that starts after `n` reads and ends after `m`. The claims on key generation and encapsulation have `m = n + 1`, and their results depend on read number `n`. The translated code of the other methods, by its type, does not read.
- [`OkIff c post r`](Rust/Spec/Keys.lean) says that `r` is `Ok` exactly if `c` holds, and then with a value that meets `post`. `held` gives the bytes of a heap buffer, and `by8` and `skOf` turn bytes and a private key into byte strings of the specification.
- [`Outside`](Rust/Spec/Outside.lean) is what the translation does not know: the functions behind the 15 contracts, the variants chosen for the processor, addresses and the random source. The claims hold for every instance.
- [`Contracts`](Rust/Spec/Contracts.lean) says that the chosen variants meet their contracts, as [Gen/Verus.lean](../lean/Gen/Verus.lean) prints them. Nothing is assumed of the other variants, so the proofs show that these are never called.
- [`Private` and `Public`](Rust/Spec/Keys.lean) say that a key was returned by one of the crate's methods, under any such instance.
- `Unspecified` holds the values that Verus leaves open, such as an index out of range.

[Challenge/Join.lean](Rust/Challenge/Join.lean) joins these claims to the machine code. If each call of a routine is a run of its bytes, from a memory that holds the arguments to one that holds the results ([Calls.lean](Rust/Spec/Calls.lean), [Machine.lean](Rust/Spec/Machine.lean)), then `Contracts` holds. The [proof](Rust/Solution/Join.lean) applies the 40 `_CONTRACT` theorems of [../lean](../lean/README.md).

[Challenge/Standards.lean](Rust/Challenge/Standards.lean) states that AES-128, SHAKE128 and SHAKE256 of the specification are those of [note 000014](../../000014-standards/README.md).

## What is trusted

The labels T and C number the [trusted items](../SOUNDNESS.md#trusted-base) and the [claims](../SOUNDNESS.md#claims) of SOUNDNESS.md.

| Item | Taken on trust | Evidence |
|---|---|---|
| Charon, Aeneas, [translate.sh](tools/translate.sh) | the translation means what the Rust means; Charon reads it, and `u64::wrapping_neg` of Rust's `core`, through rustc nightly-2026-08-18, with overflow checks on; the script chooses what stays outside, renames two imports and declares `Outside` | the compiled translation gives the known answers (below); one translation for both targets, with debug assertions off and on |
| [edits.sh](tools/edits.sh) | six forms that Aeneas refused: `&'static` in signatures, a function passed as `FnOnce`, a closure with a `&mut` argument, calls that do not return, a unit constant, and joins of branches that hold ended loans; also a switch that turns off the merging of equal calls | 108 of Aeneas's own tests give the same output with and without it ([suite.sh](tools/suite.sh)); faults planted at each such place change the translation, fail the known answers and break a proof |
| [draws.py](tools/draws.py) | it changes only types, in the heads of the functions that reach `rng::fill` or take a function that does | a function that it misses does not compile; their calls are the same when Aeneas does not merge equal calls; three planted reads are refused |
| Aeneas's Lean library | integers, arrays, slices, vectors, `loop` and the triple `⦃ ⦄` | the known-answer runs; pinned and ported in [tools/aeneas](../../../tools/aeneas/) |
| [Outside.lean](Rust/Spec/Outside.lean), [Types.lean](Rust/Spec/Types.lean) | three library functions; value barriers and declassification marks are the identity; a wipe writes zeros; the guards that set processor modes and clear state change no value; feature detection, guards and the read of the random source return | the known-answer runs; T5, T7, T8 |
| effects modelled as functions | within one operation, calls with equal arguments give equal results, detection has one outcome, and what stays outside does not read the random source | detection is stored once; tests apart, `rng::fill` is called in `draw` and `SecretBytes::fill_random` alone; an operation takes the address of two buffers, which differ in length |
| destructors, allocation | not modelled: a destructor changes no value that is read later and does not read the random source, and allocation succeeds | T8 |
| [Views.lean](Rust/Spec/Views.lean), [Seq.lean](Rust/Spec/Seq.lean) | bytes, lanes and enumerations as Verus's values; `held`, the bytes of a heap buffer between its unused ends | a wrong view breaks a proof; vstd's lemmas of `empty` and `push` are [proved](Rust/Witness/Vstd.lean) |
| the printing script, verus_to_lean.py | T3 | as for the contracts |

The premise of the join, that a wrapper returns and that its call is such a run, is C11, T4 and T5.

## Tests of the statements

- [Routines exist](Rust/Witness/Contracts.lean) that satisfy all contracts, for every choice of variants, addresses and random bytes. The premise of the join [can be met](Rust/Witness/Machine.lean) on both architectures.
- [Keys of each kind exist](Rust/Witness/Keys.lean); draws are accepted and refused.
- [What a caller relies on](Rust/Witness/Client.lean) follows from the claims as hypotheses, so a weaker claim breaks a proof.
- [controls.sh](tools/controls.sh) plants 16 faults in the Rust, and each breaks a proof. A further one, a second read that Aeneas merges with the first, fails the check of the translation.
- Of 906 changes to the statements and to `Spec/`, 14 of them [written by hand](mutants.txt) for the join, 261 are ill-formed, 637 break a witness or a proof, and 8 stop Lean at a limit ([survivors.txt](survivors.txt)).
- [cosim.sh](tools/cosim.sh) compiles the translation with routines written on arrays and runs it on the [known answers](../code/tests/vectors/README.md), taking every case of frodo.txt under one selection of routines and the first case of each of the twelve sets under 12 more. All 912 comparisons agree ([tested.txt](tools/tested.txt)); `check.sh full` repeats those at n = 640. The test trusts Lean's compiler. With the claims, it also tests the printed specification, insofar as these routines satisfy the contracts; that they do is unproved.

## Layout and build

| Path | Content |
|---|---|
| [Rust/Challenge.lean](Rust/Challenge.lean), [Rust/Solution.lean](Rust/Solution.lean) | the claims and their proofs, with the join and the tie to note 000014 in the folders of these names |
| [Rust/Spec/](Rust/Spec/) | the definitions written by hand under the claims |
| [Rust/Gen/](Rust/Gen/) | the translation and the printed specification |
| [Rust/Proof/](Rust/Proof/) | `Math/` has the lemmas of the Verus proofs and `Code/` the contracts of the crate's functions, under their names in the source |
| [Rust/Witness/](Rust/Witness/) | the tests above |
| [tools/](tools/) | `tools.sh` builds the translator, `translate.sh --check` compares its output, `draws.py` marks the functions that read the random source, `suite.sh` tests the edits, `controls.sh` plants the faults |

The build includes the proofs of [../lean](../lean/README.md).

```sh
../../../tools/aeneas/get.sh && lake exe cache get && lake build
```
