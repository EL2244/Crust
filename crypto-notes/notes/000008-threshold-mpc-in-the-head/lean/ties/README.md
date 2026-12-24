# The Rust code, proved equal to its model

Lean proves that the crate [mqom](../../rust/crates/mqom), as Charon and Aeneas translate it, computes the scheme `Mqom.scheme` of [Selection/Spec](../Selection/Spec/Mqom) with AES-128 and SHAKE128. This holds for both parameter sets of the crate and all keys, coins, messages and signatures, down to their bytes, and these calls return without a panic or an overflow unless the table says otherwise. For the crate [mqom-threshold](../../rust/crates/mqom-threshold), Lean proves that a signer's two rounds give the replies of the honest signer in the game of [Threshold.lean](../Selection/Spec/Threshold.lean), with SHAKE256 as the PRF, that the coordinator interpolates correctly, and that the maps on shares in the last row of the table compute what the model states. The theorems rest on Lean's three standard axioms.

In the table, a signer's *record* of a presignature holds its seed, the rule for single use, the signers and the hash states. A *ticket* is the hidden value with one signer's MAC, and the *lines* are the polynomials of degree 1 that the signer forms from the leaves.

| Statement | What the code does |
| --- | --- |
| `Generates`, `EncodesKeys` | `SecretKey::new` gives the public key of the model, and public keys are encoded and read back |
| `Signs` | `sign_with` gives the signature of the specified signer, and panics only if no counter is admissible |
| `Verifies` | `verify` gives the verdict of the model's verifier on every string of bytes |
| `SignaturesVerify` | `verify` accepts what `sign_with` returns |
| `Digests`, `Presigns`, `Finishes` | the digest of the message, Pre, and Fin on the output of Pre |
| `StoresPublic`, `EncodesPublic` | the public part of a presignature as the crate keeps it (two states of SHAKE, one sum of commitments for each tree), and its encoding |
| `ReadsPublic`, `ReadsPrefix` | stored bytes of any content are read, or refused for their length, and the calls on them return |
| `Challenges`, `Selects`, `Encodes` | the calls of round 2 and of the coordinator: the challenge from the hash states of a public part, the values that it selects from any table, and the signature from the values of an honest presignature |
| `StoresRecord`, `ReadsRecord`, `LoadsRecord`, `NeedsRecord` | a signer's record is encoded and read back; any bytes are read or refused; a record is read only from its own encoding with the right hash, and is loaded exactly from a store with the fingerprint of this key share; neither round answers without one, nor round 1 without a binding of the session to a digest in the store |
| `Consents` | round 1 gives the game's answer, from the pads and masks of the PRF, exactly if the stored rule allows the quorum and the store binds the name of the session to the digest |
| `Releases` | round 2 gives the game's answer, exactly if the MAC is right and a counter is admissible |
| `Expands`, `Allots`, `Occurs` | the rows that a signer gives the MPC are its coins in the game; the quorum that the rule `allot` derives from the name of the session has `t` signers; the premises of the rounds are met by any record that is read, names its signer and holds the hash states of a public part, for a well-formed key share and in some state of the game |
| `Deals`, `SharesKey`, `Weighs` | padded shares, key shares and their Lagrange weights follow Shamir's scheme in the model. The padded shares are those for the coins that make the first `t - 1` zero, a change that the paper argues to be safe |
| `Tickets`, `Combines` | from honest answers in any order the coordinator gets the tickets and the signature of Fin |
| `EncodesPresignature`, `ReadsPresignature` | what the coordinator stores of a presignature is encoded and read back; on any bytes and answers the coordinator returns, accepts only the answers of `t` or more different signers, as these bytes name them, and gives only signatures that verify |
| `Factors`, `Macs`, `Grows`, `Lines`, `Multiplies`, `Batches`, `Commits` | maps on shares for the key check, the MACs, the trees, the lines, the equations and the batching, for any values in batches of up to 2^16 trees, and the public keys and hashes between them |

`Consents` and `Releases` suppose that the record names the signer and holds the hash states of the session's public part, and that the coins and pair keys in the game are those of the record and the key share. No theorem shows that presigning leads there. That the maps in the last row are additive, and so apply to each of the bit matrices, or planes, that make up a share, is seen by inspection.

The statements are in [Refine/Mqom/Spec](Refine/Mqom/Spec), roughly 560 lines. [Wire.lean](Refine/Mqom/Spec/Wire.lean) puts AES and SHAKE in place of the oracles and defines the encodings. [Prf.lean](Refine/Mqom/Spec/Prf.lean) defines the PRF and the digests as an instance of the protocol, for up to 32 holders; a seed is used on one input. [Main.lean](Refine/Mqom/Main.lean) proves each statement. [Rust](Rust) contains the output of Aeneas.

## What is trusted

- **The statements**, with AES, Keccak and SHAKE as [note 000014](../../../000014-standards/README.md) transcribes them from FIPS 197 and FIPS 202. AES comes in through a short adapter in note 000006; a sponge's state comes in through the function `absorb` in note 000014's lemmas. `claims.lock` holds a hash of each statement with the definitions under it. The known answers that the crate reproduces also test AES and SHAKE128.
- **The translators and the compiler.** Charon, Aeneas and the models of Rust's library in Aeneas's Lean library give the meaning of the source. Because a loop is a least fixed point there, a call that returns a value has ended. The width of `usize` is left open between 32 and 64 bits. No theorem follows the source through rustc to the binary.
- **The models of outside calls.** The crate calls AES, Keccak, SHAKE and field operations in note 000006's core crate tf-core, which uses intrinsics. [TfCore](../../../000006-faest/lean/ties) defines what these calls return. It also models bit matrices, `ct::wipe`, `guarded_deep`, which clears registers, the stack and the padding of the result after a call on secrets, as a plain call, and `usize::trailing_zeros` of Rust's library. [FunsExternal.lean](Rust/Rounds/FunsExternal.lean) adds nine short models for mqom-threshold: two of tf-core, four of Rust's library, two of `ensure` in tf-net, and the names of the sets. `outside.txt` next to each translation lists them. The operations on sets of parties that these functions call are translated from note 000006's crate tf-threshold.
- **The store.** The statements take a store to be any four functions, and show that no answer of round 1 leaves without a binding. That a binding lasts is a property of the store, which is tested.
- **What is not translated.**
  - In mqom: `generate` and `sign`, which draw the coins, the accessors `solution` and `Equation::b`, derived traits, the wiping of values when they are dropped and the clearing of padding, which two uncalled [models](Rust/Mqom/FunsExternal.lean) treat as changing no value.
  - In mqom-threshold: three accessors and, for keys and presigning, the programs of the MPC that join the maps (the order of steps, inputs and openings, the wrappers that pass planes and select rows, the sums inside the expansion of trees, aes.rs and quadratic.rs), session.rs, the dealer `split`, the exchange of pair keys, `fresh`, which draws seeds, nonces and keys, `check_shape`, `check_channels` and `confirm`.
  - In mqom-threshold, around the rounds: `sign`, which exchanges the messages and gives the coordinator the challenge of round 2, the round wrappers, which clear the stack, supply the checksums of the source code and hold hooks for tests, the encodings of key shares, tickets and answers, `default_quorum` and the memory store.

The proofs say nothing of timing or of what stays in memory. Memory allocation is assumed to succeed.

## Checks

    ONLY='ties|sums' ../../check.sh full
    ONLY=ties ../../check.sh mutants

| Stage | What it does | Minutes |
| --- | --- | --: |
| `generated/sums` | compares the sources with the sums stored at translation | 0 |
| `generated/ties` | translates the crates again and compares | 2 |
| `build/ties` | fetches Aeneas's library and Mathlib's cache, and builds the proofs | 13 |
| `audit/ties`, `lock/ties`, `replay/ties`, `kernels/ties` | the [shared checks](../../../../tools/lean/README.md) on axioms, loops, statements and other kernels | 6 |
| `tests/ties` | runs the models and the translation (676 cases, whole signatures among them) in Lean on what the Rust code prints | 10 |
| `mutants/ties` | makes 65 small wrong changes to the Rust code, one at a time; the proofs must fail on each ([record](test/plants.out)) | 20 |

The times are for 14 cores; `JOBS` sets the number of jobs. [REQUIREMENTS.md](../../REQUIREMENTS.md) lists the tools. For `tests/ties` Lean's compiler compiles the models and the translation, and one function of Aeneas's library (`ListN.fromList`) is replaced at link time by a version in C ([build.sh](test/build.sh)).
