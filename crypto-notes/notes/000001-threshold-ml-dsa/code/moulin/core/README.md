# moulin-core

This crate implements the signing layer shared by all forms of Moulin. Inside are the distributions of the nonce, the noise and the mask, the scalar rejection test, the lift from shares mod $`P`$ to shares mod $`q`$, and the choice of offset and challenge. It also holds the fields, hashes and samplers that these use. There is no protocol here. The neighbouring crates add preprocessing and rounds. It is specified in [moulin-signing.md](../../../specs/moulin-signing.md).

Keccak, a sampler and FIPS 204 arithmetic are implemented here, independently of the versions in `common/`. The crate needs cSHAKE, KMAC, four parallel streams, Gaussians of up to 62 bits, and signatures computed from a given response. The tests compare SHA3-512, SHAKE and signatures with published crates, and cSHAKE and KMAC with `common/mldsa`. The Gaussians are checked both against their definition and against a second program.

## Requirements on the caller

The crate itself introduces no assumptions. A caller gives each stream to one draw only, and passes labels that start with the name of a family, for example u or m. Several crates and designs share a family, so their other inputs must keep them apart.

## Running

    cargo run --release -p moulin-core --example demo    # signs with all values in the clear
    cargo test -p moulin-core
    python3 vectors/make.py | diff - vectors/pick.txt   # a second program, with numpy, from this folder
    bash check.sh reference moulin-core-pins             # the figures in tests named "of another program", by ../unaided/reference/pins.py, from the workspace's folder
    bash ct.sh moulin-core                               # branches and indexes on secrets, from the workspace's folder

## Layout

| Step | Code |
|-|-|
| Parameter sets, key test caps, window | `params` |
| Nonce, noise $`E`$, mask $`r`$ and its cells | `dist`, `hadamard::on_blocks` |
| Signs from opened squares | `Fp::inverse_roots` |
| Products of polynomials mod $`P`$ | `ntt` |
| The opened value $`v`$, and the cells that it admits | `statistic::factors_on`, `statistic::admitted` |
| Lift to mod $`q`$ with a dither, rounding of $`\mathbf{w}`$ | `lift::round_to_q`, `gauss::sample`, `lift::phase` |
| Offset, filter and challenge | `pick::pick` |
| Hints, encoding and verification | `fips::PublicKey::signature` |
| Extension fields, Shamir sharing, bytes, hashes | `field`, `shamir`, `pack`, `hash` |
| The whole layer in the clear, and a log of hash calls for tests (feature `testing`) | `clear`, `hash::watch` |

## Verification in Lean

The crate is translated into Lean as far down as Keccak-p. The theorem `Refine.MoulinCore.refines` proves the claims in [Statement.lean](../../../lean/ties/Refine/MoulinCore/Statement.lean). For some of these claims, namely those about `signature` and `verifies`, `met` exhibits values that satisfy their premises when the hash functions are constant and the key is zero.

| Rust items | Field | What they refine |
|-|-|-|
| the sponge, `hash`, `g`, `prf`, `shake`, four lanes | hashes | SHA3-512, cSHAKE256, KMACXOF256 and SHAKE on the Keccak-p of the Lean model of FIPS 204 |
| `Fp`, `Fq`, `F4`, `F8`, `ntt`, `hadamard`, `lift` | fields | arithmetic mod $`P`$ and mod $`q`$, the transform, the matrix, rounding and phases |
| `encode`, `spans`, `pack` | codes | the encodings, read back exactly, with the tests of form |
| `shamir` | sharing | Lagrange weights, the test of fit, opening and symbols, in any prime field |
| `Stream`, `draws_into`, `gauss` | streams | bytes, uniform draws and Gaussian draws, for any five hash functions |
| `fips` | fips | ExpandA, SampleInBall on the first 256 bytes of its stream, hints, encoding and verification of ML-DSA-65 |
| `params`, `dist`, `statistic`, `pick` | signing | each number of the six sets, the constants, the opened value, and the choice of offset |
| `F3`, words as bits, single draws, draw keys | further | their definitions |
| none | joined | the verifier, the choice of offset, the statistic, the draws, the encoding and the packing are those of the security games, under stated caps; it does not cover hints, ExpandA and transforms on their own, sharing, sums with weights or rounding |
| none | the theorem `encodes` | the encoding of signatures in the refinement proof is sigEncode of FIPS 204 |
| `PublicKey::signature`, `PublicKey::verifies` | the theorem `onBytes` | they meet Verify_internal of FIPS 204 on the key's bytes and a formatted message, whenever ExpandA needs at most 1,344 bytes of each stream and SampleInBall at most 256 |
| packing, `sample`, `Fit::open`, `Four::join`, `ntt` | secrets | a panic on values, rows or streams that do not fit |

The proofs are tested with the one-line mutations in mutants.tsv. The mutations marked kill break the proofs, and the harmless ones leave them passing. A proof that breaks does not necessarily mean that a statement is false. The 22 mutations in `tests/mutants.tsv` are a separate check. Each removes a wipe, changes the score, weakens a comparison of bytes or loses the first misfit, and makes at least one test fail.

The trusted base of the proofs is the compiler, Charon, Aeneas and their models of the standard library. The proofs are silent on allocation, timing and wiping.

With the flag `lean`, the translation makes three changes:

- each of four public tables is read as a call to the function that computes it, not as a lazy cell;
- the clearing of the stack and the wipe of a growing list in `pack` are omitted;
- the marks for `ct.sh` are removed.

The vectors pass with and without this flag.

The call that reserves space in a secret vector is represented by a model. Proofs about callers of the sponge use a model of the sponge, which is linked to the translated Keccak call by call. The use of this model inside other calls is trusted, since the types `Sponge` and `Four` are opaque there. The claims include ExpandA in the case where 1,344 bytes hold 256 values, and the narrowed dithers for the small set.

The claims state no bound. Of the calls of `fips`, the claims link only `signature` and `verifies` to FIPS 204 on bytes. For `hash_long` and for the wide and narrow sets, the only values the claims fix are the code's.

`Secret::extend` and `collect` have no translation. The claims do not extend to:

- the position of the first misfit that `Fit::read` returns;
- `Clone`, `PartialEq` and `Default` beyond the laws of `Fp`, `Fq`, `F4` and `F8`;
- `Extended`;
- `F3` as an `Element`;
- `Fp::residue`;
- some other public calls considered individually, including `Fp::reduce_wide`, `Fp::inverse_root`, `F3::at`, `statistic::ends`, `hadamard::mix` and the steps of `pick`;
- four constants;
- when `write_wide` and `gauss::stream` stop.

## Constant time and sampling limits

`ct.sh` runs `examples/ct.rs` for x86-64 and x86-64-v3 and finds no branch, index or division that depends on a secret. The example makes most of the calls that a party makes on secrets. `ct.sh` also finds none at the optimisation levels 0, 1, 2, s and z, with the flag in `.cargo/config.toml` or without it (`CARGO_PROFILE_RELEASE_OPT_LEVEL=z CT_FLAGS=`). Level z is where a selection written as arithmetic can be compiled into a conditional move from memory, which the Valgrind of the shared tools reports. The example regards as public the outcomes of tests and which candidates a draw rejects. Which candidates are rejected tells an observer nothing about the values kept. In `pick`, only `scores` may be called on a secret, and the caller gives the other calls public values only. The same duty holds for `small`, `from_i64`, the roots and the exponent of `pow` in `field`, and for `encode_owned`, `hash_owned` and `hash_long`.

Functions used on both public and secret values return plain vectors. A caller working on secrets wraps the returned vectors in `Secret`. Wiping is a best effort: `Secret` overwrites its value when dropped, `secret::clearing` overwrites the stack, and registers are not reached.

Rejection sampling breaks off at the caps that the specifications permit, which a uniform stream hits with probability under $`2^{-300}`$ (SampleInBall in [loop_bounds.py](../../calc/common/loop_bounds.py), the remaining draws in [proof_bounds.py](../../calc/moulin/proof_bounds.py)). On reaching its cap, `draws_into` takes the values not yet drawn as 0, so it adds nothing at their places, and `Stream::draw` returns the modulus, which the caller must refuse or read as 0. ExpandA's draws (`Stream::value`) carry no cap, matching FIPS 204. The module `clear` uses a weak generator and is not constant-time.

## See also

[Page](../../../ideas/test-hidden/one-scalar-test.md), [Lean model](../../../lean/Moulin), [translation](../../../lean/ties/Rust/MoulinCore).
