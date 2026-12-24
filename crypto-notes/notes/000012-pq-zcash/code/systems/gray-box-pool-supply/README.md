# Code for the gray-box pool

This folder sizes and prototypes [the gray-box pool](../../../notes/systems/gray-box-pool-supply.md), a shielded pool whose supply does not depend on the cipher in its circuit.

## Sizes

Running `python3 parameters.py` produces, for both profiles, the bounds stated in the opening of the page, along with the parameters, error terms, byte counts and figures at scale from its Sections H and I. The results are in `parameters.out`. The table of bytes per payment has a line for every profile, table size, batch size and domain size. Column `clear` covers the clear form, while `Johnson` and `unique` cover the compressed form at the Johnson radius and at the unique-decoding radius respectively.

The compressed sizes are estimates, from a byte model of the prototype. `python3 prototype_bytes.py` evaluates that model at the prototype's own parameters, and its output is `prototype_bytes.out`.

## Prototype

`prototype/` is a Rust prototype with AES-256 in the circuit and BLAKE3 outside it. It has the syntax check, the batch session with its folds and grinding, the compressed proof, the table sketches, and a ledger that verifies postings from their bytes. It can add a proof by a signing device, in the AES-128 variant of [hidden-key authorization](../../../notes/signing/hidden-key-authorization.md). It is a variant of the design, and Section I of the page lists the differences.

    cargo run --release     # the tests; output in tests.out
    sh bench.sh             # bytes in sizes.out, CPU times in bench_times.out

For the benchmark, the table holds $2^{26}$ records and the domain $2^{15}$ points, with 26 grinding bits and batch sizes of 1, 64, 256 and 1,024. The benchmark covers the query counts for the Johnson radius and for unique decoding (`UNIQUE=1`), as well as the device's proof (`DEV=1`). On four cores it finishes in around 2.5 minutes and uses 4 GB of memory.

Tests with a bracketed suffix in the name, such as `[Nf]`, run an attack on the pool twice. The attack has to fail while the named defense is enabled and succeed when that defense is disabled. The program exits with status 1 if a test fails. The enum `Defense` in `src/relation.rs` lists these switches, apart from `[checker]`, `[R=0]` and `[mode column]`, which skip the syntax check or set all or one column of the matrix to zero.

| File | Contents |
|-|-|
| `field.rs` | The tower of fields, and additive FFTs |
| `oracle.rs` | Hashing, transcripts, grinding and Merkle trees |
| `program.rs` | Programs, the syntax check, the emitter, the AES program, addresses and note commitments |
| `relation.rs` | Parameters, challenges, the fixed code, the table and the sketch |
| `host.rs` | The wallet's side of a session, and the device's rules |
| `aggregator.rs` | The aggregator's side of a session, and the prover of the argument $\Sigma$ |
| `validator.rs` | Verification from bytes, and the ledger |
| `authority.rs` | The device's proof |
| `tests.rs`, `main.rs` | The tests, and the benchmark |

The prototype needs AVX-512 with GFNI, VPCLMULQDQ and VBMI2, the crates `rayon` and `blake3`, and `../../shared/blake3-lanes/compress.rs`. It is not constant-time. It covers profile P1, programs made from one row template, tables of up to $2^{27}$ records and a window of three blocks. Its seeds are 64-bit test values, the keys of the sketches are constants, all other randomness comes from a counter (`rng` in `main.rs`), and signatures on transparent inputs are idealized. The table starts out filled with synthetic records, drawn from a buffer of at most $2^{22}$.

Identifiers and test names use *row* of the table for a record, *coin* for a challenge, *register* for a record challenge, *anchor* for a prefix, and *host* or *client* for the wallet that proves. An *edge* carries value between two slots of a *bundle*.
