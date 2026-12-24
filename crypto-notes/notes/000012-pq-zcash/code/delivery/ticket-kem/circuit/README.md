# The sender's circuit

This crate proves the relation $\mathrm{Rel}_S$ of [the ticket KEM](../../../../notes/delivery/ticket-kem.md), in its main variant, with [our proof system for BLAKE3](../../../shared/blake3-proof). It needs AVX-512 and carry-less multiplication, and is not constant-time.

    export RUSTFLAGS="-C target-cpu=native"
    cargo run --release -- test     # test.out
    cargo run --release -- sizes    # sizes.out
    RAYON_NUM_THREADS=1 cargo run --release -- time

| File | What it holds |
|-|-|
| `src/product.rs` | (S2) as bit constraints, and the order in which the hashes read its inputs |
| `src/host.rs` | The payment, which opens the payee's note. It follows the circuit of the shared crate `payment`, and has the same number of calls. The tests alter a payment in 500 ways, and both circuits fail the same checks each time |
| `src/main.rs` | The hashes of (S1) and (S3), inside and outside the circuit, and the tests |

Keyed values of $F$ are keyed BLAKE3, on inputs whose lengths separate Inj, Prg and Tag. The others are chains of compressions, each with a start key of its own. The key path, the tree path, the ticket's fingerprint, the context and all keys come from fixed seeds.

Sizes are means of 20 proofs and vary a little between runs, because a proof's length depends on its challenges. `time.out` holds the processor's name and three runs of `time` on one core. Proving includes making the witness.
