# aggregate-flat-prove

This crate is the prover for flat aggregates (Flat Moraine). Built on top of the kernels of the aggregate's provers, it implements [the specification](../../../specs/moraine-flat.md) along with [its part on the registered form](../../../specs/moraine-flat-registered.md). [The page](../../../ideas/aggregate/aggregate.md) describes the design.

The source in this folder yields a prover for every build of [the verifier](../flat-verify), namely this crate, [flat-prove-registered](../flat-prove-registered) and flat-prove-203.

## Assumptions

No trust is placed in the prover. Soundness depends on the functions that generate the verifier's tables, which are `boolean::slot_circuit`, `tables::slot_tables` and [the circuit's source](../circuits/src/boolean/slot.rs).

Of the caller's duties listed in [section 10](../../../specs/moraine-flat.md#10-what-the-caller-must-ensure), the ones that concern a prover follow.

- The caller forms each $`M'`$ with a context and checks every vote in advance, because the call fails on even one invalid vote (section 10, item 2). The [tests measure this in three forms](../../experiments/attacks-moraine/tests/callers.rs).
- When listing keys, the caller rejects both a key that is already present and an address that is already taken. If it does not, then in the forms with a digest a party holding two lines blocks every aggregate that contains both of its votes. [The measurement](../../experiments/attacks-moraine/tests/callers.rs) uses [the stored pair](../../experiments/attacks-moraine/data/callers-address.txt) of keys at one address, and [a copied key reproduces the blocking](../../experiments/attacks-moraine/tests/flat.rs). The form without a digest accepts. The caller also rejects [blank keys](../../../specs/definitions.md#blank-keys), which `Hold` and `Derive` accept (section 10, items 2 and 9).
- Because no stored form of a key table exists, the caller runs `Derive` on every start and checks the identifier it yields against the trusted one. Objects made with a stale table are [rejected by verifiers](../../experiments/attacks-moraine/tests/callers.rs).
- The caller keeps keys of the half form out of every form that evaluates SHAKE in a circuit (section 10, item 8).
- Memory grows with the number of concurrent calls, so the caller puts a limit on that number.

An object does not hide the signatures, so a signature counts as released once a prover holds it. No code runs in constant time and nothing is wiped, as every input is public. The code targets 64-bit little-endian machines with `mmap`.

## Running

    cargo run --release -p aggregate-flat-prove --example demo    # 43 of 64 signers in each form
    cargo test -p aggregate-flat-prove
    RUSTFLAGS='-C target-cpu=native' cargo bench -p aggregate-flat-prove --bench rows
    cargo run --release -p aggregate-flat-prove --example tables -- aggregate/flat-verify/tables
    FLAT_OBJECTS=/tmp RUSTFLAGS='-C target-cpu=native' cargo test --release -p aggregate-flat-prove --test circuit -- --ignored each_class
    WRITE_VECTORS=1 cargo test -p aggregate-flat-prove --test vectors -- --include-ignored

In order, the commands run the demo, the tests and the benchmarks, regenerate the slot circuit's tables, write one object of every class of the build into the named folder, and regenerate the objects and rows published by this build's verifier.

The tables are common to all builds. A change to them also alters the other builds' vectors and the digests pinned by the verifier. Those digests are pinned in flat-verify's `src/ext.rs` and `tests/tables.rs` and in section 11 of the specification, and are edited by hand before the last command runs. Until `src/ext.rs` holds the new values, the verifier will not build.

If the flag is left out, the kernels are emulated and produce the same bytes, only many times more slowly.

## Map of the code

| Step | Function |
|-|-|
| Aggregate (section 3) | `Prover::aggregate`, `registered::Prover::aggregate` |
| Slots and the digest (4) | `boolean::Slot::witness`, `primes::half_planes`, `primes::digest` |
| Steps 2 to 5 | `primes::prove` |
| Steps 6 to 9 | `link::prove` |
| Step 10, the Boolean half | `boolean::Slot::prove` |
| The opening (6, 7) | `opening`, `held::level1` |
| Registered form: steps 2 to 8; 9 to 12; 13 | `registered::rounds`; `registered::{link, powers}`; `boolean::Slot::prove_registered`, `registered::opening` |
| Round errors (9) | `ledger` |
| The slot circuit; the tables T and Kc | `boolean::slot_circuit`; `tables::slot_tables` |

## Verification

The prover is not proved correct. Every object that `aggregate` returns has already been accepted by the verifier, in the registered form under the key table's own identifier.

Tests skip this check by calling `attempt`, which makes one object and leaves it unverified. Through it, [the tests](tests/circuit.rs) show that the verifier rejects an object with 56 hints and one with a false challenge, and that for each of them it accepts an object that differs in nothing else. A test of [the reference verifier](../reference) finds that, once [the 512 entries of T that the whole form moves](../reference/tests/flat_tables.rs) (section 4) are moved back, the tables equal those of the two-layer inner proof.

## Limitations

- One prover has to collect all the signatures, and objects cannot be merged.
- A program that links this crate has the verifier's features `threads` and `vector` turned on throughout, and no theorem covers them. Within the crate, unsafe code loads, stores and casts vectors in link.rs, link/table/sides.rs, registered/link.rs, primes/f8.rs and primes/lanes.rs.
- Panics that unwind, a refused mapping of a `Buf` among them, are returned as `Error::Panic`. A refused `Vec` or `Box` allocation, an out-of-memory kill or a stack overflow terminates the process. Worker threads need 512 kB of stack.
- Verify is not what the half form states: the half form's acceptance does not establish that a signature exists (section 3).
- The limits are 1,024 held or 16,384 registered keys in a list, and 207 bytes in a registered $`M'`$. For SampleInBall the circuit reads 264 bytes at most, or 136 for a long registered message.
- The registered form is memory-hungry from 4,097 keys on. Measured as the benchmark rows measure it (after five objects, while five signed lists are held) and on eight threads, it needs 14.4 GB at category 1 and 15.0 GB at category 3 for 10,923 signers of 16,128, and 16.3 and 17.8 GB for 16,384 signers ([runs](../flat-prove-registered/runs/memory.txt), [runs of flat-prove-203](../flat-prove-203/runs/memory.txt), [the counter](examples/support/memory.rs)).
- For 43 signers, the whole forms at category 1 are clearly shorter than the signatures, and the other forms are not.
- The tests produce proofs for classes of up to $`2^8`$ slots and for one of $`2^{10}`$, and classes above $`2^6`$ are skipped without AVX-512. Run on eight threads, the ignored test `each_class_has_an_object` fills each class of its build using [1.3 GB in this crate, 16.0 GB in flat-prove-registered and 17.2 GB in flat-prove-203](runs/classes.txt).
- The ledger counts round errors at category 3 and in the registered form. [A script in calc](../../calc/aggregate/flat-small.py) counts those of the whole forms at category 1, by the method of [the proof](../../../proofs/aggregate-rounds.md), and [a test of the verifier](../flat-verify/tests/pins.rs) checks its levels against the pinned values.

## See also

[agg-flat-digest rows](../../../benchmarks/designs/agg-flat-digest.md), [moraine-flat rows](../../../benchmarks/designs/moraine-flat.md).
