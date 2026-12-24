# aggregate-registry

This crate computes the commitment to a shard of a key list in the same way that registration does in two-layer Moraine ([Register](../../../specs/moraine-two-layer.md)). Each offset holds rows from its key and from its matrix. After Reed-Solomon encoding over two primes, the columns are committed in a Merkle tree with $`2^{22}`$ leaves.

## Preconditions

`commitment` refuses a key of its shard whose matrix is short (step 5), naming its offset in the shard, and computes `com_sh` in step 7 of [Register](../../../specs/moraine-two-layer.md). Before calling it, the caller must have carried out steps 1 to 4 and 6 on the complete list, as `register` in aggregate-verify does. In other words, it must have:

- refused an empty list, a list of more than 16,128 keys, duplicate keys, a zero weight or a total of $`2^{64}`$ or more, and duplicate addresses;
- partitioned the list into shards of 1 to 256, 1,024 or 4,032 keys;
- drawn or hashed the salt, and set the five least significant bits of its word 5 to zero.

Calls to `hash` may pass only tags and domains that appear in [the table of the specification](../../../specs/moraine-two-layer.md#3-hash-functions), and only inputs shorter than $`2^{24}`$ words. The theorem on `hash` takes a tag below $`2^{16}`$ and a domain below $`2^{24}`$. These bounds are not checked inside `hash`, and past them two uses can share an initial state.

## Tests

The tests are in [src/tests.rs](src/tests.rs); the two on large shards run with the second command.

    cargo test -p aggregate-registry
    cargo test -p aggregate-registry -- --ignored
    cargo run --release -p aggregate-registry --example shard -- runs=5 times

## Correspondence with the specification

| Specification | Function |
|-|-|
| The inner hash ([proof system](../../../specs/aggregate-proof-system.md), section 2) | `hash` |
| The key table and its tree ([inner proof](../../../specs/aggregate-inner-proof.md), section 3) | `commitment` |

## Verification

The translated code refines the [model](../../../lean/Aggregate/Circuit/Statement/Fidelity/Instance.lean). The theorems are stated in [lean/ties/Refine/Registry](../../../lean/ties/Refine/Registry/Statement.lean). Alongside refinement, each one proves that its call returns without panicking.

| Rust item | Lean theorem | What it refines |
|-|-|-|
| `hash` | `refines` (Hashes) | the hash that the circuits evaluate, at each domain but the message digest (0x29), which has another framing that this crate does not offer |
| `commitment` | `refines` (Commits, Refuses) | the descriptor of a shard, for any function in the place of SHA-512 |

The proofs take as given SHA-512, the compiler, the translators and their models of the standard library, and the stack and heap sizes. `python3 tools/mutants.py aggregate-registry Refine.Registry.Main --auto 30` makes [30 seeded one-line changes](../../tools/mutant-lists.tsv). The proofs fail on 28 of them, and [the other two](../../tools/mutants-survived.tsv) keep all values.

## Limitations

What is implemented is the basic, single-threaded form. A full shard needs 57 s and 52 MB at $`2^8`$ offsets, 95 s and 0.14 GB at $`2^{10}`$ offsets, and 240 s and 0.49 GB at $`2^{12}`$ offsets, on one core of a Xeon 8488C. These numbers were measured in [the runs](runs/shard.txt) of [examples/shard.rs](examples/shard.rs) with 256, 1,024 and 4,032 keys.

The crate refuses keys whose ExpandA passes the bound of `mldsa`. For a given entry this happens with probability below $`2^{-256}`$. The specification lets Register refuse such a key as Short.

All inputs are public, so the calls are not constant-time.

## See also

- [Page](../../../ideas/aggregate/moraine-two-layer.md)
- [Translation](../../../lean/ties/Rust/Registry)
