# table-from-keys

This crate measures the hashing cost of [a set-up fixed by the keys](../../../proofs/aggregate-precomputation.md#6-name-salt-and-table-from-the-key-list), in which the verifier expands a table of ring pairs for each new key list. It times the hash streams of such a table on eight SHA-512 lanes. For comparison it also times the complete check of [a plain list](../../aggregate/list) of signatures on vector kernels, starting from key bytes. The measurements cover three cases:

- one key per position;
- four keys per position, which needs four inner proofs;
- [the smaller table](../../../security/precomputation.md#alternatives-to-a-constant-table) of 112 positions for 832 keys.

## Running

Build with `RUSTFLAGS=-Ctarget-cpu=native` and run on one core with AVX-512:

```
cargo run --release -p table-from-keys --example demo
cargo test -p table-from-keys
```

The output cited in the note is in [runs.txt](runs.txt).

## Tests

The tests split eight streams into pairs and compare the result with the pairs drawn by [the verifier's crate](../../aggregate/verify). They also check two further properties. A different salt or different positions must give different streams. A pair must account for at least 95% of the draws its stream keeps.

## Scope

The streams are those of [unregistered keys](../../../specs/unregistered-keys.md#2-the-constant-set-up), with one SHA-512 compression per 64-byte block. A 512-bit name used in place of the salt occupies the same block. A different hash function would give a different time.

The crate runs the hashing of the table and nothing else. Several steps are left out: the work on keys and messages, the outer proof, the splitting of the streams into values and the checking of the claims on the table. Each of them adds to the measured time. As a result, the figures are a lower bound on the cost of a first check on these streams.
