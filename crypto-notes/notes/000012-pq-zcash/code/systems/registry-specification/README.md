# Prototype of the registry design

This Cargo workspace implements [the registry design](../../../notes/systems/registry-specification.md), from the signing device to a simulated network. It builds on the proof system in `shared/blake3-proof` and the signer in `signing/ladder-hypertree-signatures`, both with their feature `tower`, which selects the tweaks, fold and levels of [the tower theorem](../../../notes/recursion/tower-theorem.md).

It needs AVX-512 with carry-less multiplication. Set `RUSTFLAGS="-C target-cpu=native"`, and run the tests with `cargo test --release`. In the code, a wallet proof is a "leaf" and a signature check is a "row".

## Crates

- `auth` checks a spend's signatures under a policy tree, both inside and outside the circuit. By default it uses the 640-call set of [the ladder hypertree](../../../notes/signing/ladder-hypertree-signatures.md), whose one-time keys use a Reed–Solomon code ("coded" in the source). For comparison it also has the 849-call set without that code ("plain"), and a verifier that serves three choices of tree heights, among which a key names one.
- `payment` has the parameters and the relation of a wallet proof, and the sample payments of the benchmarks. Transactions, block rules and witnesses come from [`shared/blake3-proof`](../../shared/blake3-proof/), and notes and tiles from [`shared/signature-rows`](../../shared/signature-rows/). The shared format has an option `bus`, for [masked-sum balance](../../../notes/commitments/masked-sum-balance.md). It is off at both scales, and serves some tests of joint transactions. No rule or theorem of the specification covers it.
- `certificate` builds tiles, and makes recursive certificates that a sorted tile holds the keys of its stretch of the chain.
- `delivery` has handles, channels, logs and scanning, with ML-KEM-1024 for first contact.
- `wallet` has the stateless custody device, the host, a mempool, a miner and a simulated network.

## Programs

Run each with `cargo run --release --bin NAME -- ARGUMENTS`. `RAYON_NUM_THREADS=1` gives single-core times. Each program's output is saved under its name, with the ending `.out`. `sh run.sh` rewrites all of them and `tests.out`, in about 40 minutes. With one of `counts`, `tests`, `simulate`, `leaf`, `block` and `tile` it rewrites only that group.

| Program | What it does |
| --- | --- |
| `auth_counts` | Counts the hashes of the circuit and the device for each signature set. The last three lines are for the set that the design uses. |
| `leaf_counts` | Counts the hash calls of the twelve wallet circuits at both scales. |
| `leaf_bench S 2 2` | Times a wallet proof at full tree depths, here at scale S with two inputs and two outputs. `PLAIN=1` takes the 849-call set and `ONE=1` a single signature check. A fourth argument replaces the proof parameters, as in `run.sh`. |
| `block_bench S 128 all` | Runs every step of the tower on 128 payments: merges, the block proof, cuts, refusals and covering stamps. `one` in place of `all` registers one wallet circuit, and `THIRD=1` adds the third wrap. |
| `tile_bench` | Times tile building and tile certificates. For certificates it reports the fastest shard, merge and verification. The arguments are in the source. |
| `simulate` | Runs several short eras with real proofs. Its counts vary from run to run, since block hashes depend on the proofs. The options are in the source. |

The signer for the 849-call set takes three node secrets from each PRF call, or 79 calls for a ladder. The reference signer in `signing/ladder-hypertree-signatures` cuts them from a stream, with fewer calls. So a signing pass takes 131,000 hashes in `auth_counts.out` and 127,000 in [the reference signer's counts](../../signing/ladder-hypertree-signatures/reference/counts.out).

`python3 sizes.py` adds up the counts that follow from the formats: parts, handshakes, buckets, the stream, the limits on tile certificates, the time to build and certify an era's tile, and the cap on a padded signer's searches.

`python3 terms.py` evaluates single terms of the bounds in Sections 7 and 13 with ideal hashes, and its output is `terms.out`.

`python3 certificates.py` finds the proximity certificates and round errors of the fifteen sets of proof parameters. With `--lean` it writes [the Lean file](../../../lean/systems/registry-specification) that checks them.

`one_reading.py` needs only Python 3. It models the device's review of a payment (rules D1 to D5) twice, on a whole request and on a stream of items that are each read once, checks that the two agree, and counts the bytes that the second holds. Its hashes, KEM and seals are stand-ins of the specified lengths, and it leaves out contacts and requests without parts.

## Tests

Every check has a name. In `auth`, `certificate`, `delivery` and `wallet`, the tests switch most checks off in turn, and show that an attack on our code passes without the check and fails with it. In `payment`, `forgeries.rs` does this for the wallet relation, with invented notes, double spends, inflation and theft, and `blocks.rs` for the block rules. The tests in `tower.rs` do it for merges and stamps, compare the tweaks, the levels, the trees and the registry's digest with the specification, and find a certificate for each set of proof parameters. A few checks have no such attack, mostly range and bit checks that other checks imply.

Most wallet tests use ideal proofs and small, insecure parameters. With `REAL=1` they make real wallet proofs, and the randomized test `hostile_host` is skipped.

Tests, benchmarks and simulations take all keys from fixed seeds, and only the prover draws fresh randomness. They place their starting notes and transparent outputs directly, instead of mining coinbases. Some of those notes are in asset 7, which the specification never issues, so that the tests exercise the second coordinate of the balance rule.

## Differences from the specification

- The encodings of transactions are not byte-exact, and a stamp's bytes leave out the registry's number. A statement lists its fields in another order, and the effect commitment holds the fee cap in unary.
- $\mathrm{H2}$ and $\mathrm{G}$ are SHAKE256 with a tag in front, where the specification has cSHAKE256. A few wallet keys, such as the fillers of a policy, come from BLAKE3.
- The verifier also checks that the unused inputs of Merkle nodes are zero.
- Four more tweak families are in use: 11 for the statements of tile certificates, 12 and 13 inside the signer, and 14 for digests of circuits, which key the registry of tile certificates.
- Transparent inputs use an ideal signature, and the minimum fee also charges for transparent inputs and outputs. Outputs of a coinbase have no maturity depth, no output is spent in its own block, and every transaction expires in its block's epoch or the next.
- A block's stamps below level 10 must also be mergeable into one block proof. The fee unit is 500 at both scales.
- The device gets a request whole, as one value in memory, and the user is a function from a screen to yes or no. So its calls are atomic by construction, and rule D0's order of reading and its clause on presses are not exercised.
- The device tests rule B summed by asset, over the integers and with carries below $2^{63}$, the balance assumed by [the theorems on approvals](../../../lean/quantum-proofs/quantum-layer-ledger-bounds). Rather than apply rule D2's bound on transparent totals, it refuses a request whose values sum to $2^{62}$ or more, keeping the sums on its screen inside 64 bits.
- Private retrieval is only counted.
- The device can export the key trees from any epoch on, but the host takes them from epoch 0 and keeps them, so it has no forward secrecy.
- A host issues handles, opens channels and pays on them only if it holds a *device number*, the number below 16 that tells an account's hosts apart (Section 10 of the specification).
- On a channel whose handle is itself the shared secret (mode P in Section 10), all hosts use one sequence of counters, where the specification gives each device number a lane of its own. So only one host should pay a given handle, or tags can repeat.

The code is not constant-time.
