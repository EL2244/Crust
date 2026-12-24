# Code for key shifts under the standard ML-DSA verifier

The programs in this folder belong to [Unlinkable keys that the standard ML-DSA verifier accepts](../../../notes/keys/stock-verifier-key-shift.md). Sets 87 and 65 instantiate that scheme with the parameters of ML-DSA-87 and ML-DSA-65. The code does not run in constant time, and its tests derive keys, shifts and salts from fixed seeds. The stored timings are medians measured on a single core of a Xeon 8375C.

## The reference implementation

`reference/` has the device, the host and the spend relation, in Rust. Its signatures are checked with two unmodified ML-DSA verifiers, from the crates `fips204` and `ml-dsa`.

    cargo run --release -- test 20000     # test.out
    cargo run --release -- time 1000      # time.out
    cargo run --release -- rounding 1000  # rounding.out

The `time` command reports microseconds for one try of Rand, for Shift including the check on the reply, and for each verifier. The `rounding` command verifies signatures from the `fips204` signer using our rounding functions. It also prints a checksum of those functions over all residues, and [the Lean definitions](../../../lean/keys/stock-verifier-key-shift/) reproduce that checksum. `vectors N` and `matrix SET BYTES` print the inputs to the device test.

Each line marked *control* removes one rule of our scheme, to demonstrate the purpose of that rule. A *row* is one shifted key with its signature, `au` is the list of rows published by an action, and "stock" means standard.

| Line of `test.out` | What it tests |
| --- | --- |
| `one row` | Honest actions verify. It also counts redraws, trials and tries. |
| `list form` | A variant for shared accounts. Each action has `T` independent rows, and `th` of them must come from distinct keys in a list of `u`. |
| `host` | After a refused, lost or garbled reply, the host still publishes the same rows. |
| `two widths`, `other ver` | Signers that differ in mask width, version or key never share a mask. Two replies that share one are *aligned*. |
| `two matrices` | One secret exported under two matrices gives up `s1` by linear algebra, so our key derivation covers the matrix. ML-DSA's own key generation derives matrix and secret from one seed, and never reuses a secret in this way. |
| `In` | The host's derived randomness covers which signers take part, and their versions. Otherwise one shift can be applied to two keys, which shows their difference, or one shifted key can be used twice. |
| `negatives` | Altered requests, replies and witnesses are refused. |
| `one check broken at a time` | Each input fails one check of the device, the host, the list rule or the validator, and passes the others. |
| `flipped salt bit` | A request corrupted in transit can lead to two signatures under one shifted key, unless the reply echoes the request. |

## The device

`device/` is a signer in C for a device with little memory. `bash run.sh` builds it on an ordinary computer in five configurations for each set, and compares its replies and exported keys with those of the reference implementation, byte for byte. The output is stored in `run.out`, and the top of `signer.c` explains the options. `python3 emulate.py` builds the signer for [the Cortex-M4 emulator](../../shared/cortex-emulator) (`m4.c`, `arith_m4.h`), compares its replies with the reference, and prints cycles and memory (`emulate.out`). `python3 emulate.py flips` flips single bits (`flips.out`). The reductions and the NTT are those of [the device kit](../../shared/device-kit).

## The circuit

`circuit/` proves the spend relation of set 87, the hash of the key, the digest of the shifted key and the note tag in [the BLAKE3 proof system](../../shared/blake3-proof), once with the adders of [signature-rows](../../shared/signature-rows) and once on the product lane. The rest of the payment is represented by a hash chain. AVX-512 and carry-less multiplication are required.

    export RUSTFLAGS='-C target-cpu=native'
    cargo run --release -- test     # test.out
    cargo run --release -- time 21  # time.out, with RAYON_NUM_THREADS=1

The test prints the sizes, makes and verifies one proof of each kind, and tries witnesses that violate a range or the equation, on the rows and in whole proofs. Its hashes are BLAKE3 chains over bit planes, of the transform of `t` and of `t1`.

## The bounds

`bounds/bounds.py` evaluates Theorem 5 and the linking bound for both sets, together with the rates of the two loops and the reprogramming term of the forgery bound. It depends on `numpy` and `mpmath`, and reports each bound as a base-2 logarithm. `bounds/costs.py` works out the sizes, the entropy and redraw-rate estimates, and the query counts at which the terms of the bounds reach 1, with and without the reductions' time. Both scripts finish in a few seconds, and the output of each is kept alongside it.

## How the reference differs from Section G

- Its tests check the spend relation on the witness in the clear, without a proof, and its messages carry no note tag.
- The host derives its randomness for each action, from the exported host secret and a random string. Proposition 7 derives it for a whole transaction. The echo is computed only inside its test.
- The hash `ak` also covers a salt that is exported with the key, and the message also covers a digest of the shifted key.
- Within one approval, the device refuses a repeated request, and answers at most four requests for an action.
- The validator additionally checks the range of `t1` and the cap on the response.
- cSHAKE256, with a distinct tag for each use, serves as every hash outside FIPS 204. The exceptions are the seed and the checksum of the matrix, which use SHAKE.
