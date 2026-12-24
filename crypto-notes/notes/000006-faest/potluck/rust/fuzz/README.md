# Fuzz targets

These targets feed inputs chosen by libFuzzer to the parsers, the verifier, the unsafe kernels and the protocols, under AddressSanitizer and with overflow checks. An input is read as a list of choices and of edits to valid messages ([src/input.rs](src/input.rs)), which lets the empty input run a target honestly without seed files. For an object ending in a checksum, the input can also request a repaired checksum.

| Target | Input | What must hold |
| --- | --- | --- |
| `verify` | Edited keys, messages and signatures | Only the original verifies, what parses is canonical, and for v3 the reference code gives the same verdict |
| `signer` | Signatures with consistent hashes that break at most one rule | Where the rule decides the verdict, the verdict follows from it, and for v3 it is that of the reference code |
| `key_share` | Edited key files | A damaged file is refused, and what parses is canonical and fits a group |
| `rounds` | Edited presignatures, shares, tickets and records | A signer answers only for its first message and its own ticket, and the coordinator outputs only the honest signature |
| `store` | Calls, restarts and damage to the file | The store follows a map, damage neither changes nor frees a record, and damaged slots are erased |
| `service` | Edited calls to a party's server, without presigning | The answers follow the rule against reuse, and what parses is canonical |
| `config` | Edited configuration files and values | What is accepted is consistent |
| `channel` | Edited handshakes, from either side, and records over TCP | A connection or a message is accepted exactly if it is authentic, and an error is final |
| `primitives` | Inputs of AES, SHAKE, AES-GCM, ML-KEM and GF(2^128) | The results equal those of the RustCrypto crates, and for the field those of its definition |
| `bits` | Shapes of bit matrices, and calls of the allocator | The results equal those of bit-by-bit definitions, and blocks are aligned, disjoint and zeroed |
| `mpc` | Short programs on both backends, with corrupt parties | Honest parties open only right values, send nothing after an error and, if checks wait for the opening and only gates were changed, either all finish or send no share of an output after the last change |
| `keygen` | Key generation, import and confirmation, with corrupt parties | Honest parties that finish hold one sharing of the public key's secret with a valid tag, and a confirmation means that all of them have finished |
| `reshare` | The three steps of resharing, with corrupt old and new holders | The same, and the one-way function is opened only on the right key |
| `presign` | Presigning and v3 signing, with corrupt parties | Nothing is opened after a failed test of the tag, a party that aborts stores nothing, and a threshold of honest parties that finish can sign |

    FAEST_LIBRARY=path/to/faest-ref/build/libfaest.so ./run.sh 900     # all targets, for 900 seconds
    FAEST_LIBRARY=path/to/faest-ref/build/libfaest.so ./planted.sh     # the faults of planted.txt must be found

The last four targets run all parties as threads ([src/cheaters.rs](src/cheaters.rs)), and for their sake all targets are built with the hooks of `tf_net::cheat`. The input names the corrupt parties and up to four deviations. A deviation edits, replaces, omits or repeats some messages of one length in a row, changes a value at a `cheat::point`, or makes the party leave. Replacements come from what that party has seen in this run or in an earlier honest one. Corrupt parties ignore their failed checks, and a panic in one of them counts as leaving. A run in which nothing was changed must succeed. In the last three targets, honest parties must not open different values; if only products were changed and a party aborts, nothing may be opened after the last change. Since the parties draw fresh randomness in every run, an input fixes the attack but not the keys and challenges. `keygen` uses EM-128f and 128f; `reshare` and `presign` use EM-128f, with batches of one. The MPC runs among three to five parties, in `mpc` up to seven.

[tests/miri.rs](tests/miri.rs) runs `primitives`, `bits` and a handful of further steps on small inputs for [tools/miri.py](../tools/miri.py). The records are [results/fuzz.md](../results/fuzz.md) and [results/miri.txt](../results/miri.txt).
