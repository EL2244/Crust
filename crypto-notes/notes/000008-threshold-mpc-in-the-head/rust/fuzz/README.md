# Fuzz targets

These targets pass inputs chosen by libFuzzer to the parsers, the verifier and the protocols, under AddressSanitizer and with overflow checks. They follow the structure of [those of note 000006](../../../000006-faest/potluck/rust/fuzz/README.md), which also cover the MPC, the channels, the primitives and the bit matrices that this code uses, and explain how the input steers corrupt parties. A *ticket* is what a signer is shown in round 2, the hidden value and its MAC. The *tag* is the value shared with the key that the key check tests, and by a *confirmation* a party tells the others that it has saved its share.

| Target | Input | What must hold |
| --- | --- | --- |
| `verify` | Edited keys, messages and signatures | Only the original verifies, and the reference code gives the same verdict |
| `signer` | Signatures with consistent hashes that break at most one rule | The verdict is that of the reference code and, where the rule decides it, follows from the rule |
| `key_share` | Edited key files | A damaged file is refused, and what parses is canonical and fits a group |
| `rounds` | Edited presignatures, shares, tickets and records | A signer answers only for an allowed quorum, its first message and its own ticket, and the coordinator outputs only the honest signature |
| `store` | Calls, restarts and damage to the file | The store follows a map, damage neither changes nor frees a record, and damaged slots are erased |
| `config` | Edited configuration files, key files and names | What is accepted is consistent, and a key loads only with its list of members |
| `keygen` | Key generation and confirmation, with corrupt parties | Honest parties that finish hold one sharing of the public key's solution with a valid tag, and a confirmation means that all of them have finished |
| `presign` | Presigning, with corrupt parties | Nothing is opened after a failed test of the tag, a party that aborts stores nothing, and `t` honest parties that finish can sign |

    for set in fast short; do sh ../../code/reference/build_mqom.sh MQOM_TREE mqom-gf16-$set-ct DIR/mqom-gf16-$set-ct.so; done
    MQOM_LIBRARIES=DIR ./run.sh 900                                                 # all targets, for 900 seconds
    MQOM_LIBRARIES=DIR ../../../000006-faest/potluck/rust/fuzz/planted.sh .           # the faults of planted.txt must be found
    (cd .. && python3 ../../000006-faest/potluck/rust/tools/miri.py .)                # tests/miri.rs and the field tests under Miri

The targets link the fuzz crate of note 000006 and with it the RustCrypto crates `aes`, `aes-gcm` and `ml-kem`, which that crate compares against. `MQOM_TREE` is the source tree of the [reference code](../../vectors/README.md), and `DIR` any folder for the libraries built from it. `keygen` uses both sets. `presign` uses the fast set with batch size one, under the rule `external` for [single use](../README.md#single-use). The records are [results/fuzz.md](../results/fuzz.md) and [results/miri.txt](../results/miri.txt).
