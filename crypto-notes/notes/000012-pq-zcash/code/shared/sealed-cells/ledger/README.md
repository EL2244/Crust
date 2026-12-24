# A ledger, a wallet and a device model

This crate runs the rules of [the sealed-cell design](../../../../notes/systems/sealed-cell-design.md), and of [the standard-parts design](../../../../notes/systems/standard-parts-design.md) as a second rule set. The folders `ledger` of the two designs under `code/systems` hold its run scripts and outputs.

| Files | Contents |
|-|-|
| `tx`, `block`, `tree`, `chain`, `rules` | Bytes and identifiers, the note tree, rules C0 to C5, pruned validation, undoing blocks, range seals, branches |
| `account`, `notes`, `scan` | Keys, addresses, notes on the wire, the four trials |
| `host`, `log`, `link` | Build, rules W1 to W3, Release, joint transactions, disclosures, the link between members |
| `device`, `request`, `scheme` | APPROVE on a stream, ATTEST, ENROL, SHOW and EXPORT, and the two signatures |
| `mempool` | Rules R1 to R4 and R7, with all stages of an offer at once |
| `proofs`, `backend`, `one_layer`, `setups` | Real proofs, towers and seals, or relations that run directly |
| `start`, `release/` | The tests of start-up, and the values that they compare with |
| `world`, `flows`, `attack`, `fuzz` | A test network, honest histories, attacks and random histories |

A configuration on real proofs starts only if the tests of start-up pass, in 1 to 3 s. They compare `reg`, one key digest and the format head with stored values, test keys, shapes, tables and programs, and run stored proofs that must be accepted or refused. After a change of circuits, `cargo run --release --bin release release` in this folder rewrites the stored values. The hash-based flat variant has no stored proofs.

Every check has a name, and a test can delete it. Headers, transparent items and the roots of identifiers are the stubs of A.11, and transparent signatures are ideal. There is no proof of work, fork choice, network or disk. The wallet reads whole bodies and waits no delays. The device has no dwell times, deadlines or known-answer tests, and it measures the program's file.
