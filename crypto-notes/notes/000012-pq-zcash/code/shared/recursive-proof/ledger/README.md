# The test ledger

This crate implements the shielded ledger of [the design's specification](../../../../notes/systems/recursive-design-specification.md) (Appendix A, sections 0 to 18) at the test parameters, and the prover's side of [the sixteen relations](../../../../notes/recursion/self-verifying-proof-relations.md).

- `net.rs` has the parameters, the tagged hash and Merkle trees. `keys.rs` has accounts and a device in software, and `signer.rs` [the 29 kB signer](../../../../notes/signing/recursive-hash-signer.md).
- `bundle.rs` plans payments. `chain.rs` has the validator's rules on stamps, bodies and mints, with an archive of paths, lifts and epoch trees, and `wire.rs` has the byte formats. The programs in `circuits` check the proofs, and `tests/rules.rs` breaks each rule in turn.
- `witness.rs` and `cache.rs` give the values of the variables in Lean's relations. `stamp.rs` chooses the steps that pay, merge, cut, lift and make a block proof, for any prover.
- `scenario.rs` is a short history of three wallets that uses every circuit, and `fixture.rs` makes the payments that are timed. The program `witnesses` writes the witnesses of every step, for Lean's test of the relations.

It leaves out the payment protocol, so memos are random words and notes are handed over directly. The device makes the checks on the bundle and on the account's terms. It has no screen or enrollment, and signs once, with no guard against faults. A plan's random words do not depend on the request. The transparent pool is either a list of used ids, beside which a block carries the proof in place of its hash and no header is tested, or [Lean's](../../../../lean/systems/recursive-machine-checks/tools/Validator.lean). There is no network, and blocks cannot be undone. Wallets, payments and the key for idle signature checks come from fixed seeds. Nothing runs in constant time.
