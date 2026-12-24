# The unmasked seal

The seal of Appendix B of [the page on the block proof](../../../../notes/short-proofs/short-tower-block.md) in its simplest form: [the batch proof](../../../shared/wallet-proof/batch) under the block proof's oracle, with no mask and no anchor lookup.

`seal.cc` writes the formats, for 128 to 1,024 groups, and proves. Its salt is a number on the command line, so its seals can be reproduced, and spare slots repeat the last group. `run.sh FILES RECORDS VERIFY TEST` adds the formats to the circuit files, proves seals over four-action groups, and runs [Lean's compiled check](../../../systems/proof-tower-machine-checks/Verify.lean) on honest, false and altered seals, and [its test](../../../systems/proof-tower-machine-checks/Test.lean) on the formats. Its output is `run.out`, and `times.sh` writes the times on one core to `times.out`.
