# Costs of the flat design

`python3 costs.py` prints `costs.out`: bytes per payment on chain, per day for relays, and for the names of nullifiers that a validator keeps, as quoted in [the flat design](../../../notes/systems/flat-design.md) and [its theorems](../../../notes/systems/flat-ledger-theorems.md). It reads the stored sizes of [the wallet proof](../flat-ledger-theorems/payment-proof/test-sizes.out), [the block proof](../../shared/keccak-block-proof/means.out) and [Tachyon's payments](../../shared/tachyon-sizes/tachyon_sizes.out).
