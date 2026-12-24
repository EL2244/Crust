# Sizes, algebra and runs of the 22 kB proof

These scripts go with [Shortening a device's proof from 30 kB to 22 kB](../../../notes/signing/shorter-device-replies.md). The output of each is stored beside it in a `.out` file. The first two need only Python 3, and `ledger.py` also needs numpy. The proof itself is implemented in [logged-device-reply](../logged-device-reply).

- `sizes.py` produces the page's table of bytes, hash calls and round errors, along with the co-path lengths. It also reports the entropy of the two counts that the device's running time depends on.
- `dial_algebra.py` tests the sum of quotients over the real fields, on circuits of a dozen S-boxes or fewer with random wiring. It checks that honest views pass, that a false gate or a false claim fails, and that the pads and masks have the rank that hiding needs. Its controls lose rank as they should: they drop a mask, or use points that the protocol's condition on traces excludes. It does no hashing.
- `ledger.py` tallies Lemma 3's additions to a merge proof and evaluates [the ledger's bounds](../../systems/logged-ledger-theorems-stages/bits) under each of the two approval proofs.
- `run_chain.sh` invokes `in_chain.py`, which makes a payment on [the logged design's test chain](../../systems/logged-design) using either proof and either device build. Its requirements are those listed in the chain's README.
