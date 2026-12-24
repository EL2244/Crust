# The prime design: work outside proofs

This Rust crate implements what wallets, validators and provers compute outside proofs, at a rate of ten payments per second. Running `sh run.sh` tests the crate on x86-64 with AVX-512 and 2.5 GB of memory. The script writes `native.out`, and `times.out` for a single core.

| Command | What it times |
| --- | --- |
| `prime-native epoch prime streamed` | An epoch tree with paths for 16 notes. Words are dealt into buckets as blocks arrive. Then each bucket is sorted in the cache and hashed, 16 calls at a time, so the epoch is held once. The sync step accepts each path. |
| `prime-native epoch prime streamed 20` | The same, if all words have been ground to share their top 20 bits. |
| `prime-native epoch prime plain` | The same tree, by a comparison sort and one hash call at a time. |
| `prime-native epoch recursive …` | The tree of [the recursive design](../../../../notes/systems/recursive-design-specification.md), on TurboSHAKE128. The first 64-bit word of its top nodes is the one that `close_epoch 12288000 - 0` of [the code for non-spend](../../../sets/pruned-epoch-nonspend/) prints. |
| `prime-native validator` | The consensus rules on blocks at random times, from the bodies' bytes to the statement of each block proof, with the window, the anchors and the epoch tree. It leaves out proofs, transaction ids and transparent coins. |
| `prime-native randomness` | Drawing the 67 MB of masks and salts for one released proof, and hedging them as in Theorem 8 of [unlinkable re-proofs](../../../../notes/zero-knowledge/unlinkable-reproofs.md). |

All words, and the key of the validator's index, come from fixed seeds. The tests compare roots, paths, anchors and statements with the toy chain of [`rows/`](../rows/) and with direct definitions, and check that blocks which break a rule are refused and change nothing.
