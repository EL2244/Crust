# Code for signing and proving in either order

Programs for [the page of the same name](../../../notes/keys/either-order-signing.md). The signers are in [shifted-keys](../../shared/shifted-keys/), and their firmware is in [shifted-key-device](../../shared/shifted-key-device/).

| Folder | What it holds |
|-|-|
| [link](link/) | The link proof for both schemes, with its circuit files |
| [lane](lane/) | The signature lane, in a batch and under a top |
| [seal](seal/) | A separate seal for links and signatures |
| [ledger](ledger/) | One-message payments on the tower design's ledger, with real proofs |
| [hosts](hosts/) | A model of hosts, devices, carriers and kits, with real rows and ideal proofs |

`bounds.py` evaluates the page's security bounds: the terms of Theorem (opened slots), the two lemmas after it, the hiding of many rows, the ranges that the lanes' weights reach, the sizes of the integers in the signature lane, the hiding of wallet proofs and the sum for supply integrity. It needs mpmath, reads the distance of one row from `../../signing/device-shift-signer/distance.out`, and `python3 bounds.py` prints `bounds.out`.
