# Models shared by the logged design's scripts

Scripts for [the logged design](../../../notes/systems/logged-design.md) and its variants import these two modules, which need Python 3 and numpy. The code calls a block proof a *seal*.

`block_bytes.py` counts a block's on-chain bytes: its payments, its log of merges and its block proofs. It takes the shapes of block proofs from `seal_shapes.txt`, and fits their sizes by least squares to the 445 lengths in `seal_lengths.txt`, which `run.sh sizes` in [the prototype chain](../../systems/logged-design/README.md) measures. The last column there marks the proofs that verified, which is all of them.

`read_charges.py` computes how much the security bound pays when the extractor rewinds to read a merge proof's witness. It tunes that reading by local search, so its result is an upper bound on the least such cost.
