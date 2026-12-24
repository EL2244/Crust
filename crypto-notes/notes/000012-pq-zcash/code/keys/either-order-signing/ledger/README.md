# A ledger with either order

Payments under one-message keys on [the tower design's ledger](../../../systems/tower-specification/), with real proofs at every level: value proofs, [links](../link/), a batch with [the signature lane](../lane/), and [the block proof](../../../short-proofs/short-tower-block/).

    bash run.sh TOWER CIRCUITS    # ledger.out, times.out; about ten minutes on four cores, 8 GB of memory

The program makes 72 payments: six orders of value proof, link and approval, four kinds of account, and one to three groups. One payment in five is proved again at a higher fee and a later anchor, under the same links and rows. All are mined in one block under one proof. A second run mines 1,024 payments of one group. It also offers uploads with swapped or foreign rows or of the wrong length, links on false witnesses, a request that names another memo, and altered blocks.

An account is a quorum of the tower design whose keys are key words. A device rebuilds the group words, the sighash and the item from the request before it signs. `provers.cpp` serves the host's two provers, and `either.sh` the aggregator and the validator.
