# The prime design: prover, times and bytes

This folder holds the code behind [the costs of the prime design](../../../notes/systems/prime-measured-costs.md).

| Part | What it does |
| --- | --- |
| [`rows/`](rows/README.md) | The 13 circuits and their prover, a toy chain that drives payments through them, tests on false statements, and the times of proving |
| [`native/`](native/README.md) | The work outside proofs: epoch trees, a validator's checks, and the prover's randomness |
| `python3 bytes.py` | Prints `bytes.out`: bytes on chain per payment, the size of an epoch and of its blocks, the validator's window, and the mempool's traffic and store |
| `python3 loads.py` | Prints `loads.out`: times for old notes, the loads of an epoch and the cores for scanning |

`bytes.py` starts from the two measured lengths of proof. It follows the wire format of [the ledger](../prime-design-rules/), whose serialized transactions give the same counts. A payment's bytes are its body and its share of the stamp. What fits in a block also counts the coinbase, and the 22 bytes of a transaction outside its bundle. A transparent input takes its key, its signature and 81 more bytes: an amount (8), a salt (32), the upgrade word (32), the least height (4), and a byte each for the kind, scheme, threshold, number of keys and seat.

`loads.py` draws the measured times from `rows/` and `native/`. Its other inputs come from the outputs that it names at the top. Lines of `loads.out` that depend on the prover give two figures, one with GFNI and one without. For the wait after approval, these two are matched with fast and slow flash on the device.
