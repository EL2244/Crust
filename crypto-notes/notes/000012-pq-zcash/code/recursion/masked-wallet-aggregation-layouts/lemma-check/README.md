# The mechanical check of Lemma S2

These scripts go with Section S5 of [the masked seal in detail](../../../../notes/recursion/masked-wallet-aggregation-layouts.md). They read programs in the format of [the circuit files](../../masked-wallet-aggregation/circuit/FILES.md), and need numpy.

- `validator.py` is the validator: it runs a program's ops on a record, sets the hints and tests the constraints.
- `check.py PROGRAM` runs parts (a), (b) and (c), counts the input bits that define the proof, and says whether byte 167 of every input is forced to 0x9f and its capacity to 0. Given a file of records and an offset, it also computes the long form of that record and reads the record back from it.
- `mutants.py PROGRAM` plants 24 faults in a program, one at a time, and shows which part of the check refuses each.

`run.sh DIR` runs both on a folder that holds `V.prog`, `S.prog` and `records`, as [the seal's circuit files](../../masked-wallet-aggregation/circuit/) are built from. It takes about a minute. The saved `run.out` is for the verifiers of the wallet proofs V and S, as [the wallet prover's compiler](../../../shared/wallet-proof/) writes them.
