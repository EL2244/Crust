# Hosts that follow Fresh

A model of the hosts of Section 5 of [the page](../../../../notes/keys/deferred-authorization-debts.md), with the lattice rows of [shifted-keys](../../../shared/shifted-keys), an ideal hidden signer, and ideal proofs of the moves of Definition 2. `sh run.sh` writes `hosts.out`.

The first lines count proofs after approval, with a step for each link and a leaf for each row. The others run random sequences of 3 to 8 operations for five kinds of account (W, H, WW, HW, HH), and compare what the mempool and a payer see: which proofs and rows repeat, and which releases happen. The operations are asking the devices, releasing with or without a payer, resending, saving, loading, a new ledger state, a new build, handing a proof to a finisher, copying the replies to it and finishing. Each control removes one clause of the rule or repeats the randomness.

The model has one group and no spare members, and compares neither finishers' views nor timing.
