# Signed anchors for the cell design: code

These scripts go with [Signed anchors for the cell design](../../../notes/zero-knowledge/cell-privacy-standard-mode.md). Run each as `python3 NAME.py`. The outputs are in [`bits.out`](bits.out) and [`locks.out`](locks.out).

`bits.py` computes the page's counts of blocks and the figures of its Section 6. It takes the counts and the collision term from [the base theorem's script](../cell-privacy-theorem/bits.py), and the bound on spend authority from [the standard mode's](../../systems/cell-standard-blake3-mode/figures.py).

`locks.py` is a model of rules K1 to K3 and T0, and takes about half a minute. An attacker grows a tree of blocks and mines any approved transaction that rule C2, the window and the single use of prevouts allow. The attacker feeds any tip to either of two hosts of one account. The hosts build, retry, cancel and pass, and they are cloned, wiped, shown mempool versions and handed plans. After each run of K3 the model decides, for each earlier approval, whether any valid chain could execute both. It tests the four parts of Lemma (paying once), M3, M4 and Proposition (waits end). For Lemma NI it runs each history again with other payees, and compares the plans, refusals and writes. Twelve mutants each change one rule, and all are caught.

In the model a range is a whole transaction, hashes do not collide, records start at genesis and come from no server, and an approval goes to the attacker at once, so there are no sessions or returned pivots.
