# The logged ledger's two stages: bounds and sizes

These scripts compute the figures in [the supplement on the two stages](../../../notes/systems/logged-ledger-theorems-stages.md). They need Python 3 and numpy. Run each as `python3 NAME.py` in its own folder. `NAME.out` is its stored output. In `bits/` and `coding-bounds/` the variable `JOBS` sets the number of processes.

## Classical bounds

`bits/` finds the work at which a bound reaches 1/2 and $2^{-20}$. The formulas of Theorem M and Lemma S9.2 are in `merging_bound.py`.

| Script | What it prints |
| --- | --- |
| `table.py` | The table of Section S10, and the bound for a victim chosen late among $2^{30}$ keys |
| `options.py` | The round errors of the merge proofs and of the group proof's first round, and the second stage's bound with other widths and grinding |
| `reruns.py` | How many reruns the extractor of Theorem M needs to read a slot, and its time |
| `weights.py` | How many groups a tree of merges can hold under the cap on its size |

The oracles are either *ideal* or *bridged*. Bridged oracles are built from BLAKE2b calls, and with them each rerun is four times as long (Theorem S5.2). Three collision costs appear. *Full* is the generic cost of each width. *Capped* applies $2^{240}$, the generic cost of the 60-byte digests, to the wider hashes too. The last, $2^{228}$, is the cost for the 57-byte note commitments of [the flat ledger's theorems](../../../notes/systems/flat-ledger-theorems.md). With it the two designs can be compared on one assumption.

## The quantum bound

`quantum_digits.py [processes]` evaluates Theorem S9.6, with ideal values for the hash and estimates of the honest work. Each row gives $\log_2 q$ where the bound reaches 1/2, $2^{-10}$ and $2^{-20}$, and then $\log_2$ of the bound at small $q$. Each of these comes four times, for four bounds on an ideal hash, and the supplement quotes the worst. A dash means that the bound was above that probability at every $q$ tried.

`quantum_sizes.py` uses the same formulas. It prints the running times of the reduction's programs, the classical work from which the bound is vacuous, and the work at which the KEM's terms of Section S10 reach 1/2.

## Sizes under other coding bounds

`coding-bounds/` is a size model. It sizes the four proofs under three published Reed–Solomon bounds, and approval proofs under two more, which `proofs.py` lists. That script prints the group and approval proofs. `totals.py` adds merge proofs, block proofs, uploads, on-chain bytes and bits, using the model of the block proof's opening in `folding.py`. Where several parameter sets meet the errors, the scripts choose by bytes and by a weighted count of the prover's work. The supplement quotes the rows `unique unique`, for half the code's distance.

## A test of the lemma on rings

`ring_events.py SEED CHAINS [noplant | noseat]` runs a toy ledger on a symbolic hash, in which the attacker can plant collisions. When value is created, a note is spent twice or stolen, or a payment departs from its approval, it looks for the collision or forged approval that Lemma S9.5 promises. It prints `COUNTER` if there is none. As a control, the lines "less X" count the events that go unexplained when the calls of class X are left out of the search. `sh ring_events.sh` writes the stored output.

## The cost of grinding

`bash grinding/grind.sh` times the merge prover's search for nonces on one core, and gives the mean time that more grinding bits add to a four-slot merge proof. It needs g++ and AVX-512. The prover's nonces have 32 bits and it admits at most 24 grinding bits, so the last line is scaled from the rate.
