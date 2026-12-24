# What consensus must check, and swaps without a shared transaction

Scripts for [the page of the same name](../../../notes/systems/consensus-checks-swaps.md). Run each with `python3 NAME.py`; its output is in `NAME.out`.

- `solvency.py` checks Theorems 1 and 2 on all 1,728 systems of three writes that each claim one or both of two credits, and Lemma 2 on the 216 causal ones. It holds on the 106 of them that are monotone, and 8 others show that monotonicity cannot be dropped. It needs SciPy.
- `hosts.py` simulates several hosts that spend from one balance, under the rules of Theorem 5, and checks the key sets of part (e).
- `swap.py [RUNS]` fuzzes the relation of Sections E and F with ideal hashes. It searches for created value, or for a deal that has no outcome or more than one. The same search then runs against 20 *mutants*, each weakening a single rule. After that, it checks the device's Leg call and seed recovery on real bytes, using four extra mutants. By default it makes 40,000 runs for each of two tag widths, and no more than 40,000 for any one mutant. The code's *row* means a transaction, and its *literal* means a single condition of a deal.
- `costs.py` derives the figures of Section I, and the calls of a work statement with a leg claim (Section G), from the outputs of [the thin ledger's programs](../thin-ledger). Their circuits can optionally include the swap's branches.
