# Key lengths from list recovery

`table.py` evaluates Theorems 1 and 2 of [the page on list recovery of random linear codes](../../../notes/short-proofs/linear-code-list-recovery.md) for each row of its table, in floating point. It prints the bound on the probability of drawing a bad code, the lower bound on key length, the comparison with independent seeds, the tests, and the constants of the worked example. It also gives key lengths for 128 and 256 bits, the fewest seeds that this key could have, and the cost of a union bound over the lists.

Run `python3 table.py`. It needs only the standard library, and its output is in `table.out`.
