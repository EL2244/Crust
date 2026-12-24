# The nullifier trie: tests and costs

`sh run.sh` runs the trie of A.5 and Appendix E of [the sealed-cell design](../../../../notes/systems/sealed-cell-design.md), which is the crate [`trie`](../../../shared/sealed-cells/trie/). It needs AVX-512 and about 4 GB of memory.

- `against_set.out` compares a holder, a pruned check and a plain set with its own hashing on random chains, with reorganizations, junk and stale witnesses, and keys that share prefixes of every length.
- `costs.out` has the size of a witness on a trie of $2^{26}$ keys and on sampled paths of full depth, the work of a holder and of a pruned node, and the floods of case N4 in E.7. The trie is in memory.
- `table.py` scales these to the table of E.5, in `table.out`. It also prints the path lengths of E.4, the filter sizes of E.5 and a holder's work over a year (G.6).

The crate's own tests have one attack for each named check of a witness.
