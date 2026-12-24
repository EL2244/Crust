# Code for the lower bounds on kept data and private names

These scripts go with [the lower bounds on the bytes a ledger keeps](../../../notes/wallets/kept-bytes-short-names.md). Run each with `python3 NAME.py`. Its output is stored in `NAME.out`.

`floors.py` computes the figures of Section H: the lower bounds on bytes per payment and on the length of names, and the widths of checks in a salted table. The payment rates and the counts of honest queries are assumed inputs. The figures count classical queries, except in the columns marked "indexed quantum", which evaluate Lemma 13. The script then checks Lemma 2 and Theorems 11, 14(a) and 18 on small cases.

`salted_table.py` searches for false hits in small salted tables, with one strategy for each case. It prints the success rate on one table beside the first term of Lemma 12, and the work for hits in two tables beside the estimates of Section F.

`dealing.py` enumerates every run of a three-server shuffle that deals two names, a small variant of the protocol in Theorem 15(c). One corrupt server learns nothing about a user's name, and two learn it. One is also enough if either mask is left out (`noR`, `noQ`) or one pass does not permute (`skip`). The script also checks the erasure step of Theorem 15(a), which turns disjoint sets into oblivious transfer.
