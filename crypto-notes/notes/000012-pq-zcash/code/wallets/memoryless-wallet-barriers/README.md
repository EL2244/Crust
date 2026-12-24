# Lower bounds for stateless wallets: code

These scripts go with [Lower bounds for stateless wallets](../../../notes/wallets/memoryless-wallet-barriers.md). The first evaluates the bounds, and the other two check steps of the proofs on small cases. Run each with `python3 NAME.py`. They need only the standard library, and `NAME.out` holds the output.

- `floors.py` evaluates the bounds on scanning, lookups, stored bits, downloads, joint payments and shared accounts, and the costs of the reductions in Theorems 9 and 15 (Sections B.2, B.3, C and E). Its inputs are loads of 100 and 50,000 transactions per second, and privacy errors chosen for illustration.
- `small_cases.py` checks the identity behind Lemma 6(a) in exact arithmetic on 200 random cases, and the counts of vectors and colors in Theorems 8 and 11(b) exhaustively at small sizes. It also checks Theorem 13(a) and (d) on 798 cases with one query and one reply, and the graph step of Theorem 20(c) on all graphs with up to six vertices.
- `stopping_clients.py` checks Theorem 13(a), (d) and the first claim of (b) on 4,173 cases, which include clients that stop early, randomized entries and both kinds of error. It also checks the ordering step of Theorem 20(a) on 11,212 layouts of commitments.
