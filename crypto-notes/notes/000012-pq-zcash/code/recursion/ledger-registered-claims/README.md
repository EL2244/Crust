# Ledger-registered claims: counts and small checks

These two scripts compute the hash calls, sizes and bounds in [Ledger-registered claims](../../../notes/recursion/ledger-registered-claims.md), and check its combinatorial steps on small cases. Run each with `python3`. Their outputs are stored in [covers.out](covers.out) and [counts.out](counts.out).

[covers.py](covers.py) implements the GGM tree of nullifiers and its covers, the sets of keys that a wallet hands to a service. It checks Lemma 8(i) to (iii) on every range in a tree of depth 5, that wiring for the oldest start also serves every later one, and the window argument of Theorem 3 for epochs below 9. It runs the linking attack of Proposition 5(ii) on our construction, with and without the creation epoch in the first call. It then counts the hash calls of the wallet and the service, and finds where the oracle terms of Theorem 1 reach 1.

[counts.py](counts.py) checks, in a tree of depth 6, that the keys shown in the unlinkability game avoid the nodes that the proof of Theorem 4 needs to keep secret. It computes the costs to the chain and to validators, the times saved, the queries of a wallet proof and of an entry, the counts for the standard hash mode and for 48-byte words, the terms of Lemma 7(b) and Theorem 4, the term for seeded randomness, and the cost of simulating the oracle with quantum random-access memory.

The scripts evaluate relations directly and make no proofs. Proof sizes, proving times and sorting rates are inputs, whose sources are in Section I of the page.
