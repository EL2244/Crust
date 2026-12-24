# The wide prover: Lean proofs

`SharedChildren.lean` proves the database bound behind Theorem 2 of [Proving hash calls 1,024 at a time](../../../notes/recursion/verifier-trace-batch-prover.md), for classical queries. All names are in the namespace `WideProof`.

A `Rule` assigns at most one child tweak to each cell of a call. Distinct cells of one call get distinct child tweaks, and every child has lower rank. Calls with different tweaks may share a child. For instance, the transcripts of several shapes share one description chain. The oracle is modeled as a uniform function, and each set of bad answers may be any function of an input and its reading.

| Theorem | What it says | On the page |
|-|-|-|
| `into_P`, `out_of_P` | How many fresh answers move a database into the set P, or out of it | Lemma 14 |
| `database_bound` | After $Q$ adaptive queries the database is in P with probability at most $Q\varepsilon+Q^2/(2N)$, where $N$ is the number of digests | Lemma 15, classical half |
| `bound_128` | The same for digests of 256 bits and $\varepsilon=2^{-128}$ | |
| `outside_P`, `path_calls` | Outside P, none of the verifier's calls has a bad answer, and a path of pointers that the verifier's calls follow leads in the database to the verifier's own call and to no other entry. A reading consists of the ends of paths (`reads_iff`) | The deterministic step of Theorem 2 |
| `one_leaf_opened` | A tree node of which the verifier opens one leaf, while the database holds both. The path to the opened leaf meets the hypothesis of `path_calls`, and the node reads more in the database than among the verifier's calls | |
| `twoShapes`, `P_proper` | A rule with a shared child, databases outside P, and the three ways into it: a collision, a bad answer, and a late answer that changes a reading two pointers up | |

Lazy sampling is reused from [the folder for the wallet proof](../../short-proofs/blake3-leaf-proof). Three parts are argued by hand rather than in Lean: that the page's tweaks form a `Rule`, the parsing of a reading as a transcript, and the quantum bound.
