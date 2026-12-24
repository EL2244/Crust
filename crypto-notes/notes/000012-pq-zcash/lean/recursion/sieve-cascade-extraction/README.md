# The sieve cascade: Lean proofs

`SieveFork.lean` checks the counting steps and real inequalities in the proofs of [the sieve cascade](../../../notes/recursion/sieve-cascade-extraction.md). The oracle games and probability arguments that join them are on that page. All names are in the namespace `SieveCascade`.

| Theorem | What it says | Where it is used |
|-|-|-|
| `fingerprint` | A nonzero difference passes the fingerprint for at most a $1/\vert F\vert$ fraction of the vectors $(1,r)$ | Lemma 3 |
| `cells_count`, `thin_bound` | A count of the tables with prescribed values on distinct cells, and the union bound over tuples. All cells have one alphabet, and the zero bits are left out | The event Thin in Theorem 1 |
| `sieve_count` | If $t$ true and at most $t-k$ junk entries are kept, the positions with one kept value number at least $k$ plus twice the errors among them | The decoding step of Theorem 1 |
| `unique_dec` | Two polynomials of degree below $k$ that are close enough to one word are equal | The same step |
| `decode_step` | The two together, for one row: on those positions the true row is within the radius of unique decoding, and no other polynomial of degree below $k$ is. An example shows that its hypothesis holds with junk present | The same step |
| `spot_bound` | $(1-x)^s\le e^{-k}$ when $x\le 1$ and $k\le sx$ | Lemma 4, from one root to all |
| `fork_first` | The two-run inequality at one node | Lemma 5 |
| `fork_sum` | Cauchy–Schwarz over forks and nodes | Lemma 5 |
