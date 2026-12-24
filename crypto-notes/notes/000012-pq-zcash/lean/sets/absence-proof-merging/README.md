# Absence proofs that a keyless service can extend and merge

Lean for [the page of the same name](../../../notes/sets/absence-proof-merging.md). The results on the steps' relations are proved outright. Those on circuits and blocks are proved, trusting compiled code for tests of the circuit files.

| On the page | In Lean |
| --- | --- |
| Serve, Own, Join, Derive | `Jn.Der`, which allows every step of Section 2, and the constructors `hv`, `hs`, `up`, `dv` of `Jn.DerB`, which has the circuits' bounds and implies `Jn.Der` (`Jn.DerB.der`) |
| Spend | `Jn.Val` |
| The facts $S$ and $U$, and the calls of $D$ and $P$ | `sg`, `un`, `dj`, `pr` |
| An inner proof; an epoch tree | a child; a file |

## ServiceJoin: the steps

- `Der.tr` and `Val.sem` are Theorem 1 for the steps' relations, when the listed hash calls hold no collision and no preimage of 0.
- `serv_live`, `ext_live`, `merge_live` and `bind_live` show that the moves of Theorem 2 can be made, in caches with one page in use. `any_live` gives the promise of part (b) without counting steps, from any one cache as a child. `pay_live` goes on to a payment. `DerB.gate` and `ValB.gate` carry these down to the steps' constraints, with the runs of Serve's inner table left as relations. These theorems say that derivations exist, and hold for any hash. Their content shows on free terms, where no collision can supply a derivation.
- `served` builds a chain of 103 epochs with one spent note, and spends four other notes at the circuits' sizes, if their nullifiers differ from the spent one and are strictly between 0 and all ones. It holds even if Own's table has no rows, so the absences come through Serve, Derive and Join. On free terms, where nothing collides, `served_free` meets all the hypotheses of Theorem 1 at once, and Spend fails on the spent note. `Instances.lean` fixes one list of calls for it (`derived_free`, `sized_free`, `run_free`), and meets the hypotheses of `DerB.gate` and `ValB.gate` with BLAKE3 (`served_bytes`).
- `dropped_false` drops one test at a time from eight rules of Join and Derive. Each time, true facts lead to a false one.
- `ends_N` starts from linked satisfying assignments of the circuits, in which the inner verifiers' calls to the cipher are among the queries below. After $Q\le 2^{131}$ classical queries to an ideal cipher, extraction of the inner tables fails with probability at most $Q(2^{-140}+2^{-160})+Q^2/2^{256}$, up to a factor $1+2^{-256}$. Otherwise, if every epoch's values fit in its tree and no transparent input or mint recurs, the ledger is safe or there is a break: a finder returns a collision or a preimage of 0 of BLAKE3 or TurboSHAKE128 among listed calls, two listed headers collide, or a listed step uses the trapdoor. Safety is that of a ledger whose spends carry their own absence paths, rebuilt from the epoch trees in tables of any large enough size: values balance and no note is spent twice.

## ListChild: the service's inner proof

`child_srv` is Lemma 1, and `one_holds` and `one_served` are an instance: a table with one live row and the real hashes. `allJK` extracts the inner table from the cipher's log, except with probability $Q/2^{140}+Q^2/2^{257}$ for $Q$ classical queries, up to a factor $1+2^{-256}$, and `dec_oneJ` shows that a witness has only one decoded table. These bounds say something up to about $2^{128}$ queries. The decoder is a relation, with no program or cost.

The verifier factors sums by a recursion on the count 20 that needs no more than nine levels (`factor_list_text` in `ListChild/StepBounds.lean`).

## block-join: from the bytes of blocks

`rec_all` and `rec_chainP` are the recursive ledger's theorems on blocks, stated for these circuits. With a test version of the transparent pool at constant issuance, they lead from accepted blocks and one set of real hash calls to the ledger's safety, or to a break as above, or one of SHA-256 in the transparent pool. Extraction is a hypothesis on that set. For the steps, `rec_all` is given the assignments (`Tree`) and `rec_chainP` assumes `Loc`. For the inner proofs both assume `AllK` and `AllJK`, which have a probability for an ideal cipher and none for the real BLAKE3. These hypotheses, and those of `ends_N` on assignments, have no instance in Lean.

The theorems follow one line of blocks from genesis, with one key for headers, under the rule that a spend enters one nullifier into the epoch trees. They hold for any table of branches with these circuits whose files pass the test, which fixes `KA0`, the chaining value after the tag block of $D$, at a test network's value.

`run/` has three programs, built on [the recursive design's tools](../../systems/recursive-machine-checks/tools/). `ExportParts` prints the relations for the compiler. `Check` runs `mixAll`, the test that `rec_chainP` assumes, on one branch with these circuits and a test network's constants, and `Node` is the validator that it speaks of. [The page's code](../../../code/sets/absence-proof-merging/) runs all three.
