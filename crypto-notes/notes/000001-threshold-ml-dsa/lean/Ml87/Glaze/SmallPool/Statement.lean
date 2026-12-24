import Ml87.Glaze.SmallPool.Statement.Lemmas
import Ml87.Glaze.SmallPool.Statement.Wired
-- At the constants of ML-DSA-87.
/-! # Glaze on a pool of squares

proofs/glaze-small-pool.md with specs/glaze-squares.md, on the rows 201 to 207, 221, 222, 223 and 225 in the format of ML-DSA-87, for a dealt key in the plain
form. The rows from 221 on take the narrower key of Corollary A3 of proofs/glaze-joined.md,
and no row takes the comb of 64 points. The format is not the level: the bounds do not reach category 5. The bounds are variants of Theorem S: a trusted dealer, static corruption of fewer than `T` parties,
a classical adversary, random oracles on typed inputs, the engine with `32 N + 2 r (h + 3)` advantages on ideal channels or `8,192 + 262 r` on real messages,
where Lemmas F and C of proofs/glaze.md count otherwise, the argument at level 192 alone, and no count of work.
The cap on attempts counts refused requests too, a move weighs `2²³` calls and an attempt `2²¹`, and the cut is a free function that the solver runs. `Main.lean` says more.

| File | Text | What it holds |
|-|-|-|
| `Program` | sections 2 and 3 | gates, forms, layouts for all flags and groups, the tests of Table A on the shape, and a pool of either family |
| `Lemmas` | Lemmas S1, S2, S3 (a), Table 1 in part, section 6 in part | values, places, what formulas read, counts, the choice of a shape, witnesses and controls |
| `Session` | Lemma S3 (b), and Lemma A6 in the proof of Theorem S | the engine as a session whose tasks name a family and a shape |
| `Secure` | Theorem S | the bounds of Theorem A and Corollaries A1 and A3 on the engine, and an honest run |
| `OnWire`, `Wired` | the same on the engine's real messages | digests, tags, commitments and tosses are real |

**Outside:**
* Lemma F, the labels that both families share, sid and the hash of the shape. In `Session` and `Secure` channels, echoes, tosses and the reference string are ideal. In `OnWire` and `Wired` nonces, coins, the
  reference string and the keys of honest pairs are ideal, with a key for each number of a task.
* Corollary A2 (key generation), Corollary B6 and quantum queries.
* The pads of openings. The adversary names the pad of the key step, and the step to real pads is in no claim. Private randomness and the escrow matrices are ideal.
* The rows of Tables A and B on approvals, counts of starts, bytes, stores and restarts. The cost of a shape, so which candidate a party takes. All prices in bytes.
* Of section 6: the tests that a build runs, a tree with wrong partners, false forms inside the program, the shape in the task, and new bytes and counts at each start. That all members of a pool run one
  layout follows from the types on ideal channels, and on real messages from the ideal table of names and the key for each number. The controls on an opened square and on a mask that serves twice read one coin on values, and no control makes `Gives` or a bound fail.
* The moved hidden squares of section 7 as a run. The game allows this move, since the network names what it returns. -/
