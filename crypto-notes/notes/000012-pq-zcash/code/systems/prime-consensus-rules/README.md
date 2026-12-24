# The builder variant: circuits, a toy chain and the cost of an epoch

This code goes with [the builder variant of the prime design](../../../notes/systems/prime-consensus-rules.md). `builder/` is a Rust crate that writes the steps of Section 4 as circuits over BLAKE3 calls, runs them on a toy chain under the rules of Section 6, and counts what builders must prove. It takes the hash, the signature check and the proof system from [the prime design's crate](../prime-measured-costs/README.md), and runs where [the prover](../../shared/recursive-proof) does. Keys, notes and routing words come from a fixed seed.

`sh builder/run.sh` builds the crate, runs its tests and writes the outputs below except `hours.out`. `sh builder/times.sh` makes the proofs, and its outputs are `times.out` and, without GFNI, `times-plain.out`.

| Command | Output | What it does |
| --- | --- | --- |
| `prime-builder sizes` | `sizes.out` | Counts the calls, rows and adders of each circuit, and the calls of each step. |
| `prime-builder chain` | `chain.out` | Runs all 94 steps and fused steps in honest payments, indexes, reads and merges, and mines the results. |
| `prime-builder aged` | `aged.out` | Counts the steps of payments from notes up to ten years old. |
| `prime-builder refused` | `refused.out` | Tries cheating builders and wallets, forgeries aimed at single conditions, blocks that break a rule, and edits of every step. |
| `prime-builder epoch` | `epoch.out` | Counts the steps that index one epoch at ten payments per second, on simulated blocks. |
| `python3 hours.py TIMES` | `hours.out` | Turns those counts into core-hours, given a file of times or the seconds per step. |

A step runs as a relation by default. Passing `matrices` evaluates its constraint matrices as well, those of wide circuits laid out on the large shape, and passing `proofs` proves it.

## Circuits

| Circuit | Shape, children | Steps |
| --- | --- | --- |
| `p` | small, 2 | All steps of the tables on short lists, the cursors, and the fused payment and closing steps. It makes the masked steps of rule N4 (Section 7). |
| `sg`, `wk` | small, 1 | AuthSign, and a walk of 512 links by Graft, as in the prime design |
| `rd` | small, 1 | Read: 43 epochs of a Range of depth up to 11, for a service or for a wallet's own note |
| `ga`, `ss` | large, 2 and 1 | Sums, Halve and Flatten on long lists; Store |
| `sr`, `sp`, `st` | builders', 0, 2 and 2 | Halve or Flatten on up to two stamps, or on two children; Store |
| `tr`, `t4` | builders', 2 and 4 | Trees of banks, step by step or a node at a time |
| `im`, `ix`, `wrap`, `null` | small, 1, 1, 1 and 0 | Imports, the block proof and the absent child |

A shape is measured in [blocks](../../../notes/recursion/self-verifying-proof-format.md), each with room for one hash call and, if it is narrow, a 64-bit adder. The small shape has 6,592 narrow blocks and the large one 18,624. The builders' circuits verify one another's proofs, in a shape of 30,720 wide blocks that holds two children and 16,384 values on each side of a test. `python3 shape.py` checks its queries and the error of each round. Wide blocks are quicker to prove and have no adders, so these circuits test a bit of a route as the trace of a multiple of it, since an element of GF(2^64) has trace 0 exactly if it is u² + u. With `INDEX=large` they take the large shape, which leaves room for 7,680 values, one child for Store and no `t4`.

The route is the low 64 bits of a product in GF(2^256), written as a field of degree four over GF(2^64). A circuit opens a name that is a list or the join of two lists, so builders flatten or halve after each join.

## Reading the outputs

`src/rules.rs` restates the tables as plain functions, and every honest step is compared with them. The forgeries of `src/forged.rs` take their children as given and let the prover write false words into hash calls, routes and sums; each must fail at one place in the code only. The last lines of `refused.out` edit one run of each step: its name, its switches, words of its witness, the headers of its children, and the prover's hidden choices, among them the words and keys of hash calls. An edit need not be refused, but whatever a circuit accepts the tables must give, and the run stops otherwise. Edits that a circuit refuses although the tables allow them exceed its caps, or touch slots that repeat a live one. The last line counts the conditions in the code whose removal these tests would notice. Of the other eight, seven test that a hash is not 0, and ClearOpen's bound on the epoch follows from the check on its output.

In `epoch.out`, the plan `unmerged` never joins a Flat before halving, and `imported` uses the large shape with an import after each step. As a check on the count, the first 64 blocks are also indexed by real steps. The line on Stretches counts work that is not part of the index.

On the toy chain, stamps that stand for other people's payments carry no proof, and transparent inputs carry no signature.
