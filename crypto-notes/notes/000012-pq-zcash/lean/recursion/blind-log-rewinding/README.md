# Lean for blind logs

These files prove the counting argument behind the error bound of Theorem 1 of [Blind logs: extraction at any depth without seeing the tree](../../../notes/recursion/blind-log-rewinding.md), for one label and no simulated proofs.

## The model

Extended runs form a finite probability space. A *fork* is an event on which a context, the run and a tape of draws are independent, with the draws distributed like the run.

One line of Read is a recursive procedure on a tape. It counts values, gives up past the cap on values or at a repeated spot, and stops when two votes agree. In `blind` it is written on the errors of the values, and compares votes through their offsets from the true entry. `ReadLine.lean` writes it again as a program that sees only spots and logged values, and links the two.

The extractor is described by hypotheses rather than as a program. What it opens, reads and draws, its base points, and the children of a witness are arbitrary functions that the hypotheses tie together. Validity of a witness is an uninterpreted predicate. Oracles, ticks, logs, Merkle trees and the merge proof lie outside the model.

## What is proved

The main theorem is `blind`, in `BlindLogExtraction.lean`. It bounds the probability that the draws reach a limit B, or that some top has no finite derivation from valid witnesses. Depth does not occur in the bound. The bound, `err`, has the form of Theorem 1's, without the terms for the final proof and for clashes. The mean number of replays is bounded inside the proof and is not part of the statement.

It differs from the written proof in three ways. Tapes of probes are finite, which adds a term inversely proportional to their length, and the limit is not taken. The finder uses a fresh tape for each column, and the work factor is that finder's. And "fewer than B draws" matches the extractor's limit only when B is an integer.

| Result | File | What it says |
|-|-|-|
| `vote1`, `vote2`, `vote3` | `BlindLogCores.lean` | The vote formulas of Lemma 4 |
| `exchange_cost` | `BlindLogCores.lean` | A case of Lemma 3: the probability of a hit, times the mean cost paid until k hits, is at most k times the mean of a nonnegative cost |
| `two_draws` | `BlindLogCores.lean` | The probability of a hit, times the mean number of draws until two hits, is at most 2 |
| `complies` | `BlindLogCores.lean` | The walk: if every reachable item is valid, and every edge from a valid item leads back in time, then every reachable item has a finite derivation |
| `miss_line`, `wrong_line` | `BlindLogExtraction.lean` | The bounds for one line, as in Lemma 5. Case (b) counts true values as well as false ones, and case (c) has 1.5ν² for ν² |
| `ground` | `BlindLogExtraction.lean` | The count behind Lemma 2: among Q adaptive queries, the mean number that pass the grinding test is at most Q times the probability that one does. It stands apart from `blind` |
| `read_true` | `ReadLine.lean` | Read, in three stages with unit directions, returns the matrix if the value at the base point is true and every line ends at a meeting of true votes. `blind` assumes this of its extractor |

## The hypotheses

`blind` assumes that the forks are independent and spots uniform. It assumes bounds on the total probability of the sites, the caps in every run, and the density of bad challenges. It also assumes:

- the finder's time on each run;
- the work factor, with immediate collisions, unlisted entries and differing columns all counted as collisions;
- an abstract form of property (D), which also makes the value at the base point true;
- that children come earlier than their parents.

The hypotheses are not derived in Lean from the experiment of Definition 4.

## Instances

`nested`, in `NestedForkSpace.lean`, shows that the three families of forks (lines, tapes of probes and challenges) exist on one product space, for any events of positive probability.

`layered`, in `LayeredInstance.lean`, applies `blind` on that space to items in layers of any number and size, each a parent of all items one layer down. Runs and draws are uniform. The witness of an item is a slope, the prover logs its product with the spot, and the extractor reads it on one line. In half of all runs and draws the prover logs false values, and such a run is accepted when a coin takes one of two values, which stand for a bad challenge and a collision. Each item has one search by the finder, which is charged its full time, and listed entries never differ. The theorem bounds the probability that the run is accepted and a top is not explained. That event can occur (`layered_loses`). With 128 items, a field of 2^256 elements (`field_256`) and 2^40 draws a line, its probability is at most 2^-30 (`layered_small`). `layered_256` makes these choices, and shows a run in which every item is explained (`layered_wins`). `fork_two_thirds` is a toy fork on an event of probability 2/3.

`running_half` evaluates `err` at the page's running parameters with one label. It is at most 1/2 at T = 2^105, and above 1/2 at T = 2^106 for every ν and every limit B that `blind` allows: those with yB ≤ 1/2, for the page's y, which is Theorem 1's condition δ ≥ 2yX at B = X/δ.

Four statements in `ReadLine.lean` test the definitions. `aimed_lies` shows that lies on a line through the base point make Read return any slope, so errors must not depend on that point. `line_cases`, `finder_cases` and `comp_cases` evaluate a line, the finder's time and comparisons, and derivations on small inputs.
