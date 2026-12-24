# What the ties take as given

A [tie](TIES.md) is a proof, conditional on premises, that translated Rust code follows a model. An example is a signer that calls ML-KEM. The library is outside the translation, so the theorem instead assumes that calls into it return values of the right lengths. Nothing here proves this premise. It is true of the library except in one respect. The standard does not bound its sampling loop, so a call returns only if SHAKE128 outputs enough good values.

The table [_tie_laws.tsv](../code/calc/methods/_tie_laws.tsv) collects premises like this one and notes what supports each. The script [tie_laws.py](../code/calc/methods/tie_laws.py) tallies the table's rows, and its [output](../code/calc/methods/tie_laws.out) breaks the counts down tie by tie as well. Of the 1,845 clauses of laws, 1,264 are proved of the translated code (some under premises with rows of their own), 71 are played against it on named inputs, 271 concern outside libraries or standard functions and 239 are only read. Two in five hold only up to an idealization and one is open; none of those counted is false ([counts](#counts)).

## How the table is made

The program [Premises.lean](ties/test/Premises.lean) loads the compiled ties and walks through the statement of each top theorem, keeping track of the side of each implication. It lists the premises that name outside calls, translated functions or the primitives of a model, and the hypotheses on outside calls that have no name of their own. A *clause* is one field of such a structure, a definition taken whole, or one such hypothesis. The list is [_tie_premises.txt](../code/calc/methods/_tie_premises.txt). Folders with no top theorem hold shared parts, and their premises are listed where a top theorem meets them. The script tests that each listed clause has a row for each tie that takes it, and that its text is the one that was listed.

The walk goes by the form of a statement, so it can pass over a premise, for example one that says that a stream holds enough good values. Such premises have rows that were added by reading the statements. Each of these rows counts as one clause, however many fields it covers, and no test shows that they are complete. A clause counts once for each class and verdict that it has, as when a law is proved for one crate and only read for another.

Each row has one of five kinds.

| Kind | What it takes as given |
|---|---|
| law | a call returns, or returns a stated value, where the theorem does not unfold the call |
| condition | inputs, states, sizes or the adversary are of a stated form, or data of the code match data of the model |
| game | a fact or an assumption on objects of the model alone, such as the soundness of a proof system |
| model | a hand-written Lean model of a call gives the value of the Rust call wherever the model returns |
| form | the source as the translators read it (flag, features, edits) gives what the build gives |

The *class* says what stands behind a row. It is *proved* if a named theorem proves the clause of the translated code, perhaps under premises that have their own rows, and *run* if a script or a test of the repository plays it against the Rust on the inputs that its row names. Most such tests are in the crate's file tests/laws.rs. Each has a planted fault that breaks its clause and that it must catch, and its row names it. It is *outside* if it speaks of an outside library or a standard function, and *read* if it rests on a comparison of the Lean text with the Rust by inspection.

The *verdict* says how the clause fares on the real code. It *holds*, or it is *ideal*, which means true up to the things in the column *up to*. A proved clause is ideal if its own proof needs such a premise, or if it leaves open whether a loop ends. An ideal clause that is asked of all inputs, such as a KEM that never fails, is most likely untrue of the real primitive, so a claim under it speaks of the ideal one. A clause is *false* if the code breaks it for a reason other than these and *open* if neither the reading nor the runs settle it. No counted clause is false.

| Up to | What is left aside |
|---|---|
| loop | a rejection loop or a stream has no bound |
| count | a bound is asked of a real hash for all keys and inputs; a random oracle meets it only where the inputs are few enough, and it rests on the number of outputs times the chance that one misses |
| negligible | a collision, a failure of a primitive or another rare event |
| tables | random or chosen tables stand for the hashes |
| function | a call that is no function of its input is read as one, such as a fresh name for a loaded store |
| build | the clause is read in one build |
| sample | no proof covers the clause, and tests play it on few of the inputs that it asks |
| allocation, stack | lengths have no cap, or memory is never refused |
| host | a duty of the host or the caller |

The weakest count is [in Robust Frazil](ties/Refine/FrazilRobust/Statement/Safe.lean). That the draw of the audit returns on all keys and inputs fails with chance about $`2^{-21}`$, if the permutation of the hash is taken as random. Such a permutation fixes one state on average, and the stream from it repeats one block of 136 bytes. With each byte cut to four bits, the block misses two of nine numbers with chance about $`36 \cdot (7/8)^{136}`$.

A count also stands behind a clause in the ties of Varve, prepared seeds, Gyre, Freshet, range keys, Graupel's resharing, keys and moves of sealed Moulin, Nunatak and the own-key timelock: the ML-KEM key of each seed passes the crate's check. The check refuses [blank](../specs/definitions.md#blank-keys) keys, and key generation makes no such test. One seed gives a blank key with chance under $`2^{-369}`$, so some seed does for at most [a share $`2^{-113}`$](../proofs/varve-padding.md#6-how-ml-kem-spreads-its-coins) of the functions inside ML-KEM-1024.

## Counts

The walk over the 2,955 top theorems in the 78 folders of the 74 ties lists 772 premises with 2,028 clauses, and 161 hypotheses with no name. About seven in ten of these (1,566) are laws, and the others are conditions and games; models and forms have only rows added by reading. The laws, with the 279 rows added by reading, stand as follows.

| Laws, in clauses | holds | ideal | open | all |
|---|--:|--:|--:|--:|
| proved | 971 | 293 | 0 | 1,264 |
| run | 53 | 17 | 1 | 71 |
| outside | 56 | 215 | 0 | 271 |
| read | 5 | 234 | 0 | 239 |
| all | 1,085 | 759 | 1 | 1,845 |

So 13% of these clauses are only read, 15% are on outside libraries, and 41% are ideal, most often because a loop or a stream has no bound. The unit matters, since the long structures are mostly proved. Counted in the 988 rows, which group like clauses, the shares are 20%, 21% and 56%.

Kinds, classes and verdicts are readings, with cases on the borders. A [second reading](../code/calc/methods/_tie_sample.tsv) of 85 rows of laws, drawn at random from those that no file Laws.lean or laws.rs covers, agrees on class and verdict in 75. Of the other ten, five lie closer to proved and holds and five further from them, and for these five the table follows the second reading ([counts](../code/calc/methods/tie_laws.out)).

| Other kinds | proved | run | outside | read | none | all | of these ideal |
|---|--:|--:|--:|--:|--:|--:|--:|
| condition | 373 | 14 | 12 | 633 | 126 | 1,158 | 387 |
| game | 0 | 0 | 0 | 0 | 144 | 144 | 0 |
| model | 8 | 98 | 123 | 62 | 0 | 291 | 136 |
| form | 0 | 8 | 13 | 210 | 0 | 231 | 116 |

A condition with no class is a cap on the adversary, a range of sizes, or the description of a case or a run. Games have no class, since the code has nothing to hold against them.

## Open clauses and rows outside the counts

One clause is open, `Graupel.Luck.Passing`. The rate at which the certificate on noise passes is a free parameter, which no theorem determines for the circuit. Of 21,320 blocks on 256 keys, none was refused. At 95% confidence this puts the chance of a refusal below 1/7,117 if blocks are independent and below 1/86 if only keys are, and the claims need between 1/1,800 and 1/360,000 ([computed](../code/calc/graupel/rates.py)).

Three groups of laws are ideal up to *sample*; a claim under them depends on tests at these points.

| Where | What the tests play |
|---|---|
| `Frazil.Holder.Rounds`, `Frazil.Desk.Batches`, `Frazil.Second.Steps` | On eight of the nineteen rows, in moves of a key and with fixed signers, the calls of batches, relays and runs return in replays of recorded runs with changed messages. |
| `Graupel.Evaluator.RunsCircuit`, and through it `Correct`, `Right` and `Deployment.Exact` | The homomorphic circuit is not translated. Theorems reduce its correctness to the law that it runs the model's program under sound bounds, and tests play this law on single blocks. |
| `MoulinSealedBound.AdaptiveMoves.Whole.Replays` | A step of the code replays at some count of hash calls. Runs at up to 128 parties make at most 1,792 in a call, and no proof bounds the count for all tables and replies. |

Some smaller laws, on the engines of Pingo with helpers and on the search of robust Frazil, carry the same marks in the table.

A control shows, on a primitive that is broken on purpose, that a claim fails or that a premise is needed; a witness may run on such a stand-in. The premise is no fault. Five such clauses carry the verdict *control* and lie outside the counts.

| Where | What the control takes |
|---|---|
| `AllLive.Tie.Silent` (`ext_decaps`) | a decapsulation that panics on a ciphertext of 1,568 bytes |
| `Freshet.Whole.Links.VaultBreaks` | one key for all seeds, a KEM that takes any key and opens under any seed, or a tag that ignores its key |
| `MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness.Shows` | a KEM whose decapsulation ignores its key |
| `Nilas.Witness.Signs`, `Nilas.Witness.Listed` | a Sign that returns on all messages and coins, and a Verify that takes its signatures under a key of zeros, which the crate's Verify refuses |
| `Nunatak.Joined.Bound.Witness.Flat` | a hash that gives all runs one digest |

Some laws fail at instances that no claim names. These rows have the verdict *elsewhere* and also stand outside the counts.

| Where | Why |
|---|---|
| `ChainRelay.Computes` (`arrange`, `frame`), at the layouts Fixed and Padded of the tests | They panic on bodies that are too short. |
| `MoulinUnaided.Wire.Box` (`shape`), at the engine Plain (feature insecure-engine) | Its products have the modulus P, and the law asks a power of two. |
| `MoulinUnaided.Wire.Box` (`shape`), at the engines of the feature carries | They send two vectors, and the law asks one. |

## Running it again

`python3 tie_laws.py` tests the two data files against each other and against the sources, and prints the counts. With `--list` it runs the walk on the built Lean and writes the list anew, with a digest of the text of each premise, so that a change of this text shows as a changed line. The digest does not cover the definitions that the text uses.

`bash ties/test/laws-run.sh` runs the tests of laws, tests their reports on planted faults against the sources, and compares values of the models with those that the tests use. With the word `long` it also runs the slow tests.
