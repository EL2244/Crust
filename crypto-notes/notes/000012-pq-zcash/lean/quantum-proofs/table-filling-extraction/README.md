# Lean for extraction by filling tables

These files prove Theorems 1 and 2 and Corollary 3 of [the page on table filling](../../../notes/quantum-proofs/table-filling-extraction.md), in the keyed and the fixed form, with the page's constants. The statements are in `TableStatements.lean` and `InstanceStatements.lean`, in the namespace `TableFilling`. Fill and the counted programs come from [quantum-kilian-rewinding](../quantum-kilian-rewinding/), the bound on the clock's potential from [clock-test](../clock-test/), and the operators and oracle cells from [logged-pcd-quantum-bound](../logged-pcd-quantum-bound/).

## The model

**The argument.** `Fmt` (in `TableFilling/Model.lean`) is the format of Section A: rounds, grinding bits, positions, paths and the injective encoding of the points. `Iop` holds the verifier, which is a decision tree, the extra predicate on the proof and its answers, and the relation, and `Iop.Hyp` is hypothesis (R). `Run.acc` is Π.

**The prover.** `Run` holds the two hashes and the prover's steps. Each point has a cell that starts in the uniform state. A step keeps its query register, and reads only the cell that the register names, if its flag is set. `Exp` samples a setup value from any finite law. The verifier, the hashes and the steps may depend on it, and the pure initial state does not. `Exp.queries` is the expected number of set flags. The proof is a function `out` of the prover's registers, the same for every setup value.

**The extractor and the games.** `Run.extractor`, `Run.treeGame` and `Run.digestGame` are the programs of Sections C and D, and the extractor is also the collision finder. It succeeds (`Run.witness`) if the measured proof is accepted, the verifier accepts the tables, no challenge is bad for them and Ext gives a witness. It finds a collision (`Run.coll`) if an entry of a table and the opened path hold two inputs with one hash. A game that does not start has missing weight, as in the folder on Kilian's protocol. In the fixed form, `Exp.again` and `Exp.againG` put up to n fresh tries in front of the same programs.

**Passes.** `Passes` are unitaries for the start, for ι or the test for H under a control bit, and for the clock test at one point. The counts say that a program, as a function of the hashes and the prover, is one circuit that reaches them only through at most so many passes. Operators that depend on neither are free. They include those on the oracle's cells, the function `out` and the verifier's choice of positions. A step of the prover or of the tail is any unitary of the form above, so the counts are times only if each such step is worth one unit. `Tail` is the tail of Section A, and the gate of a clock step applies a step of the prover or of the tail, or its inverse, for an index in superposition.

## What is proved

| On the page | In Lean | Content |
|-|-|-|
| Theorem 1 | `fixed_parameters`, `fixed_parameters_hash` | The bound in both forms. In the keyed form the extractor and each game on h make at most 1550r(r + 1)J²Λ passes |
| Theorem 2 | `free_parameters`, `fixed_hash` | The bound, for all parameters that meet `Par.Ok`. The numbers Cd, Cl and Cr bound the games' signed differences and the chance of a collision |
| The measured values | `values_kept` | The extractor's final proof keeps them. In particular it has a statement in a given set no more often than the prover's accepted proof |
| Theorem 2, passes | `passes`, `passes_fixed`, `least_parameters` | The counts for the extractor and for both stages of each game. The page's J, n and n₀ meet `Par.Ok` |
| The time of a pass | `clock_steps` | For every tail, the start takes 2T clock steps and a pass 2T + L. This gives the times of the extractor and of both stages of each game, in both forms |
| The games | `games_valid`, `digest_games_valid` | They are collapsing games for h and for the digest |
| Corollary 3 | `soundness`, `soundness_bound` | If the extra predicate excludes a witness, the extractor finds none, so each bound is at most 0 at every b up to the prover's chance of acceptance |
| Lemma 2 | `smooth_step` | The three bounds |
| The test | `test_is_walk` | L rotations with nonnegative weights reject with the amplitude that defines the energy |
| Lemmas 4 and 5 | `energy_facts` | Lemma 5 for every prover, part (c) with the earlier challenges fixed as well. Lemma 4 is `potential` and `clock_confined`, for projectors with the relations that its proof uses |

The cost c of a clock step, the compressed oracle and quantum RAM are argued on the page. Lemma 6 is not used: the advantages are parameters of the bounds.

## Evidence that the statements are not empty

The instances have one setup value. Their provers read cells, and `out` builds the proof from the answers.

- `page_numbers`, `worked_example`: at r = 2, g = 12, b = 0.45, at least 2⁶⁰ queries and the page's e, the term in e of Theorem 1 is below 0.132. In the worked example, with r·Cd/b at most 0.02, the terms without h sum to at most 0.835, and the extractor makes fewer than 2^35.8 passes.
- `merkle_meets`, `honest_accept`, `honest_extraction`: a binary Merkle tree with one round meets the hypotheses. Under any tree hash, and a digest that separates the nonces, the honest prover fails only if all its nonces fail the grinding check. At depth 40 or more, g = 8 and 256 nonces it is accepted with probability at least 1/2, and the extractor finds a witness for at least 0.4 of its accepted proofs. The proof applies Theorem 1, whose terms for the hashes vanish here.
- `two_rounds`, `worked_instance`: a format with two rounds, one tree and grinding in both rounds meets the hypotheses. A statement sets two tests for the leaf at each position, the first challenge picks one of them, and the second picks the t positions to open. A witness passes one test at more than θ positions, the honest prover's leaves pass both tests everywhere, and the error is (θ/2^d)^t. At depth 16, θ = 19,005, 70 openings, g = 12, 2¹⁷ nonces a round, 2⁶⁰ queries and the parameters of the worked example, under any tree hash and a digest that separates the prover's own messages, the honest prover is accepted with probability at least 0.45, and Theorem 2 gives 0.16. This prover reads all its 2³⁵ points without adapting, and its tree has one root and unsalted leaves, so k = 17.
- `error_needed`: let the tests ask for preimages of public targets under a function that misses a value. Then some statement has no witness, and every choice of bad sets and extractor for this verifier has errors that sum to at least (θ/2^d)^t.
- `worked_meets`, `fixed_meets`: for preimages under any function, with a concrete digest and parameters there, the hypotheses of Theorem 2 hold together in both forms, passes and tails exist, and both forms give 0.16. At the parameters of Theorem 1, its hypotheses hold together too, and both forms give 0.36.
- `success_fills`, `distinct_meets`: in that format a success needs a table with the 70 opened positions and more than θ entries that pass the test. The hypothesis on the digest holds for a digest that has collisions.
- `binding_prover`, `injective_hashes`: the terms for the hashes vanish for a prover with one path for each position and one message for each digest, however many collisions the hashes have, and for every prover if the hashes are injective.
- `broken_tree`, `broken_digest`: with challenges of 40 bits or more and no grinding, under a constant tree hash or a constant digest, one query wins on a false statement, and the terms for that hash are at least 0.4.
- `guess_accept`, `drop_grinding`, `drop_checks`: each nonce wins on a false statement with probability 2^(−g)e, with probability e if grinding is not checked, and always if g = 0 and the paths or the digests are not checked.
- `guess_meets`: at depth 40, g = 8 and 256 nonces, the prover that guesses meets the hypotheses of `soundness_bound` at b = 1/2, and is accepted with positive probability.
- `reader_accept`, `flags_count`, `superposed_query`: the oracle is a uniform function, the budget counts the set flags, and one query in superposition gives the parity of two cells.
- `passes_bind`, `steps_bind`: a program without a pass depends neither on the prover nor on the hashes, and n passes tell two ε-close pairs apart by at most 2nε. The same bound holds for n clock steps, and a clock step is one step or its inverse.

## Differences from the page

- Rounds are numbered from 0, and n₀ is C. All rounds have one set of challenges, and ctx is part of the encoding.
- A proof holds a path for every position, and only those that the verifier reads are checked. The opened positions are computed from the transcript and the opened symbols, and the points from the statement and the digests.
- The sets Bad depend on the statement, the direct data, the strings and the earlier challenges. On accepted proofs these fix the point.
- A step may name any register as its query register.
- The clock operator is written in the frame of time T₀. The circuits of `clock_steps` run in real time. The tail is any list of T − T₀ unitaries that leaves Π_b in a flag.
- An epoch takes 2n + 2n₀ passes, where the page allows 2n + 4n₀, and a pass takes 2T + L clock steps, where it allows 3T + L.
- In the fixed form every try samples the setup value and prepares the initial state afresh and for free. For a basis state this is the page's prover without advice.
