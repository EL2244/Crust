import Glaze.Vole.Statement.Figures
import Glaze.Vole.Statement.Columns
import Glaze.Vole.Statement.Batch
/-! # Glaze with proofs by vector OLE

These files hold the steps that are new in proofs/glaze-vole.md, each alone and over ideal parts below it.
* `Relation`: Table 1 and Lemma P1, the laws modulo `P` and what they say of integers.
* `Columns`: the counts and sets in Lemma P2, for a start and for a run, the simulated view of a start, and the uniform sums of a run.
* `Batch`: Lemma P3, as identities toward a corrupt prover and as a game toward a corrupt verifier, and the step to LPN in the proof of Theorem 2.
* `Chain`: Lemma P4 (c), the keys of a chain.
* `Check`: Lemma P6, with soundness as a game over chains of stores.
* `Figures`: fields, codes, the sums in the proof of Lemma P5 and soundness on the relation at the caps.

**Left out.** No claim joins these steps, none speaks of signatures, and none defines the functionality of a store or says that the steps realise it. Lemmas P4
(a), (b), P5, P7 and P8, Theorems 1 and 2, Tables A to E, the rules S1 to S5 as steps of parties, base transfers, trees as hashes, links and tags, and the
chance of an honest failure have no form here. They stand in proofs/glaze-vole.md, with Lemma P4 for chains of any length in proofs/glaze-vole-steps.md and base
transfers in proofs/nunatak-ot.md. No claim fixes the weight of the noise or prices it. Adversaries are classical and corrupt at the start, draws are
exact and time is not counted. -/
