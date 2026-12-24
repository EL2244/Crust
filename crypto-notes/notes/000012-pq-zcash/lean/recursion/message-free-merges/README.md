# Merging lattice proofs without a message

`PlantedWalk.lean` checks separate steps from [the page of the same name](../../../notes/recursion/message-free-merges.md). There an extractor reruns a prover and interpolates the evaluations that one leaf reveals. To show that the evaluations are consistent, the proof draws a random parity check and walks it through Horner's rule, one coefficient at a time. The Lean covers the algebra and the finite probability in that argument.

**The parity check (Theorem 1).** `Walk.dual_eq` describes the parity checks of the code of honest evaluations. Over a finite field $F$, with distinct evaluation points at least as many as each polynomial's coefficients, `Walk.pz_out` shows that values outside the code pass a random check with probability exactly $1/|F|$. `Walk.fail_le` turns this into the bound that the proof uses, for a check whose first stage is drawn independently of the runs.

**The walk (Theorem 1).** `Walk.step` and `Walk.Data.inv_step` carry the invariant from one coefficient to the next. `Walk.chain_gen` and `Walk.chain` add up the chain of hybrids, and take the cost of each change of key and the merge error as hypotheses. For a single polynomial, `Walk.honestData` is the walk of an honest prover, and `Walk.honest` shows that, when its weights form a parity check, it is good at every step and meets the conditions at both ends. `Walk.merge_error_needed` is a walk whose values fail the parity check while it meets the conditions at both ends, so the chain needs its merge error.

**Undoing a merge (Lemmas 4 and 5).** `Walk.line_step` is the Lean form of Lemma 4, stated over any commutative ring, with $`R_{*}`$ and its reductions replaced by two ring maps, the second into a field. `Walk.gcd_step` is one step of Lemma 5, whose bound on the merge error is proved on paper. It says that if two integer challenges cancel the same factor of a denominator in lowest terms, then they are congruent modulo that factor.

Decoding, planting, rewinding, Module-LWE and the distribution of the challenges are not modeled. Where the walk needs them, they enter as abstract random variables and as hypotheses.

Some names differ from the page's.

| Lean | Page |
|-|-|
| `cc`, `nn` | $\gamma_J$, $`\hat{\gamma}_J`$ |
| `chi` | $`\psi'_J`$ |
| `v` | $\xi$ |
| `Data.D`, `Data.Dchi`, `Data.U` | The decrypted values $`\mathsf{A}_J`$, $\mathsf{A}'$, $`\mathsf{B}_J(k)`$ |
| `Data.C` | The event that the family of runs is good |
| The range of `Ev` | The code $\mathcal{C}$ |
