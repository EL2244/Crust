import Pingo.Relation.Statement.Entries
import Pingo.Relation.Statement.Equations
import Pingo.Relation.Statement.Sound
import Pingo.Relation.Statement.Joins

/-! # Pingo: the relation that a score must meet

The two main claims are `Sound`, Lemma 2 (a) of `proofs/pingo.md`, and `Cheaters`, Lemma 8 (a).

* `Entries`: the 311 entries, `κ` and the bit sums, their integer masks and lengths, and why lengths bound entries.
* `Equations`: the 37 equations over any commutative ring, and their weighted sum as one inner product `⟨X, Y⟩ = Z` that is affine
  in the shared values.
* `Sound`: from the equations modulo the prime to the integers and to the real form of the score, the set of scores that a cheater
  can prove, and the extreme scores. Its head lists the premises, what a cheater stays free to choose, and what is left out.
* `Joins`: the system that the folding reads, the true ends of the shells, the allowed scores in closed form, and the window.

Letters: in Lean `r` is a row and `P` the public values of a proof. In the comments `r` is a mask or the rank, as in `proofs/pingo.md`, and
`f` is the bound on corrupt signers or the element `c* c κ`. -/
