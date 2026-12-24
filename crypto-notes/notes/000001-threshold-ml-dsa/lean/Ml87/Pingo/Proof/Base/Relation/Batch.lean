import Ml87.Pingo.Statement.Base.Relation
-- A copy of `Pingo.Relation.Proof.Batch`, cut to what is used here.
/-! # The squared length of the key is that of `κ c` plus the square of the pad -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores
variable {R : Type} [CommRing R]

theorem sum_key (P : Public) (s : Shared R) : ∑ i, s.key P i ^ 2 = ∑ k, s.kc P k ^ 2 + s.later .pad ^ 2 := by
  rw [Fin.sum_univ_castSucc]; simp only [Shared.key, Fin.snoc_castSucc, Fin.snoc_last]

end Pingo.Relation
