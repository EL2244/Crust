import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
-- A copy of `Pingo.Relation.Statement.Sound`, cut to what is used here, with no constant changed.
/-! # An integer vector as a real one

This is a tool for the proof of `Game.SpecNearHaar`, and no claim of Glaze reads it, while those of `Ml87/Pingo` do. -/
noncomputable section
namespace Pingo.Relation

/-- An integer vector as a real one. -/
def real {n : ℕ} (v : Fin n → ℤ) : Glaze.Vec n := WithLp.toLp 2 fun i => (v i : ℝ)

end Pingo.Relation
