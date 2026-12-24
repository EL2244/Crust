import Ml87.Pingo.Proof.Base.Relation.Wrap
import Ml87.Pingo.Proof.Base.Scores.Rounding
import Ml87.Pingo.Rate.Statement.Shape
-- A copy of `Pingo.Rate.Proof.Program`, cut to what is used here.
/-! # Bounds on the constant `ϖ` -/
noncomputable section
namespace Pingo.Rate
open Coin

theorem varpi_mem : 6050800 ≤ varpi ∧ varpi ≤ 6051200 := by
  have hδ := Scores.Proof.delta_mem
  rw [varpi, le_div_iff₀ Scores.Proof.delta_pos, div_le_iff₀ Scores.Proof.delta_pos]
  constructor <;> linarith [hδ.1, hδ.2]
end Pingo.Rate
