import Ml87.Glaze.Groups.Statement.CodeMet
import Ml87.Glaze.Groups.Proof.Fixed.Main
import Ml87.Glaze.Groups.Proof.Check.Main
-- A copy of `Ml87.Glaze.Joined.Witness.CodeMet` for keys on small groups.
/-! # The joined form: the premises on the programs can be met -/
noncomputable section
namespace Glaze.Game.Joined
open Real

theorem codeMet : CodeMet := by
  obtain ⟨reciprocal, root, starts⟩ := Fixed.startsExist
  refine ⟨reciprocal, root, starts, fun ρ row L ok more => ?_⟩
  intro Γ
  have on : Γ.OnLines := (listSound ρ row L ok more _).1
  let Q (t : ℕ) := (Γ.line t).programs ((Γ.line t).series reciprocal root)
  refine ⟨⟨_, _, fun t => (Q t).fix, fun t => (Q t).direction, fun t => (Q t).draw, fun t => (Q t).radius, fun t => (Q t).base, fun t => (Q t).centre, fun t => (Q t).keep,
    fun t => (Q t).score, fun t => (Q t).units⟩, ⟨⟨by positivity, ?_, by positivity⟩, fun t _ => programsMeet _ (on.2 t) _ (seriesSharp _ (on.2 t) _ _ starts), testMeets⟩, rfl⟩
  rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
  exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

end Glaze.Game.Joined
