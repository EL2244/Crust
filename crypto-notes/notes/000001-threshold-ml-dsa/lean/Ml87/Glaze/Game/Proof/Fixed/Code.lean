import Ml87.Glaze.Game.Proof.Fixed.Top
import Ml87.Glaze.Game.Statement.Series
-- A copy of `Glaze.Game.Proof.Fixed.Code` at the constants of ML-DSA-87.
/-! # The bound in print for the programs of the code -/
namespace Glaze.Game.Fixed

theorem codeMeets_of (hM : ProgramsMeet) (hS : SeriesSharp) : CodeMeets := fun ρ row reciprocal root start =>
  hM ρ row _ (hS ρ row reciprocal root start)

theorem codePrinted_of (hP : SampledPrinted) (hM : CodeMeets) : CodePrinted := by
  intro ρ Δ rules heavy reciprocal root C start Γ P
  have meets (sized : Δ.OnRows) : P.Meets (2 ^ (-44.4 : ℝ)) := fun t _ => hM _ (sized t) reciprocal root start
  obtain ⟨a, b⟩ := hP Γ P C
  exact ⟨fun n Qr U j A sp => a (fun t u => Meets.mono (meets sp.sized t u) (by positivity) finer) n Qr U j A sp,
    fun few n Qr U j A sp => b (meets sp.sized) few n Qr U j A sp⟩

end Glaze.Game.Fixed
