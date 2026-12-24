import Glaze.Finer.Game.Proof.Fixed.Top
import Glaze.Finer.Game.Statement.Series
-- A copy of `Glaze.Game.Proof.Fixed.Code` for cells of 11 bits and more signers.
/-! # The bound in print for the programs of the code -/
namespace Glaze.Game.Fixed

theorem codeMeets_of (hM : ProgramsMeet) (hS : SeriesSharp) : CodeMeets := fun ρ row reciprocal root start =>
  hM ρ row _ (hS ρ row reciprocal root start)

theorem codePrinted_of (hP : SampledPrinted) (hM : CodeMeets) : CodePrinted := by
  intro ρ Δ rules heavy reciprocal root C start P
  have meets (row : ρ ∈ rows) := hM ρ row reciprocal root start
  obtain ⟨a, b⟩ := hP ⟨ρ, .spec, Δ, rules, heavy⟩ P C
  exact ⟨fun n Qr U j A sp => a (Meets.mono (meets sp.row) (by positivity) finer) n Qr U j A sp,
    fun few n Qr U j A sp => b (meets sp.row) few n Qr U j A sp⟩

end Glaze.Game.Fixed
