import Graupel.Proof.RoundTable
import Graupel.Proof.TwoFloodHop
import Graupel.Proof.TwoRoundSpec
namespace Graupel.Proof.Two.Flood
export Graupel.Proof.Flood (HopAt)
end Graupel.Proof.Two.Flood
namespace Graupel.Proof.Two.Round
export Graupel.Proof.Round (met)
export Graupel (tableSampler)
end Graupel.Proof.Two.Round
noncomputable section
namespace Graupel.Proof.Two.Round
open Classical Finset Graupel.Proof.Games Common Real Graupel.Proof.Two.Flood
open Graupel.Proof.Games.Engine (Near)
open scoped ENNReal

theorem hopTextAt {T H : ℕ} {L : ℝ} (h : HopAt (SmudgeStep.cap T) T H L) : HopTextAt T H L :=
  fun N _ Q σ α R g p fin s a => h tableSampler N Q σ α R g p fin s a met
theorem hopText : HopText := ⟨fun T H hT => hopTextAt (hop T H hT), hopTextAt sized.1,
  hopTextAt ((hop 25 _ (by norm_num)).mono totals.2.1), hopTextAt sized.2⟩
end Graupel.Proof.Two.Round
