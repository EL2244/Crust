import Glaze.Game.Quantum.At228.Quantum.Statement.Closed
import Glaze.Game.Quantum.Proof.Rate
import Glaze.Game.Fixed.Series
/-! # The sum with all choices made -/
noncomputable section
namespace Glaze.Game.At228.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest _root_.Quantum OnEngine

attribute [local irreducible] OnWire.forgery allAdvantages hardnessBy advantageRoot Summed in
theorem closedSummed_of (sum : ShortSummed) : ClosedSummed := by
  intro reciprocal root start ρ row L Qa Qs a s Γ n P oneKey C R Qr Φ r U j Z V _ ν 𝒜 q d h l m sub cnt mail hq hd hh hl hm hQr hr tag A
  have cap : (Numbers.proved Qa Qs 0 0).total ≤ 2 ^ 180 := by simp only [Numbers.proved, Numbers.total]; omega
  obtain ⟨x, one, le, sp⟩ := written_specified row L a s cap
  have meets : P.Meets (2⁻¹ ^ 44) := Fixed.Meets.mono (Fixed.Main.codeMeets ρ row reciprocal root start) (by positivity) Fixed.finer
  exact Game.Quantum.Summed.rate (n := n) (zero_le_one.trans one) le (by positivity)
    (sum Γ P oneKey 256 C R { Numbers.proved Qa Qs 0 0 with R := x } Qr Φ r U j Z V ν 𝒜 q d h l m sub cnt mail rfl meets
      ⟨⟨sp, le.trans (by norm_num), tag⟩, hQr, hr, hd, hh, hl, hm, Nat.zero_le _⟩ le_rfl hq)

end Glaze.Game.At228.Quantum.Tossing
