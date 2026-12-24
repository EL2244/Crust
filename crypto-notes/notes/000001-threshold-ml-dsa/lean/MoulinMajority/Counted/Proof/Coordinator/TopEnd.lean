import MoulinMajority.Counted.Proof.Coordinator.TopKem
import MoulinMajority.Counted.Proof.Coordinator.TopLend
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Nothing)
open MoulinMajority.OnBytes (End)

def scale (n : ℕ) (l : Lin) : Lin := ⟨n * l.a, n * l.b, n * l.t, n * l.z⟩
theorem scale_at (n : ℕ) (l : Lin) (π g ζ : ℕ) : (scale n l).at π g ζ = n * l.at π g ζ := by simp only [scale, Lin.at]; ring
theorem wide_le (x : Caps) : x.B + 2 ^ 30 ≤ bits x := by simp only [bits, Counted.bits]; omega
def lastLins (P : KemPrices) : Lins := ⟨.zero, .zero, .zero, oraOver P⟩
abbrev winCode : _root_.Cost.Code := .comp .snd (.comp .fst .snd)
end MoulinMajority.Counted.Cheaters
