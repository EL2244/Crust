import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Model.Bytes.MixedQueries
import MoulinHelped.Model.MacField
open MoulinMajority
noncomputable section
namespace MoulinHelped.OnBytes
open Classical Finset Shared.Games Moulin.Proof MoulinHelped _root_.Real
open Common (Gains)
set_option exponentiation.threshold 6000

theorem mixed_under (q d h s : ℕ) : (Mix.mixed q d h).under id s = Mix.mixed q d (h + s) := by
  simp only [Mix.mixed, Gains.quantum, Gains.under, id]
  congr 1 <;> funext k n <;> push_cast <;> simp only [mul_add, add_assoc, add_comm ((k : ℝ) * s)]
theorem counted_under (q s : ℕ) : (Gains.counted q).under id s = Gains.counted (q + s) := by
  simp only [Gains.counted, Gains.under, id]
  congr 1 <;> funext k n <;> push_cast <;> simp only [mul_add, add_assoc, add_comm ((k : ℝ) * s)]

theorem root_le {a b : ℝ} (b0 : 0 ≤ b) (h : a ≤ b ^ 2) : √a ≤ b := (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq b0)

end MoulinHelped.OnBytes
