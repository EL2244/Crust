import Moulin.Proof.Lines.Chain.DitherCore
import Moulin.Proof.Lines.Chain.DitherSplit
import Moulin.Proof.Lines.Chain.DitherSwap
open Common.Hop
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines
namespace Chain
namespace Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal

theorem one_le_dithered : 1 ≤ dithered := by
  have e (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (e _)) (one_le_pow₀ (e _))))
    (le_add_of_nonneg_right (by positivity))
end Dither
open Moulin.Proof.Lines.Chain.Dither
theorem dithers (T : Tools) : Dithers := fun hF C B => by
  have := core_le T C .real .split unseen (fun _ _ _ => stripped) (ditherWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_dithered)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (fun g cls rho A s u => split_step C g cls rho A s u hF) B
  rwa [ditherWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_dithered)] at this
theorem swaps (T : Tools) : Swaps := fun hF C B => by
  have := core_le T C .set .first (fun _ _ _ => stripped) drawn (swapWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_swapped)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (fun g cls rho A s u => swap_step C g cls rho A s u hF) B
  rwa [swapWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_swapped)] at this
end Chain
end Moulin.Proof.Lines
