import Moulin.Proof.Chain.DitherCore
import Moulin.Proof.Chain.DitherSplit
import Moulin.Proof.Chain.DitherSwap
open Common.Hop
noncomputable section
namespace Moulin.Proof
namespace Chain
namespace Dither
open Classical Function Shared.Games Common Moulin.Proof.Box
open scoped ENNReal

theorem one_le_dithered : 1 ≤ dithered := by
  have e (x : ℝ) : 1 ≤ 1 + (2 : ℝ) ^ x := le_add_of_nonneg_right (by positivity)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (e _)) (one_le_pow₀ (e _))))
    (le_add_of_nonneg_right (by positivity))
end Dither
open Moulin.Proof.Chain.Dither
theorem dithers (T : Tools) : Dithers := fun C B => by
  have := core_le T C .real .split unseen (fun _ _ _ => stripped) (ditherWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_dithered)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (split_step C) B
  rwa [ditherWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_dithered)] at this
theorem swaps (T : Tools) : Swaps := fun C B => by
  have := core_le T C .set .first (fun _ _ _ => stripped) drawn (swapWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_swapped)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (swap_step C) B
  rwa [swapWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_swapped)] at this
end Chain
end Moulin.Proof
