import Moulin.Proof.Chain.DitherAll
import MoulinMajority.Proof.Reduction.DitherCore
import MoulinMajority.Proof.Reduction.DitherSplit
import MoulinMajority.Proof.Reduction.DitherSwap
open Common.Hop
noncomputable section
namespace MoulinMajority
namespace Reduction

open Moulin.Proof Moulin.Proof.Chain Common
open Moulin.Proof.Chain.Dither hiding core_le split_step swap_step
open MoulinMajority.Reduction.Dither
open scoped ENNReal
theorem dithers (T : Tools) : Dithers := fun C B => by
  have := core_le T C .real .split unseen (fun _ _ _ => stripped) (ditherWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_dithered)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (split_step C) B
  rwa [ditherWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_dithered)] at this
theorem swaps (T : Tools) : Swaps := fun C B => by
  have := core_le T C .set .first (fun _ _ _ => stripped) drawn (swapWeight C)
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_swapped)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (swap_step C) B
  rwa [swapWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_swapped)] at this
end Reduction
end MoulinMajority
