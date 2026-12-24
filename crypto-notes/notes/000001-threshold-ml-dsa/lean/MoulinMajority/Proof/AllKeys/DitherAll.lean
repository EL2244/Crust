import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherAll
import MoulinMajority.Proof.AllKeys.DitherCore
import MoulinMajority.Proof.Reduction.DitherSplit
import MoulinMajority.Proof.Reduction.DitherSwap
open MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.AllKeys
open Moulin.Proof.Chain.Dither (ditherWeight swapWeight unseen stripped one_le_dithered one_le_swapped)
open scoped ENNReal
theorem dithers : Dithers := fun C B => by
  have := Dither.core_le C (fun _ => .real) (fun _ => .split) unseen (fun _ _ _ => stripped) ditherWeight
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_dithered)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fun _ _ _ _ => by simp only [ditherWeight, Nat.sub_sub]) Dither.split_step B
  rwa [ditherWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_dithered)] at this
theorem swaps : Swaps := fun C B => by
  have := Dither.core_le C (fun _ => .set) (fun _ => .first) (fun _ _ _ => stripped) Moulin.Proof.Chain.Dither.drawn swapWeight
    (fun _ _ => one_le_pow₀ (ENNReal.one_le_ofReal.2 one_le_swapped)) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (fun _ _ _ _ => by simp only [swapWeight, Nat.sub_sub]) Dither.swap_step B
  rwa [swapWeight, ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_le_one.trans one_le_swapped)] at this
end MoulinMajority.AllKeys
