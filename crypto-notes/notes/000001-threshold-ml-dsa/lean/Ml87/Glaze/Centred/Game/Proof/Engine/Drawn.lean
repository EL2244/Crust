import Ml87.Glaze.Centred.Game.Proof.Engine.Defs
import Ml87.Glaze.Common.Tools.Mean
-- A copy of `Glaze.Centred.Game.Proof.Engine.Drawn` at the constants of ML-DSA-87.
/-! # The pool on the engine: the distribution of a coin -/
noncomputable section
namespace Glaze.Game.OnEngine
open Common hiding Vec
open Finset hiding image
open Moulin (Fp)
attribute [local irreducible] combIntegers

/-- The field of the engine is the field of scores. -/
def toScore : Fp ≃+* Score := ZMod.ringEquivCongr (by norm_num)
theorem val_eq_toScore (x : Fp) : ((ZMod.val x : ℕ) : Score) = toScore x := by
  rw [← ZMod.ringEquivCongr_val (show Moulin.P = prime by norm_num) x, ZMod.natCast_zmod_val]; rfl

/-- Seven bits, from the lowest, as an index of the comb. -/
def indexOf : (Fin 7 → Bool) ≃ Fin 128 := (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv
theorem indexOf_val (z : Fin 7 → Bool) : (indexOf z).val = ∑ i : Fin 7, if z i then 2 ^ i.val else 0 := by
  refine (finFunctionFinEquiv_apply _).trans (sum_congr rfl fun i _ => ?_)
  show (finTwoEquiv.symm (z i)).val * _ = _
  cases z i <;> simp [finTwoEquiv]

theorem drawn : Drawn := fun ρ => ext_mean fun g => by
  simp only [Row.values, Row.coin, mean_map, mean_bind', mean_pure', mean_unif_prod]
  refine congrArg _ (funext fun bits => ?_)
  rw [← mean_unif_congr indexOf]
  refine congrArg _ (funext fun z => ?_)
  rw [← mean_unif_congr (Equiv.piCongrRight fun _ : Fin 4 => toScore.toEquiv)]
  refine congrArg _ (funext fun μ => ?_)
  rw [← mean_unif_congr (Equiv.piCongrRight fun _ : Fin 3 => toScore.toEquiv)]
  refine congrArg _ (funext fun Δ => ?_)
  simp only [coinOf, val_eq_toScore, indexOf_val]
  rfl

end Glaze.Game.OnEngine
