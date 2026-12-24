import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Joined.Proof.Engine.Defs
-- A copy of `Glaze.Joined.Proof.Engine.Drawn` at the constants of ML-DSA-87.
/-! # The pool in a session of the engine: the distribution of a coin -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Finset hiding image
open Moulin (Fp)
attribute [local irreducible] combIntegers shortComb

/-- Bits, from the lowest, as an index of the comb. -/
def indexOf (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) := (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv
theorem indexOf_val {m : ℕ} (z : Fin m → Bool) : (indexOf m z).val = ∑ i, if z i then 2 ^ i.val else 0 := by
  refine (finFunctionFinEquiv_apply _).trans (sum_congr rfl fun i _ => ?_)
  show (finTwoEquiv.symm (z i)).val * _ = _
  cases z i <;> simp [finTwoEquiv]

/-- **The distribution** of the coin on uniform bits. -/
theorem drawn (L : Line) : (Common.unif _).map (coinOf L.chain L.far (L.comb ≠ 64)) = L.coin.map fun E => (E.1 : Score) := by
  have key : ∀ w : Bool, w = decide (L.comb ≠ 64) → (Common.unif _).map (coinOf L.chain L.far w) = L.coin.map fun E => (E.1 : Score) := by
    intro w hw
    refine ext_mean fun g => ?_
    simp only [Line.coin, mean_map, mean_bind', mean_pure', mean_unif_prod]
    refine congrArg _ (funext fun bits => ?_)
    cases w
    · have h : L.comb = 64 := by simpa using hw
      rw [Line.tooth, if_pos h, mean_map]
      simp only [mean_bind', mean_pure']
      refine .trans ?_ (mean_unif_congr (indexOf 6) _)
      refine congrArg _ (funext fun z => ?_)
      simp only [coinOf, indexOf_val]
      rfl
    · have h : ¬ L.comb = 64 := by simpa using hw
      rw [Line.tooth, if_neg h, mean_map]
      simp only [mean_bind', mean_pure']
      refine .trans ?_ (mean_unif_congr (indexOf 7) _)
      refine congrArg _ (funext fun z => ?_)
      simp only [coinOf, indexOf_val]
      rfl
  exact key _ rfl

end Glaze.Game.Joined.OnEngine
