import Graupel.Proof.RangeUnion
import Graupel.Proof.RangeWitBase
noncomputable section
namespace Graupel.Reshare.Range
open Classical Finset
open scoped ENNReal

theorem ones_ne {n : ℕ} : (fun _ => 1 : Fin (n + 1) → ZMod Graupel.Q) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
theorem exact_chance : chance (weights 1) (Vanishes (fun _ => (1 : ZMod Graupel.Q)) 0) = 1 / 256 := by
  refine le_antisymm (exact_once rough_Q6 _ ones_ne _) ?_
  have e := chance_each 1 (fun _ => weight) fun _ r => r = 0
  rw [Fin.prod_univ_one, chance_point (by norm_num)] at e
  exact e.ge.trans (chance_mono _ fun rho _ h => by simp [Vanishes, inner, h 0])
theorem exactMet : ExactMet := ⟨ones_ne, byte_eq ▸ exact_chance, by
  have := chance_each 40 (fun _ => weights 1) fun _ => Vanishes (fun _ => (1 : ZMod Graupel.Q)) 0
  rw [prod_const, card_univ, Fintype.card_fin, exact_chance, bytes_eq] at this
  exact this⟩

theorem smallerConstant : SmallerConstant := fun h => by
  have := (h Graupel.Q Q6_ge 2 tight tightBeta).resolve_left tight_not_short
  rw [tight_chance] at this
  exact this.not_gt (by
    simpa using rpow_lt_div 65 4096 299 50 (e := -5.98) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))
theorem ownVector : OwnVector := ⟨tight_not_short, fun l rho => -inner (rho l) tight, chance_eq_one _ fun rho _ l => by
  rw [Passes, add_neg_cancel]; exact under_zero (by norm_num)⟩
theorem smallPrime : SmallPrime := by
  have : NeZero (251 * Graupel.Q) := ⟨by rw [Q6_eq]; norm_num⟩
  refine ⟨fun _ => Graupel.Q, 128 * Graupel.Q, fun h => ?_, ?_⟩
  · exact absurd ((ZMod.natCast_eq_zero_iff _ _).1 (congrFun h 0)) (by decide +kernel)
  · have hv : ((251 : ℕ) : ZMod (251 * Graupel.Q)) * Graupel.Q = -(0 : ℕ) := by rw [← Nat.cast_mul, ZMod.natCast_self]; simp
    refine lt_of_lt_of_le ?_ (one_class hv (· = 0) (fun t _ => by simp) (by norm_num))
    rw [chance_class 251 2 (by decide +kernel)]
    simpa using rpow_lt_div 2 256 8 1 (e := -8) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)

end Graupel.Reshare.Range
