import Graupel.Proof.Delivery.HintPlan
import Graupel.Proof.Delivery.IdealX
/-! # Graupel: the bound on the hint as a factor of the ideal game -/
noncomputable section
namespace Graupel.Luck.Hint
open Classical Finset Function Common Graupel.Live
open scoped BigOperators ENNReal

theorem unif_pair {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    ((unif α).bind fun a => (unif β).map fun b => (a, b)) = unif (α × β) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a (fun a' ha' => by
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun b' => by simp [Prod.mk.injEq, Ne.symm ha'], mul_zero]),
    PMF.map_apply, tsum_eq_single b (fun b' hb' => by simp [Ne.symm hb'])]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, if_true, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
theorem outer_not {Ω : Type} [Fintype Ω] [Nonempty Ω] (P : Ω → Prop) :
    (unif Ω).toOuterMeasure {x | ¬ P x} = .ofReal (1 - 𝔼 x, ind (P x)) := by
  have pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have e : 1 - 𝔼 x, ind (P x) = (Fintype.card {x | ¬ P x} : ℝ) / Fintype.card Ω := by
    have : ∑ x, ind (¬ P x) = (Fintype.card {x | ¬ P x} : ℝ) := by
      rw [Fintype.card_ofFinset, card_filter, Nat.cast_sum]
      exact sum_congr rfl fun x _ => by by_cases h : P x <;> simp [ind, h]
    rw [← this, ← Fintype.expect_eq_sum_div_card, ← Fintype.expect_const (ι := Ω) (1 : ℝ), ← expect_sub_distrib]
    exact expect_congr rfl fun x _ => by by_cases h : P x <;> simp [ind, h]
  rw [e, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.ofReal_div_of_pos pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem factor_of {n : ℕ} {L κ : ℝ} (h : Hinted n L κ) : Ideal.HintFactor0 n (Typical L) (1 - κ) :=
  fun S s c y ne few _ good typ => by
    have := outer_not fun x : Mat × (Party → Point) => weight (responseClear S x.1 s y x.2 0 c).h ≤ 55
    simp only [not_le] at this
    rw [Ideal.padLaw, unif_pair, this]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (h S s c y ne few good typ) 1)
theorem Hinted.mono {n : ℕ} {L κ κ' : ℝ} (h : Hinted n L κ) (le : κ' ≤ κ) : Hinted n L κ' :=
  fun S s c y ne few good typ => le.trans (h S s c y ne few good typ)
end Graupel.Luck.Hint
