import LowerBounds.Reject.Talk.Split.Statement
import LowerBounds.Reject.Talk.Proof.Bound
/-! # The bound under a chosen split

The bound at fixed data holds for each value of the coin, with the errors as they fall, and the mean is taken last. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Split
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

theorem lowerBound_holds : LowerBound := by
  intro T R n J A D Ω Msg _ _ _ _ μ _ P τ ε K κ b₀ w hQ hτ hε hk hK hTx hκ0 hκ2
  have hP := fun a => (⟨(hQ a).1, (hQ a).2.1, (hQ a).2.2.1, (hQ a).2.2.2.2.1⟩ : _ ∧ _ ∧ _ ∧ _)
  have hw := fun a => (hQ a).2.2.2.1
  have hκb := fun a => (hQ a).2.2.2.2.2
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hT1 : 0 < 1 - T * x := sub_pos.2 hTx
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [pass, Plain.pass]
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hp1 : ∀ a, (P a).pass ≤ 1 := fun a => Plain.pass_le_one (hP a).1
  have h1 : pass μ P ≤ 1 := (lintegral_mono hp1).trans (by simp)
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact h1.trans (ENNReal.one_le_ofReal.2 (by simpa using hJ1))
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx1 : 0 < 1 - x := by nlinarith
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine h1.trans (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hJ1 ?_))
    rw [one_le_div hT1, neg_zero, exp_zero]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div hx1).2 (by linarith)))
  have hb : ∀ a, b₀ a ≠ 0 := fun a h0 => by have := hκb a; rw [h0] at this; simp at this; linarith
  have hL := Gauss.level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ a j, 0 ≤ (P a).gauss.kept j τ K κ (w a) := fun a j => by
    have := (P a).gauss.inverse_nonneg j hτ (hw a)
    unfold Gauss.Model.kept; positivity
  choose G hG hm herr using hk
  set lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 with hlam
  have hl' : lam * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [hlam, mul_assoc, this]; field_simp; ring
  have hρ : ∀ a, ∏ j, ENNReal.ofReal ((1 + x / (1 - x)) * (P a).gauss.kept j τ K κ (w a)) ≤
      ENNReal.ofReal ((exp (-κ) / (1 - x)) ^ T) := fun a => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept a j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
      div_eq_mul_one_div (exp _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (Gauss.Model.prod_kept_le (hP a).2.1 hτ (hw a) (hP a).2.2.2 hK hκ (hκb a)) (by positivity)
  have main := mean_le μ (univ : Finset (Fin T)) (p := fun a => (P a).pass) hp1
    (err := fun j a => (P a).simError j ((P a).chance j) (G j a)) (fun j _ => hm j)
    (b := J * (exp (-κ) / (1 - x)) ^ T) (lam := lam) (by positivity) (by positivity) hε.le
    (by rwa [hl', card_univ, Fintype.card_fin]) (fun a => ?_) fun j _ => herr j
  · rw [hl', card_univ, Fintype.card_fin, mul_div_assoc] at main
    exact main
  obtain ⟨ho, h, hc, hW⟩ := hP a
  have := ho.1.1
  have me := fun j => Setting.measurable_errorAt ho.1 j (Plain.measurable_chance ho j) (hG j a)
  refine (lintegral_mono (Plain.pass_at ho h hτ hc (hw a) (Gauss.Model.spread_ne (hb a) hW) hK hκ hκ2 hη
    (G := fun j => G j a) fun j => hG j a)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun j _ => (me j).const_mul _]
  refine add_le_add ?_ (sum_le_sum fun j _ => (lintegral_const_mul _ (me j)).le)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
  exact mul_le_mul_right (hρ a) _

end LowerBounds.Reject.Talk.Split
