import LowerBounds.Reject.Talk.Proof.Fixed
/-! # The bound for plain protocols -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Weights level gain discount rarity)
open scoped ENNReal NNReal

variable {T R n J : ℕ} {D Ω Msg : Type} [MeasurableSpace D] [MeasurableSpace Ω]

theorem Plain.pass_le_one {P : Plain T R n J D Ω Msg} (hP : P.Ok) : P.pass ≤ 1 := by
  have := hP.1.1
  have := Setting.prob_play hP.1
  exact (lintegral_mono fun d => prob_le_one).trans (by simp)

theorem manyChallenges_holds : ManyChallenges := by
  intro T R n J D Ω Msg _ _ _ P τ ε b₀ K κ w hP h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hT1 : 0 < 1 - T * x := sub_pos.2 hTx
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · simp [Plain.pass]
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have h1 : P.pass ≤ 1 := Plain.pass_le_one hP
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact h1.trans (ENNReal.one_le_ofReal.2 (by simpa using hJ1))
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hx1 : 0 < 1 - x := by nlinarith
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine h1.trans (ENNReal.one_le_ofReal.2 (one_le_mul_of_one_le_of_one_le hJ1 ?_))
    rw [one_le_div hT1, neg_zero, exp_zero]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div hx1).2 (by linarith)))
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hL := Gauss.level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ j, 0 ≤ P.gauss.kept j τ K κ w := fun j => by
    have := P.gauss.inverse_nonneg j hτ hw
    unfold Gauss.Model.kept; positivity
  choose G hG herr using hk
  set lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 with hlam
  have hl' : lam * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [hlam, mul_assoc, this]; field_simp; ring
  have hρ : ∏ j, ENNReal.ofReal ((1 + x / (1 - x)) * P.gauss.kept j τ K κ w) ≤
      ENNReal.ofReal ((exp (-κ) / (1 - x)) ^ T) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
      div_eq_mul_one_div (exp _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (Gauss.Model.prod_kept_le h hτ hw hW hK hκ hκb) (by positivity)
  have := hP.1.1
  have := Setting.prob_play hP.1
  have main := mean_le P.data (univ : Finset (Fin T)) (p := fun d => P.play {x | ∃ tr k, P.Passes d x tr k})
    (fun d => prob_le_one) (err := fun j => P.errorAt j (P.chance j) (G j))
    (fun j _ => Setting.measurable_errorAt hP.1 j (Plain.measurable_chance hP j) (hG j))
    (b := J * (exp (-κ) / (1 - x)) ^ T) (lam := lam) (by positivity) (by positivity) hε.le
    (by rwa [hl', card_univ, Fintype.card_fin]) (fun d => ?_) fun j _ => herr j
  · rw [hl', card_univ, Fintype.card_fin, mul_div_assoc] at main
    exact main
  refine (Plain.pass_at hP h hτ hc hw (Gauss.Model.spread_ne hb hW) hK hκ hκ2 hη hG d).trans (add_le_add_left ?_ _)
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg J), ENNReal.ofReal_natCast]
  exact mul_le_mul_right hρ _

theorem lowerBound_holds : LowerBound := by
  intro T R n D Ω Msg _ _ _ P τ ε b₀ K κ w hP h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb
  simpa only [Nat.cast_one, one_mul] using
    manyChallenges_holds T R n 1 D Ω Msg P τ ε b₀ K κ w hP h hτ hc hw hW hε hk hK hTx hκ0 hκ2 hκb

end LowerBounds.Reject.Talk
