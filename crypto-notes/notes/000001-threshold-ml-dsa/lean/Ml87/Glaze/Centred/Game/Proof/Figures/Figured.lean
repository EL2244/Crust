import Ml87.Glaze.Centred.Game.Proof.Figures.Cover
import Ml87.Glaze.Centred.Game.Proof.Figures.Inversion
import Ml87.Glaze.Centred.Game.Proof.Premises.Masses
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
-- A copy of `Glaze.Centred.Game.Proof.Figures.Figured` at the constants of ML-DSA-87.
/-! # The four figures from their parts -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Prem
open Finset hiding image
open scoped ENNReal

theorem lintegral_exp_cover (b t : ℝ) (n : ℕ) :
    ∫⁻ y, .ofReal (exp (t * ∑ i, y i)) ∂(Measure.pi fun _ : Fin n => cover b) = .ofReal (coverMgf b t ^ n) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_sum _ n (integrable_exp_cover b t)) (.of_forall fun _ => (exp_pos _).le)]
  simp only [mul_sum, exp_sum]
  rw [integral_fintype_prod_eq_pow (fun y : ℝ => exp (t * y)), Fintype.card_fin, coverMgf]

variable {R : Rotation} {ρ : Row} {b : ℝ}
/-- The exponential moments of the cheaters' extreme totals. -/
theorem mean_exp_le (hc : Covered) (hR : R.NearHaar) (hρ : ρ ∈ rows) (hb : 4101 / 4096 * ρ.B ≤ b) (C : Finset (Party ρ))
    (e : Party ρ → Option Entry) (c : Chal) {s γ : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) :
    mean (tossed ρ R) (fun ω => ind (Provable C e ω c) * .ofReal (γ * exp (s * (most C e ω c * unit)))) ≤
      .ofReal (γ * (exp (-(s * (ρ.B ^ 2 / 2))) * coverMgf b s) ^ #C) ∧
    mean (tossed ρ R) (fun ω => ind (Provable C e ω c) * .ofReal (γ * exp (s * -(least C e ω c * unit)))) ≤
      .ofReal (γ * (exp (s * (ρ.B ^ 2 / 2)) * coverMgf b s) ^ #C) := by
  obtain ⟨h1, h2⟩ := hc R hR ρ hρ b hb C e c _ (tame_exp hs)
  rw [lintegral_exp_cover] at h1 h2
  constructor
  · rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h1 _)
    rw [← mean_mul]
    refine congrArg _ (funext fun ω => ?_)
    rw [mul_left_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul, mul_assoc, ← exp_add]
    congr 4; ring
  · rw [mul_pow, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h2 _)
    rw [← mean_mul]
    refine congrArg _ (funext fun ω => ?_)
    rw [mul_left_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← exp_nat_mul, mul_assoc, ← exp_add]
    congr 4; ring

theorem spread_ge (hρ : ρ ∈ rows) {h : ℕ} (h1 : 1 ≤ h) : 0.032 ^ 2 ≤ spread ρ h := by
  have B := (rowFacts hρ).B.1
  have : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have : 0 ≤ s2 := by unfold s2; positivity
  unfold spread; nlinarith

theorem lowPart_nonneg (ρ : Row) (h : ℕ) (b : ℝ) {t : ℝ} (ht : 1 < t) : 0 ≤ lowPart ρ h b t := by
  have := lowTransform_nonneg ht
  exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

/-- The mean of `δ` at the cheaters' largest total. -/
theorem mean_lackLow_le (hc : Covered) (hi : Inversion) (hR : R.NearHaar) (hρ : ρ ∈ rows) (hb : 4101 / 4096 * ρ.B ≤ b)
    (C : Finset (Party ρ)) (e : Party ρ → Option Entry) (c : Chal) {h : ℕ} (h1 : 1 ≤ h) (hC : ρ.T' - h = #C) {t : ℝ} (ht : 1 < t) :
    mean (tossed ρ R) (fun ω => ind (Provable C e ω c) *
      .ofReal (lackLow 128 combTable √(spread ρ h) (ρ.level / 1000) (most C e ω c * unit + 1 / 10 ^ 10))) ≤ .ofReal (lowPart ρ h b t) := by
  have s := spread_ge hρ h1
  have s' : 0.032 ≤ √(spread ρ h) := le_sqrt_of_sq_le s
  have a := (hc R hR ρ hρ b hb C e c _ (tame_lackLow s' (ρ.level / 1000) (1 / 10 ^ 10 - #C * (ρ.B ^ 2 / 2)))).1
  have i := hi (cover b) #C _ (ρ.level / 1000) (1 / 10 ^ 10 - #C * (ρ.B ^ 2 / 2)) t (lt_of_lt_of_le (by norm_num) s') ht
    (integrable_exp_cover b)
  rw [sq_sqrt (le_trans (by norm_num) s)] at i
  rw [lowPart, hC]
  refine le_trans (le_of_eq (congrArg _ (funext fun ω => ?_))) (a.trans i)
  congr 3; ring

theorem long_le (hl : LongRare) (κ : Fin 128 → ℤ) : (listed κ).map (fun p => ¬ p.1.Fits) True ≤ .ofReal (2⁻¹ ^ 185) := by
  have m : MeasurableSet {u : Vec 257 | ∃ t, 3280 < |round (2 ^ 12 * u t)|} :=
    measurable_direction (MeasurableSet.of_discrete (s := {a : Fin 257 → ℤ | ∃ t, 3280 < |a t|}))
  rw [← mean_ind_true, mean_map, listed]
  simp only [mean_bind', mean_pure', Entry.Fits, mean_const]
  rw [mean_look_pure _ measurable_direction (φ := fun a _ => ind ¬ ∀ t, |a t| ≤ 3280) (fun _ => measurable_const)
    fun a ν _ => by simp only [lintegral_const, measure_univ, mul_one]]
  refine le_trans (le_of_eq ?_) (hl.trans ?_)
  · rw [← lintegral_indicator_one m]
    refine lintegral_congr fun u => ?_
    simp only [ind, Set.indicator_apply, Set.mem_ofPred_eq, not_forall, not_le, Pi.one_apply]
  · rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat, ← ENNReal.inv_pow,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg]
    exact ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

/-- The mean mass of the lack, from a bound on its three parts. -/
theorem lack_le (hc : Covered) (hl : LackMass) (hi : Inversion) (hR : R.NearHaar) (hρ : ρ ∈ rows) (hb : 4101 / 4096 * ρ.B ≤ b) {t lam W : ℝ}
    (ht : 1 < t) (l0 : 0 ≤ lam) (C : Finset (Party ρ)) {h : ℕ} (e : Party ρ → Option Entry) (c : Chal) (h1 : 1 ≤ h) (h2 : h ≤ ρ.m)
    (h3 : h + #C = ρ.T') (hk : (1 + 2⁻¹ ^ 150) * (lowPart ρ h b t + cutPart ρ h b + highPart ρ h b lam) ≤ W) :
    ∑' x, weight (R := R) C e c h x ≤ .ofReal W := by
  have m7 := (rowFacts hρ).m
  have hC : ρ.T' - h = #C := by omega
  set γ : ℝ := 2.03 * 2⁻¹ ^ 78 * h * exp (-(ρ.level / 1000)) with hγ
  set η : ℝ := 2⁻¹ ^ ρ.chain * exp (lam * (ρ.level / 1000 + 3.5 - ρ.chain * log 2 + 1 / 10 ^ 10) + spread ρ h * (lam ^ 2 + lam) / 2) with hη
  have γ0 : 0 ≤ γ := by positivity
  have η0 : 0 ≤ η := by positivity
  have a1 := mean_lackLow_le hc hi hR hρ hb C e c h1 hC ht
  have a2 := (mean_exp_le hc hR hρ hb C e c zero_le_one γ0).1
  have a3 := (mean_exp_le hc hR hρ hb C e c l0 η0).2
  have p1 := lowPart_nonneg ρ h b ht
  have p2 : 0 ≤ cutPart ρ h b := by have := coverMgf_nonneg b 1; unfold cutPart; positivity
  have p3 : 0 ≤ highPart ρ h b lam := by have := coverMgf_nonneg b lam; unfold highPart; positivity
  rw [ENNReal.tsum_prod']
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hk)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (add_nonneg p1 p2) p3, ENNReal.ofReal_add p1 p2, cutPart, highPart, hC]
  simp only [one_mul] at a2
  refine le_trans ?_ (mul_le_mul_right (add_le_add (add_le_add a1 a2) a3) _)
  rw [← mean_add, ← mean_add, ← mean_mul]
  simp only [weight, ENNReal.tsum_mul_left]
  refine mean_mono _ fun ω _ => ?_
  by_cases p : Provable C e ω c
  · simp only [if_pos p, ind_pos p, one_mul]
    refine (hl ρ hρ h _ _ lam h1 (h2.trans m7) l0).trans_eq ?_
    have q := Glaze.Proof.lackLow_nonneg (table := combTable) √(spread ρ h) (ρ.level / 1000) (most C e ω c * unit + 1 / 10 ^ 10)
    rw [← ENNReal.ofReal_add q (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hγ, hη, mul_assoc _ (exp _) (exp _), mul_assoc _ (exp _) (exp _), ← exp_add, ← exp_add]
    congr 5 <;> ring_nf
  · simp only [if_neg p, tsum_zero, zero_le]

theorem chances_of (hc : Covered) (hl : LackMass) (hw : WrapMass) (hi : Inversion) (hf : Fails) (hr : LongRare) (hR : R.NearHaar) (hρ : ρ ∈ rows)
    {W : ℝ} (W0 : 0 ≤ W) (hk : Computed ρ W) : Chances ρ R (1 + W / 2 ^ 72) (2⁻¹ ^ 212) (2⁻¹ ^ 169) (2⁻¹ ^ 185) := by
  obtain ⟨b, t, lam, s, hb, ht, l0, s0, s1, hk⟩ := hk
  have m7 := (rowFacts hρ).m
  refine ⟨⟨le_add_of_nonneg_right (by positivity), by positivity, by positivity, by positivity⟩, fun C h e c h0 h2 h3 _ => ?_,
    fun C h e c h0 h2 h3 _ => ?_, hf R hR ρ hρ, long_le hr⟩ <;> have h1 : 1 ≤ h := le_trans (Nat.le_add_left ..) h0
  · exact lack_le hc hl hi hR hρ hb ht l0 C e c h1 h2 h3 ((hk h h0 h2).1.trans_eq (add_sub_cancel_left ..).symm)
  · have hC : ρ.T' - h = #C := by omega
    set γ : ℝ := exp (-(s * 11.4) + spread ρ h * (s ^ 2 - s) / 2) with hγ
    set η : ℝ := exp (-(s * 12) + spread ρ h * (s ^ 2 + s) / 2) with hη
    have a2 := (mean_exp_le hc hR hρ hb C e c s0 (γ := γ) (exp_pos _).le).1
    have a3 := (mean_exp_le hc hR hρ hb C e c s0 (γ := η) (exp_pos _).le).2
    have := coverMgf_nonneg b s
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (hk h h0 h2).2)
    rw [wrapPart, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), hC]
    refine le_trans ?_ (mul_le_mul_right (add_le_add a2 a3) _)
    rw [← mean_add, ← mean_mul]
    refine mean_mono _ fun ω _ => (hw R ρ hρ C h e ω c s h1 (h2.trans m7) s0 s1).trans_eq ?_
    rw [← mul_add, mul_left_comm, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
      hγ, hη, ← exp_add, ← exp_add]
    congr 5 <;> ring

end Glaze.Game.Qty
