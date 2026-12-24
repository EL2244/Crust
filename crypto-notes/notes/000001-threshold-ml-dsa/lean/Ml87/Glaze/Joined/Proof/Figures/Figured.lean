import Ml87.Glaze.Joined.Proof.Figures.Honest
import Ml87.Glaze.Joined.Proof.Figures.Series
-- A copy of `Glaze.Joined.Proof.Figures.Figured` at the constants of ML-DSA-87.
/-! # From the parts to the three figures -/
noncomputable section
namespace Glaze.Game.Joined.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Glaze.Game.Qty
open Finset hiding image
open scoped ENNReal

/-! ## Exponential moments of the covering measure -/
theorem smear_mgf {t b : ℝ} (h0 : 0 ≤ t * b) (h1 : t * b ≤ 15) : Integrable (fun x => exp (t * smear b x)) wait ∧
    ∫ x, exp (t * smear b x) ∂wait = exp (23.6 / 2 ^ 14 * 0.7072 * (t * b)) / (1 - 23.6 / 2 ^ 14 * 0.7071 * (t * b)) := by
  have r : 23.6 / 2 ^ 14 * 0.7071 * (t * b) < 1 := by linarith
  have e (x : ℝ) : exp (t * smear b x) = exp (23.6 / 2 ^ 14 * 0.7072 * (t * b)) * exp (23.6 / 2 ^ 14 * 0.7071 * (t * b) * x) := by rw [← exp_add, smear]; congr 1; ring
  have m := wait_mgf r
  have i : Integrable (fun x => exp (23.6 / 2 ^ 14 * 0.7071 * (t * b) * x)) wait :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun _ => (exp_pos _).le)).1 (m ▸ ENNReal.ofReal_ne_top)
  simp only [e]
  refine ⟨i.const_mul _, ?_⟩
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le) (by fun_prop), m, ENNReal.toReal_ofReal (by have := sub_pos.2 r; positivity), mul_one_div]
variable {b b' τ c t : ℝ} {H : ℕ → ℝ → ℝ}
theorem Majors.usual (hH : Majors b b' τ c H) (a : ℝ) (h0 : 0 ≤ t * b) (h1 : t * b ≤ 15) : Integrable (fun y => exp (t * y)) (usual a b H) := by
  have := hH.prob; have := measurable_smear b
  rw [Qty.usual, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, mul_add, exp_add, ← mul_assoc] using
    ((integrable_of_bound hH.bound (f := fun y => exp (t * b * y)) (by fun_prop)).const_mul (exp (t * a))).mul_prod (smear_mgf h0 h1).1
theorem integrable_odd (a : ℝ) (h0 : 0 ≤ t * b) (h1 : t * b ≤ 15) : Integrable (fun y => exp (t * y)) (odd a b) := by
  have := measurable_smear b
  rw [odd, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, mul_add t _ (smear b _), exp_add _ (t * smear b _)] using (smear_mgf h0 h1).1.const_mul _
theorem Majors.cover (hH : Majors b b' τ c H) (a : ℝ) (h0 : 0 ≤ t * b) (h1 : t * b ≤ 15) : Integrable (fun y => exp (t * y)) (cover a b c H) :=
  ((hH.usual _ h0 h1).smul_measure (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, two_rpow_ne_top _⟩)).add_measure ((integrable_odd _ h0 h1).smul_measure (two_rpow_ne_top _))
theorem lintegral_exp_sum {μ : Measure ℝ} [IsFiniteMeasure μ] (n : ℕ) (hi : Integrable (fun y => exp (t * y)) μ) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∫⁻ y, .ofReal (γ * exp (t * ∑ i, y i)) ∂(Measure.pi fun _ : Fin n => μ) = .ofReal (γ * mgf μ t ^ n) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_sum μ n hi).const_mul γ) (.of_forall fun _ => by positivity), integral_const_mul]
  simp only [mul_sum, exp_sum]
  rw [integral_fintype_prod_eq_pow fun y => exp (t * y), Fintype.card_fin, mgf]
theorem mono_exp {γ r : ℝ} (hγ : 0 ≤ γ) (hr : 0 ≤ r) : Mono fun a => γ * exp (r * a) := ⟨fun x y h => by dsimp only; gcongr, fun x => by positivity⟩
theorem mgf_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ mgf μ t := integral_nonneg fun _ => (exp_pos _).le

/-! ## The terms below zero -/
theorem two_rpow_lt_one (ht : 1 < t) : (2 : ℝ) ^ (1 - t) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
theorem reach_le (L : Line) (h : ℕ) (y : ℝ) : reach L h y ≤ 1 := (lintegral_mono fun _ => prob_le_one).trans_eq (by simp)
theorem mono_reach (L : Line) (h : ℕ) (y : ℝ) : Mono fun a => (reach L h (y - a)).toReal :=
  ⟨fun a a' haa => ENNReal.toReal_mono ((reach_le ..).trans_lt ENNReal.one_lt_top).ne (lintegral_mono fun θ => measure_mono (Set.Ici_subset_Ici.2 (by linarith))),
    fun _ => ENNReal.toReal_nonneg⟩
theorem tooth_finite (L : Line) (t : ℝ) : mean L.tooth (fun e => .ofReal (exp (t * (e * unit)))) ≠ ⊤ := by
  rw [mean_tooth]
  exact ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) (Nat.cast_ne_zero.2 (teeth_facts L).1.ne')
def negEquiv : ℕ ≃ Set.Iio (0 : ℤ) := ⟨fun m => ⟨Int.negSucc m, Int.negSucc_lt_zero m⟩, fun K => (-K.1 - 1).toNat, fun m => by simp only; omega,
  fun K => Subtype.ext (by have := Set.mem_Iio.1 K.2; simp only; omega)⟩
theorem low_sum (L : Line) (ht : 1 < t) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∑' K : Set.Iio (0 : ℤ), 2 ^ (-(K.1 + 1)) * mean L.tooth (fun e => .ofReal (γ * exp (t * (K.1 * log 2 + e * unit)))) = .ofReal (γ * lowTransform L t) := by
  have r0 : (0 : ℝ) < 2 ^ (1 - t) := by positivity
  have r1 := two_rpow_lt_one ht
  have pw (m : ℕ) : (2 : ℝ) ^ (-(Int.negSucc m + 1)) * exp (t * ((Int.negSucc m : ℤ) * log 2)) = 2 ^ (1 - t) / 2 * (2 ^ (1 - t)) ^ m := by
    rw [show -(Int.negSucc m + 1) = (m : ℤ) by omega, zpow_natCast, rpow_def_of_pos two_pos, ← exp_nat_mul, Int.cast_negSucc]
    have two : (2 : ℝ) ^ m = exp (m * log 2) := by rw [exp_nat_mul, exp_log two_pos]
    have half : exp (log 2 * (1 - t)) / 2 = exp (log 2 * (1 - t) - log 2) := by rw [exp_sub, exp_log two_pos]
    rw [two, half, ← exp_add, ← exp_add]
    congr 1; push_cast; ring
  rw [← negEquiv.tsum_eq]
  simp only [mul_add t, exp_add, ← mul_assoc γ, ENNReal.ofReal_mul (mul_nonneg hγ (exp_pos _).le), mean_mul, ← mul_assoc, ← Honest.ofReal_two_zpow]
  rw [ENNReal.tsum_mul_right, lowTransform, toothMgf, mul_left_comm, mul_comm (ENNReal.toReal _), ENNReal.ofReal_mul (by have := sub_pos.2 r1; positivity),
    ENNReal.ofReal_toReal (tooth_finite L t)]
  congr 1
  swap
  · simp only [mul_assoc]
  have one (m : ℕ) : ENNReal.ofReal (2 ^ (-((negEquiv m).1 + 1))) * .ofReal (γ * exp (t * (negEquiv m).1 * log 2)) = .ofReal (γ * (2 ^ (1 - t) / 2) * (2 ^ (1 - t)) ^ m) := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_left_comm, mul_assoc t, mul_assoc γ, ← pw m]; rfl
  rw [tsum_congr one, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one r0.le r1).mul_left _), tsum_mul_left, tsum_geometric_of_lt_one r0.le r1]
  congr 1
  have := (sub_pos.2 r1).ne'
  field_simp
theorem mean_tsum {α β : Type} (p : PMF α) (f : β → α → ℝ≥0∞) : mean p (fun a => ∑' b, f b a) = ∑' b, mean p (f b) := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem onLine_nonneg (L : Line) (h n : ℕ) (μ : Measure ℝ) (t : ℝ) : 0 ≤ onLine L h n μ t := integral_nonneg fun _ => by positivity

/-- **The three figures**, from the computation on each line. -/
theorem figured_of (comp : ∀ L ∈ lines, Computed L) : Figured := by
  intro R hR L hL
  obtain ⟨b, b', τ, c, H, τ', c', H', t, lam, s, s', hb, hH, hH', τ1, τ2, γ1, γ2, t1, t2, l0, l1, s0, s1, s0', s1', comp⟩ := comp L hL
  obtain ⟨-, -, -, ⟨B1, -⟩, ⟨t0, -⟩, -, -, h1, h9, -⟩ := facts hL
  have b0 : 0 ≤ b := by linarith [hb.1]
  have fit {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 200) : 0 ≤ x * b ∧ x * b ≤ 15 := ⟨by positivity, by nlinarith [hb.2.1]⟩
  have := hH.finite (L.C * unit + margin L b); have := hH'.finite (-(L.C * unit) + margin L b)
  have up {x γ : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 200) (hγ : 0 ≤ γ) (C : Finset (Party L.toRow)) e ch :=
    ((covered R hR L hL b b' τ c H hb hH C e ch _ (mono_exp hγ x0)).1 τ1 γ1).trans_eq (lintegral_exp_sum #C (hH.cover _ (fit x0 x1).1 (fit x0 x1).2) hγ)
  have down {x γ : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 200) (hγ : 0 ≤ γ) (C : Finset (Party L.toRow)) e ch :=
    ((covered R hR L hL b b' τ' c' H' hb hH' C e ch _ (mono_exp hγ x0)).2 τ2 γ2).trans_eq (lintegral_exp_sum #C (hH'.cover _ (fit x0 x1).1 (fit x0 x1).2) hγ)
  refine ⟨⟨by norm_num, by positivity, by positivity⟩, fun C h e ch ⟨c1, c2, c3⟩ _ => ?_, fun C h e ch ⟨c1, c2, c3⟩ _ => ?_, Gap.fails R hR L hL⟩ <;>
    have n : L.T' - h = #C := by omega
  · have e1 : ∑' x, weight (R := R) L C e ch h x = mean (tossed _ R) fun ω => ind (Provable L C e ω ch) * ∑' v, lack L h (most L C e ω ch) (least L C e ω ch) v := by
      simp only [weight, ENNReal.tsum_prod', mean, ENNReal.tsum_mul_left]
      exact tsum_congr fun ω => congrArg _ (by split_ifs with p; exacts [by rw [ind_pos p, one_mul], by rw [ind_neg p, zero_mul, tsum_zero]])
    rw [add_sub_cancel_left, e1]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (comp h c1 c2).1)
    refine (mean_mono _ fun ω _ => mul_le_mul_right (lackMass L hL h _ _ lam (h1.trans c1) (c2.trans h9) l0 l1) _).trans ?_
    have lo0 : 0 ≤ lowTransform L t := by have := sub_pos.2 (two_rpow_lt_one t1); exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
    have o0 := onLine_nonneg L h #C (cover (L.C * unit + margin L b) b c H) t
    have m1 := mgf_nonneg (cover (L.C * unit + margin L b) b c H) 1
    have m2 := mgf_nonneg (cover (-(L.C * unit) + margin L b) b c' H') lam
    simp only [mul_left_comm (ind _), mul_add (ind _), mean_mul, mean_add]
    rw [ENNReal.ofReal_mul (by positivity), lowPart, cutPart, highPart, n, ENNReal.ofReal_add (p := _ + _) (by positivity) (by positivity),
      ENNReal.ofReal_add (p := _ * _) (by positivity) (by positivity)]
    refine mul_le_mul_right (add_le_add (add_le_add ?_ ?_) ?_) _
    · simp only [← ENNReal.tsum_mul_left, mean_tsum, mul_left_comm (ind _), mean_mul]
      simp only [← mean_mul L.tooth (ind _)]
      refine le_trans (ENNReal.tsum_le_tsum fun K => mul_le_mul_right ?_ _) ((low_sum L t1 (γ := exp (spread L h t - t * (L.level / 1000 - 1 / 10 ^ 10)) / t / π *
        onLine L h #C (cover (L.C * unit + margin L b) b c H) t) (by positivity)).le.trans_eq (congrArg _ (by ring)))
      rw [mean_comm]
      refine mean_mono _ fun x _ => ?_
      have := (covered R hR L hL b b' τ c H hb hH C e ch _ (mono_reach L h (L.level / 1000 - 1 / 10 ^ 10 - (K.1 * log 2 + x * unit)))).1 τ1 γ1
      simp only [ENNReal.ofReal_toReal ((reach_le ..).trans_lt ENNReal.one_lt_top).ne] at this
      refine this.trans ((inversion L _ h #C _ t (by linarith) (h1.trans c1) (by linarith) (hH.cover _ (fit (by linarith) t2).1 (fit (by linarith) t2).2)).trans_eq (congrArg _ ?_))
      rw [mul_sub t _ (_ + _), ← sub_add, exp_add]; ring
    · refine le_of_eq_of_le (mean_congr _ fun ω _ => ?_) (up (γ := 2.35 * 2⁻¹ ^ 78 * h * exp (-(L.level / 1000))) zero_le_one (by norm_num) (by positivity) C e ch)
      rw [one_mul, sub_eq_add_neg, exp_add]; congr 2; ring
    · refine le_of_eq_of_le (mean_congr _ fun ω _ => ?_) (down (γ := 2⁻¹ ^ L.chain * exp (lam * (L.level / 1000 + 3.5 - L.chain * log 2 + 1 / 10 ^ 10) + spread L h (-lam))) l0 (by linarith)
        (by positivity) C e ch)
      rw [mul_assoc, ← exp_add]; congr 4; ring
  · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (comp h c1 c2).2)
    have m1 := mgf_nonneg (cover (L.C * unit + margin L b) b c H) s
    have m2 := mgf_nonneg (cover (-(L.C * unit) + margin L b) b c' H') s'
    rw [wrapPart, n, mul_add, ← mul_assoc, ← mul_assoc, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans ?_ (add_le_add (up s0 (by linarith) (by positivity) C e ch) (down s0' (by linarith) (by positivity) C e ch))
    rw [← mean_add]
    refine mean_mono _ fun ω _ => (wrapMass R L hL C h e ω ch s s' (c2.trans h9) s0 s1 s0' s1').trans_eq ?_
    rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc, mul_assoc, ← mul_add, ← exp_add, ← exp_add]
    congr 5 <;> ring

end Glaze.Game.Joined.Qty
