import Glaze.Game.Proof.Line.Units
/-! # The point, by rejection from a box -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy Pingo.Scores
open Finset hiding image
open scoped ENNReal

variable {β : Type}
/-- Rejection from a draw that lies under the weights and misses little of them. -/
theorem weighted_retry [Inhabited β] [Countable β] {w φ : β → ℝ≥0∞} {q : PMF β} {ok : β → PMF Bool} {k η δ a : ℝ≥0∞} (top : ∑' y, w y ≠ ⊤)
    (one : ∀ y, φ y ≤ 1) (near : ∀ y, ok y true ≤ φ y + η ∧ φ y ≤ ok y true + η) (under : ∀ y, q y * φ y ≤ k * w y)
    (rest : ∑' y, (k * w y - q y * φ y) ≤ mean q φ * δ) (a0 : a ≠ 0) (ha : a + η ≤ mean q φ) (n : ℕ) (last : β) :
    Common.excess (weighted w) (retry n q ok last) ≤ (1 - a) ^ n + 2 * η / a + δ := by
  letI : MeasurableSpace β := ⊤
  have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  have I (p : PMF β) (G : β → ℝ≥0∞) : ∫⁻ y, G y ∂p.toMeasure = mean p G := by
    rw [lintegral_countable']
    exact tsum_congr fun y => by rw [PMF.toMeasure_apply_singleton _ _ .of_discrete, mul_comm]
  have S := (Shadows.self q).reject (φ := φ) (η := η) (a := a) (ok := ok) .of_discrete one (fun b x e => e ▸ near b) (by rwa [zero_add, I]) n last
  rw [zero_add, I] at S
  refine ((S.below (η := δ) fun G _ g => ?_).mono (fun b _ x e => e.1) le_rfl).excess
  have Z0 : mean q φ ≠ 0 := fun z => a0 (by simpa using (le_self_add.trans ha).trans_eq z)
  have Z1 : mean q φ ≠ ⊤ := mean_ne_top _ one
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete, I, I, smul_eq_mul,
    ← ENNReal.mul_le_mul_iff_right Z0 Z1, mul_add, ← mul_assoc, ENNReal.mul_inv_cancel Z0 Z1, one_mul]
  calc mean q φ * mean (weighted w) G ≤ (k * ∑' y, w y) * mean (weighted w) G := by
        rw [← ENNReal.tsum_mul_left]; exact mul_le_mul_left (ENNReal.tsum_le_tsum under) _
    _ = ∑' y, (q y * (φ y * G y) + (k * w y - q y * φ y) * G y) := by
        rw [mean, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => by rw [← mul_assoc, mul_assoc k, weighted_apply top, ← mul_assoc, ← add_mul, add_tsub_cancel_of_le (under y)]
    _ ≤ _ := by
        rw [ENNReal.tsum_add]
        exact add_le_add le_rfl ((ENNReal.tsum_le_tsum fun y => mul_le_of_le_one_right' (g y)).trans rest)

theorem map_at {γ : Type} (p : PMF β) {f : β → γ} (hf : Function.Injective f) (a : β) : p.map f (f a) = p a :=
  (PMF.map_apply ..).trans ((tsum_eq_single a fun b ne => if_neg fun e => ne (hf e).symm).trans (if_pos rfl))
theorem map_off {γ : Type} (p : PMF β) {f : β → γ} {b : γ} (h : ∀ a, b ≠ f a) : p.map f b = 0 :=
  (PMF.map_apply ..).trans (ENNReal.tsum_eq_zero.2 fun a => if_neg (h a))
theorem even_apply (lo K : ℤ) (k : ℕ) : evenBy lo k K = if lo ≤ K ∧ K < lo + 2 ^ k then 2⁻¹ ^ k else 0 := by
  split_ifs with h
  · have l : (K - lo).toNat < 2 ^ k := by zify; omega
    have := map_at (Common.unif (Fin (2 ^ k))) (f := fun r => lo + r.val) (fun r r' e => Fin.ext (by simp only at e; omega)) ⟨_, l⟩
    rw [show lo + ((⟨_, l⟩ : Fin (2 ^ k)).val : ℤ) = K by simp only; omega, unif_apply] at this
    exact this.trans (by simp [ENNReal.inv_pow])
  · refine map_off _ fun r e => h ?_
    have : ((r.val : ℕ) : ℤ) < 2 ^ k := by exact_mod_cast r.isLt
    omega
theorem box_apply (lo : ℤ) (y : ℤ × Fin 128) : ((evenBy lo 5).bind fun K => (Common.unif (Fin 128)).map (K, ·)) y =
    if lo ≤ y.1 ∧ y.1 < lo + 32 then 2⁻¹ ^ 12 else 0 := by
  rw [PMF.bind_apply, tsum_eq_single y.1 fun K ne => by rw [map_off _ fun J e => ne (by rw [e]), mul_zero],
    show (Common.unif (Fin 128)).map (y.1, ·) y = _ from map_at _ (Prod.mk_right_injective y.1) y.2, even_apply, unif_apply, Fintype.card_fin,
    show ((128 : ℕ) : ℝ≥0∞)⁻¹ = 2⁻¹ ^ 7 by rw [← ENNReal.inv_pow]; norm_num, ite_mul, zero_mul, ← pow_add]
  rfl
theorem sum_halves (b : ℤ) : ∑' K : ℤ, (2⁻¹ : ℝ≥0∞) ^ (K - b).natAbs ≤ 4 := by
  refine ((Equiv.subRight b).tsum_eq fun K => (2⁻¹ : ℝ≥0∞) ^ K.natAbs).trans_le ?_
  rw [tsum_of_nat_of_neg_add_one ENNReal.summable ENNReal.summable, show (4 : ℝ≥0∞) = 2 + 2 by norm_num]
  have e : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  refine add_le_add (by simpa using e.le) (le_trans (ENNReal.tsum_le_tsum fun n => ?_) e.le)
  exact pow_le_pow_right_of_le_one' (by simp) (by omega)
theorem half_pow (n : ℕ) : (2⁻¹ ^ n : ℝ≥0∞) = .ofReal (2⁻¹ ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
theorem pointMass_eq {I : Set ℤ} (s L : ℤ) {y : ℤ × Fin 128} (h : y.1 ∈ I) : .ofReal (exp (-(L * unit)) / 16) * pointMass I s y =
    2⁻¹ ^ 12 * .ofReal (exp (-((L - (s * point y - y.1 * (3 * 2 ^ 37)) : ℤ) * unit))) := by
  rw [pointMass, if_pos h, ← Qty.Honest.ofReal_two_zpow, ← ENNReal.ofReal_ofNat 128, ← ENNReal.ofReal_div_of_pos (by norm_num), half_pow,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← exp_log (zpow_pos two_pos (-(y.1 + 1))), log_zpow, Qty.Honest.log_two_eq]
  have e : (2 : ℝ)⁻¹ = exp (-(3 * 2 ^ 37 * unit)) := by rw [← Qty.Honest.log_two_eq, exp_neg, exp_log two_pos]
  rw [show (2 : ℝ)⁻¹ ^ 12 = 2⁻¹ / 16 / 128 by norm_num, e]
  congr 1
  field_simp
  simp only [← exp_add]
  congr 1
  push_cast
  ring

theorem box_near {I : Set ℤ} {s first : ℤ} {b : ℤ × Fin 128} {stop : ℤ → Prop} {lv : ℤ × Fin 128 → ℤ} {ok : ℤ × Fin 128 → PMF Bool}
    (hl : ∀ y, lv y = s * point y - y.1 * (3 * 2 ^ 37)) (top : ∑' y, pointMass I s y ≠ ⊤)
    (hk : ∀ y, ok y = if stop y.1 then pure false else coin ((lv b - lv y) * fix 700 unit / 2 ^ 60))
    (hb : (first ≤ b.1 ∧ b.1 < first + 32) ∧ ¬ stop b.1) (inside : ∀ K, first ≤ K ∧ K < first + 32 → (K ∈ I ↔ ¬ stop K))
    (gap : ∀ y, y.1 ∈ I → 0 ≤ lv b - lv y ∧ (¬ (first ≤ y.1 ∧ y.1 < first + 32) →
      32 ≤ (y.1 - b.1).natAbs ∧ 13 * (y.1 - b.1).natAbs * (3 * 2 ^ 37) ≤ lv b - lv y)) {n : ℕ} (hn : n = 2 ^ 20) :
    Common.excess (weighted (pointMass I s)) (retry n ((evenBy first 5).bind fun K => (Common.unif (Fin 128)).map (K, ·)) ok b) ≤ 2⁻¹ ^ 250 := by
  have u : 0 < unit := lt_of_lt_of_le (by norm_num) Qty.unit_mem.1
  let φ (y : ℤ × Fin 128) : ℝ≥0∞ := if stop y.1 then 0 else min (.ofReal (exp (-((lv b - lv y : ℤ) * unit)))) 1
  have M {y : ℤ × Fin 128} (h : y.1 ∈ I) := pointMass_eq s (lv b) h
  simp only [← hl] at M
  have Z : 2⁻¹ ^ 12 ≤ mean ((evenBy first 5).bind fun K => (Common.unif (Fin 128)).map (K, ·)) φ := by
    refine le_trans (le_of_eq ?_) (ENNReal.le_tsum b)
    rw [box_apply]
    simp [φ, hb.1, hb.2]
  refine (weighted_retry (φ := φ) (k := .ofReal (exp (-(lv b * unit)) / 16)) (η := 2⁻¹ ^ 480) (δ := 2⁻¹ ^ 375) (a := .ofReal (3 / 2 ^ 14)) top
    (fun y => ?_) (fun y => ?_) (fun y => ?_) ?_ (by simp) (le_trans ?_ Z) n b).trans ?_
  · simp only [φ]; split_ifs <;> simp
  · simp only [φ, hk]; split_ifs
    · exact ⟨(PMF.pure_apply_of_ne _ _ (by simp)).trans_le zero_le, zero_le⟩
    · exact coin_near (units_near _)
  · simp only [φ, box_apply]; split_ifs with g g'
    · simp
    · rw [M ((inside _ g).2 g')]; exact mul_le_mul_right (min_le_left ..) _
    all_goals simp
  · refine le_trans (ENNReal.tsum_le_tsum (g := fun y => 2⁻¹ ^ 396 * 2⁻¹ ^ (y.1 - b.1).natAbs) fun y => ?_) (le_trans ?_ (mul_le_mul_left Z _))
    · by_cases m : y.1 ∈ I
      · rw [M m, box_apply]
        split_ifs with g
        · have := mul_nonneg (Int.cast_nonneg (R := ℝ) (gap y m).1) u.le
          simp only [φ, if_neg ((inside _ g).1 m)]
          rw [min_eq_left (ENNReal.ofReal_le_one.2 (exp_le_one_iff.2 (neg_nonpos.2 this))), tsub_self]
          exact zero_le
        · obtain ⟨d, l⟩ := (gap y m).2 g
          generalize (y.1 - b.1).natAbs = D at *
          have l' : ((13 * D : ℕ) : ℝ) * log 2 ≤ (lv b - lv y : ℤ) * unit := by
            rw [Qty.Honest.log_two_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) u.le
          refine tsub_le_self.trans ((mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (neg_le_neg l'))) _).trans ?_)
          rw [exp_neg, exp_nat_mul, exp_log two_pos, ← inv_pow, ← half_pow, ← pow_add, ← pow_add]
          exact pow_le_pow_right_of_le_one' (by simp) (by omega)
      · simp [pointMass, m]
    · rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
      simp only [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.tsum_mul_left]
      refine (mul_le_mul_right (mul_le_mul_right (sum_halves _) _) _).trans ?_
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
      norm_num
  · rw [half_pow, half_pow, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  · refine (add_le_add_left (add_le_add_left (tries_le (k := 260) ?_) _) _).trans ?_
    · rw [hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [half_pow, half_pow, half_pow, half_pow, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem comb_order : ∀ J : Fin 128, combIntegers.getD (0 : Fin 128) 0 ≤ combIntegers.getD J 0 ∧ combIntegers.getD J 0 ≤ combIntegers.getD (127 : Fin 128) 0 := by
  decide +kernel
theorem points_top {ρ : Row} (hρ : ρ ∈ rows) (h : ℕ) (j : Fin 3) : ∑' y, pointMass (proposal ρ h j).I ((side j * lift ρ j : ℤ) : ℝ) y ≠ ⊤ := by
  have t : (14 : ℝ) ≤ tilt ρ := by exact_mod_cast (by decide +kernel : ∀ ρ ∈ rows, 14 ≤ tilt ρ) ρ hρ
  fin_cases j
  · rw [show ((side _ * lift ρ _ : ℤ) : ℝ) = tilt ρ by simp [side, lift]]
    exact (sum_low (by linarith)).trans_ne ENNReal.ofReal_ne_top
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sum_from (I := Set.Ici ρ.chain) subset_rfl (by simp [side, lift]))
  · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sum_from (I := Set.Ico 0 ρ.chain) (n := 0) Set.Ico_subset_Ici_self (by simp [side, lift]))

theorem pointNear : PointNear := by
  intro ρ hρ h j
  obtain ⟨t, c1, c2⟩ := (by decide +kernel : ∀ ρ ∈ rows, 14 ≤ tilt ρ ∧ 1 ≤ ρ.chain ∧ ρ.chain ≤ 32) ρ hρ
  simp only [side_eq, lift_eq]
  rw [← Int.cast_natCast, ← Int.cast_mul]
  refine box_near (stop := fun K => j = 2 ∧ ρ.chain ≤ K) (lv := level ρ j) (fun _ => rfl) (points_top hρ h j) (fun y => by congr) ?_ (fun K => ?_)
    (fun ⟨K, J⟩ m => ?_) rfl
  · fin_cases j <;> simp <;> omega
  · fin_cases j <;> simp [proposal] <;> omega
  · obtain ⟨a, b⟩ := comb_order J
    have t : (14 : ℤ) ≤ tilt ρ := by exact_mod_cast t
    have a := mul_le_mul_of_nonneg_left (Int.ofNat_le.2 a) (tilt ρ).cast_nonneg
    have b := mul_le_mul_of_nonneg_left (Int.ofNat_le.2 b) (tilt ρ).cast_nonneg
    fin_cases j
    · change K < 0 at m
      have e : (((K - -1).natAbs : ℕ) : ℤ) = -1 - K := by omega
      have := mul_le_mul_of_nonneg_right t (show 0 ≤ -1 - K by omega)
      change 0 ≤ level ρ 0 (-1, 127) - level ρ 0 (K, J) ∧ (¬ (-32 ≤ K ∧ K < -32 + 32) → 32 ≤ (K - -1).natAbs ∧
        13 * (K - -1).natAbs * (3 * 2 ^ 37) ≤ level ρ 0 (-1, 127) - level ρ 0 (K, J))
      simp only [level, point, side, lift, e, Fin.reduceEq, if_false]
      exact ⟨by linarith, fun g => ⟨by omega, by linarith⟩⟩
    · change (ρ.chain : ℤ) ≤ K at m
      have e : (((K - ρ.chain).natAbs : ℕ) : ℤ) = K - ρ.chain := by omega
      have := mul_le_mul_of_nonneg_right t (show 0 ≤ K - ρ.chain by omega)
      change 0 ≤ level ρ 1 (ρ.chain, 0) - level ρ 1 (K, J) ∧ (¬ (ρ.chain ≤ K ∧ K < ρ.chain + 32) → 32 ≤ (K - ρ.chain).natAbs ∧
        13 * (K - ρ.chain).natAbs * (3 * 2 ^ 37) ≤ level ρ 1 (ρ.chain, 0) - level ρ 1 (K, J))
      simp only [level, point, side, lift, e, Fin.reduceEq, if_false, if_true]
      exact ⟨by linarith, fun g => ⟨by omega, by linarith⟩⟩
    · change 0 ≤ K ∧ K < ρ.chain at m
      change 0 ≤ level ρ 2 (0, 0) - level ρ 2 (K, J) ∧ (¬ (0 ≤ K ∧ K < 0 + 32) → _)
      simp only [level, side, lift, if_true, Nat.cast_zero]
      exact ⟨by linarith [m.1], fun g => absurd ⟨m.1, by omega⟩ g⟩

end Glaze.Game.Line
