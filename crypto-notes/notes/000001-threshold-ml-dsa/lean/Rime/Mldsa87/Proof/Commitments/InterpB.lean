import Rime.Mldsa87.Proof.Commitments.InterpA
import Rime.Mldsa87.Proof.Commitments.Plan
open Rime.Lemmas.Hybrids
noncomputable section
namespace Rime.Lemmas.OneRound.Tok
open Classical Function Finset
open scoped ENNReal
variable {n : ℕ}

theorem continuous_weight (C : ℝ) (n : ℕ) : Continuous (weight C n) := by
  unfold weight; fun_prop
theorem one_le_weight {C s : ℝ} (hC : 1 ≤ C) (n : ℕ) (h0 : 0 ≤ s) : 1 ≤ weight C n s := by
  have h1 : 1 ≤ Real.exp ((C - 1) * n * s) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg n)) h0)
  have h2 : 1 ≤ 1 + (C - 1) * s := by nlinarith
  exact one_le_mul_of_one_le_of_one_le h1 h2
theorem weight_le {C s : ℝ} (hC : 1 ≤ C) (n : ℕ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    weight C n s ≤ Real.exp ((C - 1) * n) * C := by
  have hk : 0 ≤ (C - 1) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
  have a : Real.exp ((C - 1) * n * s) ≤ Real.exp ((C - 1) * n) := Real.exp_le_exp.2 (by nlinarith)
  have b : 1 + (C - 1) * s ≤ C := by nlinarith
  exact mul_le_mul a b (by nlinarith) (Real.exp_pos _).le

def load (C : ℝ) (κ : Fin n → Bool) : ℝ := ∫ s in (0 : ℝ)..1, weight C n s * coins s κ
def total (C : ℝ) (n : ℕ) : ℝ := ∫ s in (0 : ℝ)..1, weight C n s
theorem load_nonneg {C : ℝ} (hC : 1 ≤ C) (κ : Fin n → Bool) : 0 ≤ load C κ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ hs =>
    mul_nonneg (zero_le_one.trans (one_le_weight hC n hs.1)) (coins_nonneg hs.1 hs.2 κ)
theorem integral_mean (C : ℝ) (a : (Fin n → Bool) → ℝ) :
    ∫ s in (0 : ℝ)..1, weight C n s * mean a s = ∑ κ, load C κ * a κ := by
  simp only [mean, load, mul_sum, ← mul_assoc]
  rw [intervalIntegral.integral_finsetSum (f := fun κ s => weight C n s * coins s κ * a κ) fun κ _ =>
    (((continuous_weight C n).mul (continuous_coins κ)).mul continuous_const).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_mul_const]
theorem sum_load (C : ℝ) (n : ℕ) : ∑ κ : Fin n → Bool, load C κ = total C n := by
  have h := integral_mean (n := n) C fun _ => 1
  simp only [mean, mul_one, sum_coins] at h
  exact h.symm
theorem one_le_total {C : ℝ} (hC : 1 ≤ C) (n : ℕ) : 1 ≤ total C n := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (continuous_const.intervalIntegrable (0 : ℝ) 1) ((continuous_weight C n).intervalIntegrable 0 1)
    fun s hs => one_le_weight hC n hs.1
  simpa [total] using h
theorem total_le {C : ℝ} (hC : 1 ≤ C) (n : ℕ) : total C n ≤ Real.exp ((C - 1) * n) * C := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    ((continuous_weight C n).intervalIntegrable 0 1) (continuous_const.intervalIntegrable (0 : ℝ) 1)
    fun s hs => weight_le hC n hs.1 hs.2
  simpa [total] using h
theorem kinds_toReal {C : ℝ} (hC : 1 ≤ C) (κ : Fin n → Bool) : (kinds C n κ).toReal = load C κ / total C n := by
  have hZ : 0 < total C n := zero_lt_one.trans_le (one_le_total hC n)
  have hs : ∑' κ : Fin n → Bool, ENNReal.ofReal (load C κ) = ENNReal.ofReal (total C n) := by
    rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun κ _ => load_nonneg hC κ, sum_load]
  have hk : kinds C n = wP fun κ : Fin n → Bool => ENNReal.ofReal (load C κ) := rfl
  have hc : ∑' κ : Fin n → Bool, ENNReal.ofReal (load C κ) ≠ 0 ∧
      ∑' κ : Fin n → Bool, ENNReal.ofReal (load C κ) ≠ ∞ := by
    rw [hs]; exact ⟨(ENNReal.ofReal_pos.2 hZ).ne', ENNReal.ofReal_ne_top⟩
  rw [hk, wP, dif_pos hc, PMF.normalize_apply, hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (load_nonneg hC κ), ENNReal.toReal_ofReal hZ.le, div_eq_mul_inv]

theorem step_signed {C s x y a : ℝ} (hC : 1 ≤ C) (h0 : 0 ≤ s) (h1 : s ≤ 1) (hy : 0 ≤ y) (h : y ≤ C * (x + a)) :
    0 ≤ x - y + (C - 1) * (s * x + (1 - s) * y) + (1 + (C - 1) * s) * a := by
  have hC0 : 0 < C := by linarith
  have hw : 0 ≤ 1 + (C - 1) * s := by nlinarith
  have e : C * (x - y + (C - 1) * (s * x + (1 - s) * y) + (1 + (C - 1) * s) * a) =
      (1 + (C - 1) * s) * (C * (x + a) - y) + (C - 1) ^ 2 * (1 - s) * y := by ring
  have p : 0 ≤ (1 + (C - 1) * s) * (C * (x + a) - y) + (C - 1) ^ 2 * (1 - s) * y :=
    add_nonneg (mul_nonneg hw (by linarith)) (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hy)
  exact nonneg_of_mul_nonneg_right (e ▸ p) hC0

theorem interp : Interp := by
  intro n η C f a pR pG hη hC hR hd hG hF h
  refine ⟨total C n, zero_le_one.trans (one_le_total hC n), total_le hC n, ?_⟩
  have hZ : 0 < total C n := zero_lt_one.trans_le (one_le_total hC n)
  set k := (C - 1) * n with hk
  let D : ℝ → ℝ := fun s => ∑ κ, coins s κ * ∑ θ, (f (update κ θ true) - f (update κ θ false))
  have key : ∀ s, 0 ≤ s → s ≤ 1 → 0 ≤ k * mean f s + D s + (1 - η) * ((1 + (C - 1) * s) * mean a s) := by
    intro s h0 h1
    have e1 : (n : ℝ) * mean f s =
        ∑ κ, coins s κ * ∑ θ, (s * f (update κ θ true) + (1 - s) * f (update κ θ false)) := by
      simp only [mul_sum]
      rw [sum_comm, ← sum_congr rfl fun θ _ => mean_split f s θ]
      simp
    have e2 : k * mean f s + D s + (1 - η) * ((1 + (C - 1) * s) * mean a s) = ∑ κ, coins s κ *
        ((C - 1) * ∑ θ, (s * f (update κ θ true) + (1 - s) * f (update κ θ false)) +
          ∑ θ, (f (update κ θ true) - f (update κ θ false)) + (1 - η) * ((1 + (C - 1) * s) * a κ)) := by
      rw [hk, mul_assoc, e1]
      simp only [D, mean]
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun κ _ => by ring
    rw [e2]
    refine sum_nonneg fun κ _ => mul_nonneg (coins_nonneg h0 h1 κ) ?_
    have a1 : (1 - η) * (s * ∑ θ, pG κ θ + (1 - s) * ∑ θ, pR κ θ) ≤
        ∑ θ, (s * f (update κ θ true) + (1 - s) * f (update κ θ false)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun θ _ => ?_
      have b1 := mul_le_mul_of_nonneg_left (hG κ θ) h0
      have b2 := mul_le_mul_of_nonneg_left (hF κ θ) (sub_nonneg.2 h1)
      linarith
    have a2 : ∑ θ, (f (update κ θ true) - f (update κ θ false)) = (1 - η) * (∑ θ, pG κ θ - ∑ θ, pR κ θ) := by
      rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun θ _ => hd κ θ
    have a3 := mul_nonneg (sub_nonneg.2 hη) (step_signed hC h0 h1 (sum_nonneg fun θ _ => hR κ θ) (h κ))
    have a4 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hC)
    rw [a2]
    linarith
  have hc : Continuous fun s => weight C n s * mean a s := (continuous_weight C n).mul (continuous_mean a)
  let G : ℝ → ℝ := fun s => Real.exp (k * s) * mean f s + (1 - η) * ∫ t in (0 : ℝ)..s, weight C n t * mean a t
  have hG' : ∀ s, HasDerivAt G
      (Real.exp (k * s) * (k * mean f s + D s + (1 - η) * ((1 + (C - 1) * s) * mean a s))) s := fun s => by
    have he : HasDerivAt (fun s => Real.exp (k * s)) (Real.exp (k * s) * k) s := by
      simpa using ((hasDerivAt_id s).const_mul k).exp
    have hi : HasDerivAt (fun s => ∫ t in (0 : ℝ)..s, weight C n t * mean a t) (weight C n s * mean a s) s :=
      intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _)
        hc.continuousAt
    refine ((he.fun_mul (hasDerivAt_mean f s)).fun_add (hi.const_mul (1 - η))).congr_deriv ?_
    simp only [D, weight, hk]
    ring
  have hmono : MonotoneOn G (Set.Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun s _ => (hG' s).continuousAt.continuousWithinAt) (fun s _ => (hG' s).hasDerivWithinAt) ?_
    intro s hs
    rw [interior_Icc] at hs
    exact mul_nonneg (Real.exp_pos _).le (key s hs.1.le hs.2.le)
  have hm := hmono ⟨le_refl 0, zero_le_one⟩ ⟨zero_le_one, le_refl 1⟩ zero_le_one
  simp only [G, mul_zero, Real.exp_zero, one_mul, mul_one, intervalIntegral.integral_same, add_zero, mean_zero,
    mean_one, integral_mean] at hm
  have e : total C n * ∑ κ, (kinds C n κ).toReal * a κ = ∑ κ, load C κ * a κ := by
    rw [mul_sum]
    refine sum_congr rfl fun κ _ => ?_
    rw [kinds_toReal hC]
    field_simp
  rw [mul_assoc (1 - η), e]
  exact hm
end Rime.Lemmas.OneRound.Tok
