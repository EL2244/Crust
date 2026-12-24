import Ml87.Glaze.Game.Proof.Untested.StrictNearSums
-- A copy of `Glaze.Game.Proof.Untested.LiarMass` at the constants of ML-DSA-87.
/-! # False scores: the mass of the values near the start of the window -/
noncomputable section
namespace Glaze.Game.Untested.Proof.StrictNear
open Common hiding Vec
open Classical JointTest Glaze.Game.Prem Prem.Grid Qty Qty.Honest Glaze.Game.Run.Passing Real
open Finset hiding image
open scoped ENNReal
variable {ρ : Row}

/-- The values within the slack of the start. -/
def thin (r : ρ ∈ rows) (e : ρ.T' = ρ.T) : Gate ρ where
  test := OnePool.Close ρ
  span v := ρ.start - slack ≤ v ∧ v < ρ.start + slack + 1
  sound v h := ⟨ρ.start - v, abs_le.2 (by omega), by push_cast; rfl⟩
  safe v h := ⟨h.1, by have := window_mem; have := h.2; unfold slack at this; omega⟩
  reach v := fun ⟨s, a, b⟩ => ⟨s, a, by rw [← b, add_sub_cancel]; exact OnePool.start_in r⟩
  lift v := fun ⟨s, a, b⟩ lo hi => by
    have := window_mem; have := abs_le.1 a
    rw [← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub, prime_eq] at b
    unfold slack at *
    omega
  alone := e
/-- The ideal masses after one score are exponential. -/
theorem top_one (r : ρ ∈ rows) (v : ℤ) : .ofReal (0.9999 * (unit * exp (-(v * unit)))) ≤ top ρ 1 v ∧
    top ρ 1 v ≤ .ofReal (1.0001 * (unit * exp (-(v * unit)))) := by
  obtain ⟨e, he, w⟩ := comb_sum (ι := Fin 1) (f := fun _ => freeMass ρ.B (chiLaw 257)) (k := 1) (fun _ => 0) (fun _ => ρ.B ^ 2)
    (fun _ => pow_le_pow_left₀ (by norm_num) (by linarith [(B_range r).1]) 2)
    (fun _ n => by simpa only [zero_add, ← freeMass_chi] using Within.refl _) v
  rw [← uncut_eq, Fintype.card_fin, sum_const_zero, zero_add, sub_eq_add_neg, exp_add] at w
  replace w : Within (.ofReal 1.000001) (top ρ 1 v) _ := w.mono (by
    rw [one_mul, factor_eq, pow_one, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) (show _ ≤ (1 + 1 / 10 ^ 8 : ℝ) by norm_num) _).trans (by norm_num)))
  have e1 := abs_le.1 (he.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two (show (-40.5 : ℝ) ≤ -(20 : ℕ) by norm_num)).trans
    (show _ ≤ (1 / 10 ^ 6 : ℝ) by rw [Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)))
  have l := abs_le.1 combFigures'.2.2.1
  have u : unit ^ 2 ≤ 1 / 10 ^ 10 := (pow_le_pow_left₀ Grid.unit_mem.1.le Grid.unit_mem.2 2).trans (by norm_num)
  have x1 : 1 ≤ exp ((1 : ℕ) * unit ^ 2 / 24) := one_le_exp (by positivity)
  have x2 := exp_small (x := (1 : ℕ) * unit ^ 2 / 24) (by push_cast; linarith)
  have p := mul_pos Grid.unit_mem.1 (exp_pos (-(v * unit)))
  have y1 : 0.99999 * 1 * 0.99999 ≤ level combTable * exp ((1 : ℕ) * unit ^ 2 / 24) * (1 + e) :=
    mul_le_mul (mul_le_mul (by linarith) x1 (by norm_num) (by linarith)) (by linarith) (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have y2 : level combTable * exp ((1 : ℕ) * unit ^ 2 / 24) * (1 + e) ≤ 1 * 1.000002 * 1.000001 :=
    mul_le_mul (mul_le_mul (by linarith) x2 (by linarith) (by norm_num)) (by linarith) (by linarith) (by norm_num)
  refine ⟨(ENNReal.mul_le_mul_iff_right (a := .ofReal 1.000001) (by simp; norm_num) ENNReal.ofReal_ne_top).1 (le_trans ?_ w.2), w.1.trans ?_⟩ <;>
    rw [← ENNReal.ofReal_mul (by norm_num)] <;> refine ENNReal.ofReal_le_ofReal ?_
  · nlinarith [mul_le_mul_of_nonneg_left y1 p.le]
  · nlinarith [mul_le_mul_of_nonneg_left y2 p.le]
theorem exp_six : 0.00246 ≤ exp (-(6 : ℕ)) := by
  rw [exp_neg]; exact le_trans (by norm_num) (inv_anti₀ (exp_pos _) (exp_nat_le 6))
theorem thin_mem (r : ρ ∈ rows) (one : ρ.T' = ρ.T) : .ofReal (1.001 * 2⁻¹ ^ 16) ≤ ideal (thin r one) ∧ ideal (thin r one) ≤ .ofReal (0.00724 * exp (-(ρ.level / 1000))) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = 2 * slack + 1 := ⟨4282901921, by norm_num [slack]⟩
  have hw' : (w : ℝ) = 4282901921 := by exact_mod_cast (show (w : ℤ) = 4282901921 by rw [hw]; norm_num [slack])
  have e : ideal (thin r one) = ∑ i ∈ range w, top ρ 1 (ρ.start + owed ρ - slack + i) := by
    rw [← tsum_range, ideal]
    exact tsum_congr fun v => congrArg _ (ind_congr (by simp only [thin]; omega))
  obtain ⟨u1, u2⟩ := unit_near
  obtain ⟨s1, s2⟩ := start_near ρ
  obtain ⟨h1, h2⟩ := TwiceRate.half_mem r
  have h1' : (0 : ℝ) ≤ owed ρ := by exact_mod_cast h1
  change (owed ρ : ℝ) * unit ≤ _ at h2
  have at_ {i} (hi : i ∈ range w) : ρ.level / 1000 - 0.0037 ≤ (ρ.start + owed ρ - slack + i : ℤ) * unit ∧
      (ρ.start + owed ρ - slack + i : ℤ) * unit ≤ (6 : ℕ) := by
    have a : (i : ℝ) ≤ w := by exact_mod_cast (mem_range.1 hi).le
    have := (level_mem r).2
    have := mul_le_mul_of_nonneg_right a (show 0 ≤ unit by linarith)
    have := mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) (show 0 ≤ unit by linarith)
    have := mul_nonneg h1' (show 0 ≤ unit by linarith)
    rw [hw'] at *
    simp only [slack]
    push_cast
    constructor <;> linarith
  rw [e]
  constructor
  · refine le_trans ?_ (card_nsmul_le_sum _ _ (.ofReal (0.9999 * (unit * exp (-(6 : ℕ))))) fun i hi => le_trans (ENNReal.ofReal_le_ofReal ?_) (top_one r _).1)
    · rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hw']
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [mul_le_mul u1 exp_six (by norm_num) (by linarith)]
    · have := exp_le_exp.2 (neg_le_neg (at_ hi).2)
      gcongr
  · refine (sum_le_card_nsmul _ _ (.ofReal (1.0001 * (unit * (1.0038 * exp (-(ρ.level / 1000)))))) fun i hi =>
      (top_one r _).2.trans (ENNReal.ofReal_le_ofReal ?_)).trans ?_
    · have a := exp_le_exp.2 (neg_le_neg (at_ hi).1)
      rw [neg_sub, sub_eq_add_neg (0.0037 : ℝ), exp_add] at a
      have b : exp 0.0037 ≤ 1.0038 := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
      have := a.trans (mul_le_mul_of_nonneg_right b (exp_pos _).le)
      gcongr
    · rw [card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hw']
      refine ENNReal.ofReal_le_ofReal ?_
      nlinarith [mul_le_mul_of_nonneg_right u2 (exp_pos (-(ρ.level / 1000 : ℝ))).le, exp_pos (-(ρ.level / 1000 : ℝ))]

end Glaze.Game.Untested.Proof.StrictNear
