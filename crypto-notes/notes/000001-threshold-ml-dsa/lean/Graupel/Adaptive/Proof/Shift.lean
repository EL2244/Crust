import Graupel.Adaptive.Proof.Slope
import Common.Tools.Renyi
noncomputable section
namespace Graupel.Adaptive
open Real Finset Common Common.Gauss
open scoped ENNReal
variable {N : ℕ} {σ υ : ℝ}

theorem left_arg (h0 : 0 ≤ υ) (h : υ < σ) {m : ℕ} (hm : 1 ≤ m) : 0 < m * σ ^ 2 - υ ^ 2 := by
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith
theorem left_pos (h0 : 0 ≤ υ) (h : υ < σ) {m : ℕ} (hm : 1 ≤ m) : 0 < left σ υ m := sqrt_pos.2 (left_arg h0 h hm)
theorem left_sq (h0 : 0 ≤ υ) (h : υ < σ) {m : ℕ} (hm : 1 ≤ m) : left σ υ m ^ 2 = m * σ ^ 2 - υ ^ 2 :=
  sq_sqrt (left_arg h0 h hm).le
theorem left_mono (σ υ : ℝ) {m n : ℕ} (h : m ≤ n) : left σ υ m ≤ left σ υ n := by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg σ])
theorem le_left_two (h0 : 0 ≤ υ) (h : υ < σ) : σ ≤ left σ υ 2 :=
  le_sqrt_of_sq_le (by push_cast; nlinarith)
theorem width_mono (h0 : 0 ≤ υ) (h : υ < σ) {m : ℕ} (hm : 1 ≤ m) :
    σ * left σ υ 1 / left σ υ 2 ≤ σ * left σ υ m / left σ υ (m + 1) := by
  have p1 := left_pos h0 h (le_refl 1)
  have p2 := left_pos h0 h (by norm_num : 1 ≤ 2)
  have p3 := left_pos h0 h hm
  have p4 := left_pos h0 h (by omega : 1 ≤ m + 1)
  have hσ : 0 < σ := by linarith
  rw [mul_div_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hσ.le
  rw [div_le_div_iff₀ p2 p4]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, left_sq h0 h (le_refl 1), left_sq h0 h (by norm_num : 1 ≤ 2), left_sq h0 h hm,
    left_sq h0 h (by omega : 1 ≤ m + 1)]
  have : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 this) (mul_pos (mul_pos hσ hσ) (mul_pos hσ hσ)).le]

/-- What the corruptions among m parties can still cost, for a shift d. -/
def cost (σ υ α a d : ℝ) (m : ℕ) : ℝ :=
  a * (a - 1) * d ^ 2 / 2 * (1 / left σ υ 1 ^ 2 - 1 / left σ υ m ^ 2) + (m - 1) * (2 * a * |d| * slope α)
variable {α a : ℝ}

theorem cost_nonneg (h0 : 0 ≤ υ) (h : υ < σ) (hα : 1 ≤ α) (ha : 1 < a) (d : ℝ) {m : ℕ} (hm : 1 ≤ m) : 0 ≤ cost σ υ α a d m := by
  have hs := slope_nonneg hα
  have p1 := left_pos h0 h (le_refl 1)
  have : 1 / left σ υ m ^ 2 ≤ 1 / left σ υ 1 ^ 2 := by gcongr; exact left_mono σ υ hm
  have h2 : (0 : ℝ) ≤ m - 1 := by rw [sub_nonneg]; exact_mod_cast hm
  have h3 : 0 ≤ a - 1 := by linarith
  have h4 := sub_nonneg.2 this
  unfold cost
  positivity

theorem link_shift (c : Fin N → ℝ) (h0 : 0 ≤ υ) (h : υ < σ) (hα : 1 ≤ α) (hw : α ≤ σ * left σ υ 1 / left σ υ 2) (ha : 1 < a)
    (e e' : ℝ) (H : Finset (Fin N)) (R : ℤ) (i : Fin N) (g : 2 ≤ #H) :
    renyi a (link σ υ c e H R i) (link σ υ c e' H R i) * .ofReal (exp (cost σ υ α a (e - e') (#H - 1))) ≤
      .ofReal (exp (cost σ υ α a (e - e') #H)) := by
  have hs := slope_nonneg hα
  obtain ⟨m, hm⟩ : ∃ m, #H = m + 1 := ⟨#H - 1, by omega⟩
  have m1 : 1 ≤ m := by omega
  simp only [link, hm, Nat.add_sub_cancel, cost]
  refine (mul_le_mul_left (renyi_gauss_slope hα (hw.trans (width_mono h0 h m1)) ha _ _) _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
  have p3 := left_pos h0 h m1
  have p4 := left_pos h0 h (by omega : 1 ≤ m + 1)
  have hσ : 0 < σ := by linarith
  have q : left σ υ (m + 1) ^ 2 = left σ υ m ^ 2 + σ ^ 2 := by
    rw [left_sq h0 h m1, left_sq h0 h (by omega : 1 ≤ m + 1)]; push_cast; ring
  set A := left σ υ m
  set B := left σ υ (m + 1)
  have d : c i + (R - (∑ j ∈ H, c j + e)) * σ ^ 2 / B ^ 2 - (c i + (R - (∑ j ∈ H, c j + e')) * σ ^ 2 / B ^ 2) =
      -(e - e') * (σ ^ 2 / B ^ 2) := by ring
  have r1 : σ ^ 2 / B ^ 2 ≤ 1 := by rw [div_le_one (by positivity), q]; nlinarith [sq_nonneg A]
  have e1 : a * (a - 1) * (-(e - e') * (σ ^ 2 / B ^ 2)) ^ 2 / (2 * (σ * A / B) ^ 2) =
      a * (a - 1) * (e - e') ^ 2 / 2 * (1 / A ^ 2 - 1 / B ^ 2) := by
    have : σ ^ 2 = B ^ 2 - A ^ 2 := by linarith
    field_simp
    rw [this]
  have e2 : |-(e - e') * (σ ^ 2 / B ^ 2)| ≤ |e - e'| := by
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < σ ^ 2 / B ^ 2)]
    exact mul_le_of_le_one_right (abs_nonneg _) r1
  rw [d, e1]
  have e3 : 2 * a * |-(e - e') * (σ ^ 2 / B ^ 2)| * slope α ≤ 2 * a * |e - e'| * slope α := by
    have : 0 ≤ 2 * a := by linarith
    gcongr
  push_cast
  nlinarith

theorem first_shift (h0 : 0 ≤ υ) (h : υ < σ) (hα : 1 ≤ α) (hw : α ≤ σ * left σ υ 1 / left σ υ 2) (ha : 1 < a)
    (u e e' : ℝ) {m : ℕ} (m1 : 1 ≤ m) :
    renyi a (gauss (left σ υ m) (u + e)) (gauss (left σ υ m) (u + e')) * .ofReal (exp (cost σ υ α a (e - e') m)) ≤
      .ofReal (exp (a * (a - 1) * (e - e') ^ 2 / (2 * (σ ^ 2 - υ ^ 2)) + m * (2 * a * |e - e'| * slope α))) := by
  have p1 := left_pos h0 h (le_refl 1)
  have p2 := left_pos h0 h (by norm_num : 1 ≤ 2)
  have hl : α ≤ left σ υ m := by
    refine hw.trans (le_trans ?_ (left_mono σ υ m1))
    rw [div_le_iff₀ p2, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_left_two h0 h) p1.le
  refine (mul_le_mul_left (renyi_gauss_slope hα hl ha _ _) _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_of_eq ?_))
  have p3 := left_pos h0 h m1
  have q : σ ^ 2 - υ ^ 2 = left σ υ 1 ^ 2 := by rw [left_sq h0 h (le_refl 1)]; simp
  rw [add_sub_add_left_eq_sub, q, cost]
  field_simp
  ring

theorem falls_shift {e e' : ℝ} (c : Fin N → ℝ) (nx : Shown N → Option (Fin N)) (h0 : 0 ≤ υ) (h : υ < σ) (hα : 1 ≤ α)
    (hw : α ≤ σ * left σ υ 1 / left σ υ 2) (ha : 1 < a) : ∀ (k : ℕ) (H : Finset (Fin N)) (R : ℤ) (v : Shown N), 1 ≤ #H →
    renyi a (falls (link σ υ c e) nx k H R v) (falls (link σ υ c e') nx k H R v) ≤ .ofReal (exp (cost σ υ α a (e - e') #H)) := by
  have stay (H : Finset (Fin N)) (v : Shown N) (hH : 1 ≤ #H) :
      renyi a (PMF.pure v) (PMF.pure v) ≤ .ofReal (exp (cost σ υ α a (e - e') #H)) :=
    (renyi_self ha _).le.trans (ENNReal.one_le_ofReal.2 (one_le_exp (cost_nonneg h0 h hα ha _ hH)))
  intro k
  induction k with
  | zero => exact fun H R v hH => stay H v hH
  | succ k ih =>
    intro H R v hH
    simp only [falls]
    cases nx v with
    | none => exact stay H v hH
    | some i =>
      by_cases g : i ∈ H ∧ 2 ≤ #H
      swap
      · simp only [if_neg g]; exact stay H v hH
      simp only [if_pos g]
      have ce := card_erase_of_mem g.1
      refine (renyi_bind_le_mul ha _ _ fun x _ => ih (H.erase i) (R - x) ((i, x) :: v) (by omega)).trans ?_
      rw [ce]
      exact link_shift c h0 h hα hw ha e e' H R i g.2

theorem shift_holds : Shift := fun _ _ _ _ _ e e' c H next k h0 h hα hw ha hH =>
  (renyi_bind_le_mul ha _ _ fun R _ => (renyi_map ha ..).trans
    (falls_shift c (next R) h0 h hα hw ha k H R [] (card_pos.2 hH))).trans
    (first_shift h0 h hα hw ha _ e e' (card_pos.2 hH))

end Graupel.Adaptive
