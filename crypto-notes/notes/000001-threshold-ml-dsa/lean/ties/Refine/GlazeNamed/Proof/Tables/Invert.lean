import Refine.GlazeNamed.Proof.Tables.Checks
import Refine.Glaze.Proof.Normal.Locate
/-! # The program follows the fine series -/
noncomputable section
namespace Refine.Glaze.Tb
open Aeneas Aeneas.Std Rust glaze Real Set

theorem log_step {y z : ℝ} (h : 1 / 2 ≤ z) (h1 : z ≤ y) (h2 : y ≤ z + 1 / 2 ^ 114) : |logb 2 y - logb 2 z| ≤ 1 / 2 ^ 112 := by
  have z0 : 0 < z := by linarith
  have a := log_le_sub_one_of_pos (div_pos (z0.trans_le h1) z0)
  have b : y / z ≤ 1 + 1 / 2 ^ 113 := by rw [div_le_iff₀ z0]; linarith
  have c := log_le_log z0 h1
  have two := log_two_gt_d9
  rw [log_div (by linarith) z0.ne'] at a
  rw [logb, logb, ← sub_div, abs_div, abs_of_pos (log_pos one_lt_two), div_le_iff₀ (log_pos one_lt_two), abs_le]
  constructor <;> linarith
/-- The place that locate gives lies near the true place of the chance. -/
theorem locate_near {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) : let i := (Normal.locate p).1
    i < 7 ∧ ∃ w ∈ Icc (-2 : ℝ) 2, fall i w = p / 2 ^ 192 ∧ 2 ^ i * |2 * ((Normal.locate p).2 / 2 ^ 112) - w| ≤ 45 / 2 ^ 88 := by
  obtain ⟨k1, k2, k3, k4⟩ := Nm.lead h1 h2
  unfold Normal.locate
  dsimp only at k1 k2 k3 k4 ⊢
  generalize 191 - Nat.log 2 p = k at *
  obtain ⟨i1, i2, i3, -⟩ := Nm.piece k k1
  have s := log2_near (((p * 2 ^ k / 2 ^ 78 : ℕ) : ℤ) - 3 * 2 ^ 112) (by rw [abs_le]; omega)
  have p0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have e : logb 2 ((p * 2 ^ k : ℕ) / 2 ^ 192) = logb 2 (p / 2 ^ 192) + k := by
    rw [show ((p * 2 ^ k : ℕ) : ℝ) / 2 ^ 192 = p / 2 ^ 192 * 2 ^ k by push_cast; ring, logb_mul (by positivity) (by positivity),
      logb_pow, logb_self_eq_one one_lt_two, mul_one]
  have half : logb 2 (p / 2 ^ 192) ≤ -1 := by
    rw [logb_le_iff_le_rpow one_lt_two (by positivity), rpow_neg_one, div_le_iff₀ (by positivity)]
    have : (p : ℝ) ≤ 2 ^ 191 := by exact_mod_cast h2
    linarith
  generalize p * 2 ^ k = y at *
  obtain ⟨m, em⟩ : ∃ m, m = y / 2 ^ 78 := ⟨_, rfl⟩
  have m1 : (2 : ℝ) ^ 113 ≤ m := by exact_mod_cast (by omega : 2 ^ 113 ≤ m)
  have m2 : (m : ℝ) * 2 ^ 78 ≤ y := by exact_mod_cast (by omega : m * 2 ^ 78 ≤ y)
  have m3 : (y : ℝ) ≤ m * 2 ^ 78 + 2 ^ 78 := by exact_mod_cast (by omega : y ≤ m * 2 ^ 78 + 2 ^ 78)
  have y1 : (2 : ℝ) ^ 191 ≤ y := by exact_mod_cast k2
  have y2 : (y : ℝ) ≤ 2 ^ 192 := by exact_mod_cast k3.le
  have st := log_step (y := y / 2 ^ 192) (z := m / 2 ^ 114) (by linarith) (by linarith) (by linarith)
  have lo : -1 ≤ logb 2 (y / 2 ^ 192) := by
    rw [le_logb_iff_rpow_le one_lt_two (by positivity), rpow_neg_one]; linarith
  have hi : logb 2 (y / 2 ^ 192) ≤ 0 := logb_nonpos one_lt_two (by positivity) (by linarith)
  rw [← em] at s ⊢
  rw [show (3 + (((m : ℤ) - 3 * 2 ^ 112 : ℤ) : ℝ) / 2 ^ 112) / 4 = m / 2 ^ 114 by push_cast; ring, series] at s
  generalize Normal.chebyshev _ _ = v at s ⊢
  have z : k = 0 → Nat.log 2 k = 0 := fun e => e ▸ Nat.log_zero_right 2
  generalize Nat.log 2 k = i at *
  have P : (0 : ℝ) < 2 ^ i := by positivity
  have a1 : (2 : ℝ) ^ i ≤ -logb 2 (p / 2 ^ 192) := by
    rcases i2 with rfl | i2
    · obtain rfl := z rfl
      linarith
    · have : (2 : ℝ) ^ i ≤ k := by exact_mod_cast i2
      linarith
  have a2 : -logb 2 (p / 2 ^ 192) ≤ 2 * 2 ^ i := by
    have : (k : ℝ) + 1 ≤ 2 ^ (i + 1) := by exact_mod_cast i3
    rw [pow_succ] at this; linarith
  refine ⟨i1, 4 * -logb 2 (p / 2 ^ 192) / 2 ^ i - 6, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [le_sub_iff_add_le, le_div_iff₀ P]; linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ P]; linarith
  · rw [fall, rate, show -(2 ^ i * log 2 / 4 * (4 * -logb 2 (p / 2 ^ 192) / 2 ^ i - 6 + 6)) = log (p / 2 ^ 192) by
      have := (log_pos one_lt_two).ne'; rw [logb]; field_simp; ring, exp_log (by positivity)]
  · obtain ⟨u, eu⟩ : ∃ u, u = 2 * ((k : ℤ) * 2 ^ 112 + v) / 2 ^ i := ⟨_, rfl⟩
    have u1 : 2 ^ i * u ≤ 2 * ((k : ℤ) * 2 ^ 112 + v) := eu ▸ Int.mul_ediv_self_le (by positivity)
    have u2 : 2 * ((k : ℤ) * 2 ^ 112 + v) < 2 ^ i * u + 2 ^ i := eu ▸ Int.lt_mul_ediv_self_add (by positivity)
    have u1 : 2 ^ i * (u : ℝ) ≤ 2 * (k * 2 ^ 112 + v) := by exact_mod_cast u1
    have u2 : 2 * ((k : ℝ) * 2 ^ 112 + v) < 2 ^ i * u + 2 ^ i := by exact_mod_cast u2
    have t : (2 : ℝ) ^ i ≤ 2 ^ 6 := pow_le_pow_right₀ one_le_two (by omega)
    rw [← eu, ← abs_of_pos P, ← abs_mul, abs_of_pos P,
      show 2 ^ i * (2 * (((u - 3 * 2 ^ 112 : ℤ) : ℝ) / 2 ^ 112) - (4 * -logb 2 (p / 2 ^ 192) / 2 ^ i - 6)) =
        2 * (2 ^ i * u) / 2 ^ 112 + 4 * logb 2 (p / 2 ^ 192) by push_cast; field_simp; ring]
    have := abs_le.1 s; have := abs_le.1 st
    rw [abs_le]; constructor <;> linarith
theorem invert_near {rows r} (h : Fits rows r) {p : ℕ} (h1 : 2 ^ 64 ≤ p) (h2 : p ≤ 2 ^ 191) : ∃ i < 7, ∃ w ∈ Icc (-2 : ℝ) 2,
    fall i w = p / 2 ^ 192 ∧ |Normal.invert rows p / 2 ^ 112 - at' (r.getD i []) w| ≤ 1 / 2 ^ 82 := by
  obtain ⟨hi, w, hw, e, n⟩ := locate_near h1 h2
  refine ⟨_, hi, w, hw, e, ?_⟩
  have f := h _ hi
  simp only [fits, monos_eq, ders_eq, decide_eq_true_eq] at f
  unfold Normal.invert
  generalize (Normal.locate p).1 = i at *
  generalize (Normal.locate p).2 = t at *
  generalize ints (rows.val[i]!).val = c at *
  have one : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  have n' := abs_le.1 ((le_mul_of_one_le_left (abs_nonneg _) one).trans n)
  have a := chebyshev_wide (t := t) (by rw [abs_le]; constructor <;> linarith [hw.1, hw.2]) c f.1
  have b := poly_lip (mono c) (w := 2 * (t / 2 ^ 112)) (v := w) (by rw [abs_le]; constructor <;> linarith [hw.1, hw.2])
    (by rw [abs_le]; constructor <;> linarith [hw.1, hw.2])
  have b' : (value 3 ((der (mono c)).map (|·|)) : ℝ) ≤ 2 ^ 113 * 2 ^ i := by exact_mod_cast f.2.2
  have b := b.trans (mul_le_mul_of_nonneg_right b' (abs_nonneg _))
  have θ : w = 2 * cos (arccos (w / 2)) := by rw [cos_arccos (by linarith [hw.1]) (by linarith [hw.2])]; ring
  have d := (ev_le (arccos (w / 2)) _ 0).trans (Int.cast_le.2 f.2.1)
  rw [ev_add, ev_scale, ev_scale, ← clen_cos, ← clen_cos] at d
  have g (l) : poly w (mono l) = 2 * clen (cos (arccos (w / 2))) l := by rw [← poly_mono, ← θ]
  rw [poly_mono, g] at b
  rw [at', g]
  push_cast at d
  have := abs_le.1 a; have := abs_le.1 b; have := abs_le.1 d
  rw [abs_le]; constructor <;> linarith

end Refine.Glaze.Tb
