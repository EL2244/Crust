import Rime.Mldsa87.Proof.MarkNumSum
import Rime.Mldsa87.Proof.MarkPolySpec
noncomputable section
namespace Rime.Lemmas.OneRound.Mark
open Classical Finset

theorem log_eleven : 2.3976 ≤ Real.log 11 ∧ Real.log 11 ≤ 2.398 := by
  have l : Real.log (2 ^ 211) ≤ Real.log (11 ^ 61) := Real.log_le_log (by positivity) (by norm_num)
  have u : Real.log (11 ^ 37) ≤ Real.log (2 ^ 128) := Real.log_le_log (by positivity) (by norm_num)
  simp only [Real.log_pow] at l u
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  push_cast at l u
  constructor <;> linarith
theorem level_ge {A : ℝ} (h0 : 0 < A) (h : A ≤ 1 / 2 ^ 43) : 30.8 ≤ level A := by
  have l : Real.log (2 ^ 43) ≤ Real.log (1 / A) :=
    Real.log_le_log (by positivity) (by rw [le_div_iff₀ h0]; rw [le_div_iff₀ (by positivity)] at h; linarith)
  rw [Real.log_pow] at l
  have := Real.log_two_gt_d9
  push_cast at l
  unfold level; linarith
def room (A : ℝ) : ℝ := half A * Real.log 11 - level A
theorem half_bounds {A : ℝ} (h : 0 ≤ level A) :
    2 * level A ≤ half A * Real.log 11 ∧ half A * Real.log 11 < 2 * level A + Real.log 11 := by
  have l : 0 < Real.log 11 := by linarith [log_eleven.1]
  have a : 2 * level A / Real.log 11 ≤ half A := Nat.le_ceil _
  have b : (half A : ℝ) < 2 * level A / Real.log 11 + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ l] at a
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ l] at b
  exact ⟨a, by linarith⟩
theorem node_mem {N j : ℕ} {ρ : ℝ} (h : 0 < ρ) (hj : j ∈ Ico 1 (2 * N)) : 0 < node N ρ j ∧ node N ρ j ≤ ρ := by
  have p := Sums.sin_pos (mem_Ico.1 hj).1 (mem_Ico.1 hj).2
  push_cast at p
  exact ⟨mul_pos h (by positivity), mul_le_of_le_one_right h.le (Real.sin_sq_le_one _)⟩
theorem total_eq {s A : ℝ} (hs : 0 < s) (n0 : 0 < half A) (r0 : 0 < room A) :
    total s A = 96 * s ^ 2 * (4 * (half A : ℝ) ^ 2 - 1) / (11 * room A) := by
  have ρ0 : 0 < reach s A := by unfold reach; unfold room at r0; positivity
  have w := Sums.weights (n := 2 * half A) (by omega)
  push_cast at w
  have e : total s A = 1 / reach s A * ∑ j ∈ Ico 1 (2 * half A), 1 / Real.sin (j * Real.pi / (2 * half A)) ^ 2 := by
    rw [total, places, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [signs, factor, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (node_mem ρ0 hj).1, node, one_div_mul_one_div]
  rw [e, w, show reach s A = 11 * room A / (288 * s ^ 2) from rfl]
  field_simp; ring
theorem error_eq {s A : ℝ} (hs : 0 < s) (h0 : 0 < A) (r0 : 0 < room A) :
    error (8 * s ^ 2) (half A) (reach s A) = 774.72 * half A * s ^ 2 * A / (11 * Real.exp 1 * room A) := by
  have x : 36 * (8 * s ^ 2) * reach s A / 11 = half A * Real.log 11 - (Real.log (1 / A) + 1) := by
    rw [reach, level]; field_simp; ring
  rw [error, x, Real.exp_sub, Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num),
    show reach s A = 11 * room A / (288 * s ^ 2) from rfl]
  field_simp; ring
theorem numbers : Numbers := by
  intro s A hs h0 hA
  have L := level_ge h0 hA
  obtain ⟨a, b⟩ := half_bounds (A := A) (by linarith)
  obtain ⟨l, u⟩ := log_eleven
  have r : room A = half A * Real.log 11 - level A := rfl
  have r0 : 0 < room A := by linarith
  have n0 : 0 < half A := Nat.pos_of_ne_zero fun e => by rw [e] at a; simp at a; linarith
  have n1 : (1 : ℝ) ≤ half A := by exact_mod_cast n0
  have s2 : 0 < s ^ 2 := by positivity
  have ρ : reach s A = 11 * room A / (288 * s ^ 2) := rfl
  have ρ0 : 0 < reach s A := by rw [ρ]; positivity
  have sρ : s ^ 2 * reach s A = 11 * room A / 288 := by rw [ρ]; field_simp
  refine ⟨n0, ρ0, by nlinarith, by nlinarith, fun j hj => node_mem ρ0 hj, ?_, ?_, ?_⟩
  · rw [total_eq hs n0 r0]
    have : 0 < 4 * (half A : ℝ) ^ 2 - 1 := by nlinarith
    positivity
  · rw [total_eq hs n0 r0, div_le_iff₀ (by positivity)]
    have key : 384 * (half A : ℝ) ^ 2 ≤ 267.63 * (level A * room A) := by
      have l2 : 5.74848 ≤ Real.log 11 ^ 2 := by nlinarith
      have p : 948 ≤ level A * room A := by nlinarith
      have q : (half A * Real.log 11) ^ 2 ≤ 4 * (level A * room A) + 5.76 := by
        have : (half A * Real.log 11 - 2 * level A) ^ 2 ≤ 5.76 := by nlinarith
        rw [r]; nlinarith
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < 5.74848 by norm_num)
      have := mul_le_mul_of_nonneg_left l2 (sq_nonneg (half A : ℝ))
      rw [mul_pow] at q
      linarith
    nlinarith [mul_le_mul_of_nonneg_left key s2.le]
  · rw [error_eq hs h0 r0, div_le_iff₀ (by positivity)]
    have e := Real.exp_one_gt_d9
    have k1 : 1.1988 * half A ≤ room A := by nlinarith
    have k2 : 3.2586 * half A ≤ Real.exp 1 * room A := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left k2 (show 0 ≤ s ^ 2 * A by positivity), mul_pos s2 h0]
theorem grid : Grid := by
  intro s A M hs h0 hA wide hM j hj
  obtain ⟨-, -, -, top, pos, -⟩ := numbers s A hs h0 hA
  have one : named s A j ≤ 1 := (pos j hj).2.trans (by nlinarith [show 0 < s ^ 2 by positivity])
  have M0 : (0 : ℝ) < M := by exact_mod_cast hM
  have z0 := (pos j hj).1
  generalize named s A j = z at *
  refine ⟨Nat.floor_le_of_le (by nlinarith), ?_⟩
  have a := Nat.floor_le (show 0 ≤ z * M by positivity)
  have b := Nat.lt_floor_add_one (z * M)
  rw [show (⌊z * M⌋₊ : ℝ) / M - z = (⌊z * M⌋₊ - z * M) / M by field_simp, abs_div, abs_of_pos M0]
  gcongr
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem cheap : Cheap := by
  intro s A η hs hA hη
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have l : Real.log (1 / A) ≤ Real.log (2 ^ 690) :=
    Real.log_le_log (by positivity) ((one_div_le (by positivity) A0).1 hA)
  rw [Real.log_pow] at l
  have four : Real.exp (4 / 3) ≤ 4 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (4 / 3) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4).trans (by norm_num)
  have e : Real.exp ((level A + 3) / 3) ≤ 2 ^ 230 * 4 := by
    refine (Real.exp_le_exp.2 (show _ ≤ (230 : ℕ) * Real.log 2 + 4 / 3 by unfold level; push_cast at l ⊢; linarith)).trans ?_
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos]
    gcongr
  have split : (2 : ℝ) ^ 1280 = 2 ^ 640 * 2 ^ 400 * 2 ^ 230 * 2 ^ 10 := by rw [← pow_add, ← pow_add, ← pow_add]
  have one (n : ℕ) : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have a := one 640; have b := one 400; have c := one 230
  rw [split] at hη
  generalize (2 : ℝ) ^ 640 = x at *; generalize (2 : ℝ) ^ 400 = y at *; generalize (2 : ℝ) ^ 230 = w at *
  have k : s ^ 2 * η ≤ 1 / (x * w * 2 ^ 10) :=
    (mul_le_mul_of_nonneg_left hη (sq_nonneg s)).trans ((mul_le_mul_of_nonneg_right hs (by positivity)).trans
      (le_of_eq (by field_simp)))
  constructor
  · calc _ = 96 * (s ^ 2 * η) * Real.exp ((level A + 3) / 3) := by ring
      _ ≤ 96 * (1 / (x * w * 2 ^ 10)) * (w * 4) := by gcongr
      _ = 3 / 8 * (1 / x) := by field_simp; norm_num
      _ ≤ 1 / x := mul_le_of_le_one_left (by positivity) (by norm_num)
  · have : 1 / (x * w * 2 ^ 10) ≤ 1 / (1 * 1 * 2 ^ 10) := by gcongr
    norm_num at this k ⊢
    nlinarith
end Rime.Lemmas.OneRound.Mark
