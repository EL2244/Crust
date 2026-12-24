import Refine.GlazeJoined.Statement.Numbers
import Common.Ladder.Proof.Gaussians
import Mathlib.Analysis.Real.Pi.Bounds
/-! # The table of sizes -/
noncomputable section
namespace Refine.GlazeJoined.Numeric
open Real Finset Common Common.Gauss

/-- Bounds on r^(y^2) and r^(2y + 1) with 100 bits after the point, from a bound a on r: from below with up = 0, from above with up = 1. -/
def walk (a up : ℕ) : ℕ → ℕ × ℕ
  | 0 => (2 ^ 100, a)
  | y + 1 => let x := walk a up y; (x.1 * x.2 / 2 ^ 100 + up, x.2 * (a * a / 2 ^ 100 + up) / 2 ^ 100 + up)
theorem below (m n : ℕ) {x y : ℝ} (h : (m : ℝ) ≤ 2 ^ 100 * x) (h' : (n : ℝ) ≤ 2 ^ 100 * y) : ((m * n / 2 ^ 100 + 0 : ℕ) : ℝ) ≤ 2 ^ 100 * (x * y) := by
  rw [add_zero]
  refine Nat.cast_div_le.trans ?_
  push_cast
  rw [div_le_iff₀ (by norm_num)]
  nlinarith [mul_le_mul h h' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h)]
theorem above (m n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : 2 ^ 100 * x ≤ (m : ℝ)) (h' : 2 ^ 100 * y ≤ (n : ℝ)) :
    2 ^ 100 * (x * y) ≤ ((m * n / 2 ^ 100 + 1 : ℕ) : ℝ) := by
  have a : m * n < (m * n / 2 ^ 100 + 1) * 2 ^ 100 := by omega
  have a : (m : ℝ) * n < ((m * n / 2 ^ 100 + 1 : ℕ) : ℝ) * 2 ^ 100 := by exact_mod_cast a
  nlinarith [mul_le_mul h h' (by positivity) (Nat.cast_nonneg _)]
theorem walk_lo {a : ℕ} {r : ℝ} (h : (a : ℝ) ≤ 2 ^ 100 * r) (y : ℕ) :
    ((walk a 0 y).1 : ℝ) ≤ 2 ^ 100 * r ^ y ^ 2 ∧ ((walk a 0 y).2 : ℝ) ≤ 2 ^ 100 * r ^ (2 * y + 1) := by
  induction y with
  | zero => exact ⟨by norm_num [walk], by simpa [walk] using h⟩
  | succ y ih => exact ⟨(below _ _ ih.1 ih.2).trans_eq (by ring), (below _ _ ih.2 (below _ _ h h)).trans_eq (by ring)⟩
theorem walk_hi {a : ℕ} {r : ℝ} (h0 : 0 ≤ r) (h : 2 ^ 100 * r ≤ (a : ℝ)) (y : ℕ) :
    2 ^ 100 * r ^ y ^ 2 ≤ ((walk a 1 y).1 : ℝ) ∧ 2 ^ 100 * r ^ (2 * y + 1) ≤ ((walk a 1 y).2 : ℝ) := by
  induction y with
  | zero => exact ⟨by norm_num [walk], by simpa [walk] using h⟩
  | succ y ih => exact ⟨Eq.trans_le (by ring) (above _ _ (by positivity) (by positivity) ih.1 ih.2),
      Eq.trans_le (by ring) (above _ _ (by positivity) (by positivity) ih.2 (above _ _ h0 h0 h h))⟩
theorem base : |exp (-(1 / 2048)) - 1267031781299721506529526751570 / 2 ^ 100| ≤ 1 / 2 ^ 100 := by
  have z := Real.exp_bound (x := -(1 / 2048)) (by rw [abs_le]; constructor <;> norm_num) (n := 10) (by norm_num)
  rw [abs_le] at z ⊢
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at z
  norm_num at z ⊢
  constructor <;> linarith [z.1, z.2]
theorem total : 80212104788192016077 / 10 ^ 18 ≤ theta 32 0 ∧ theta 32 0 ≤ 80212104788192016078 / 10 ^ 18 := by
  have lo := Real.pi_gt_d20
  have hi := Real.pi_lt_d20
  have e : (32 : ℝ) * √(2 * π) = √(2048 * π) := by
    rw [show 2048 * π = 32 ^ 2 * (2 * π) by ring, Real.sqrt_mul (x := 32 ^ 2) (by norm_num), Real.sqrt_sq (by norm_num)]
  have a : 80212104788192016077 / 10 ^ 18 ≤ √(2048 * π) := Real.le_sqrt_of_sq_le (by norm_num at lo ⊢; linarith)
  have b : √(2048 * π) ≤ 802121047881920160775 / 10 ^ 19 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num at hi ⊢; linarith⟩
  refine ⟨a.trans (e ▸ le_theta_zero (by norm_num)), ?_⟩
  have d := Common.Ladder.delta_le_two (s := 32) (by norm_num)
  have x0 := exp_pos (-2 * π ^ 2 * 32 ^ 2)
  have x1 : exp (-2 * π ^ 2 * 32 ^ 2) ≤ 2⁻¹ ^ 100 := by
    have : exp (-1 : ℝ) ≤ 2⁻¹ := by rw [exp_neg]; exact inv_anti₀ two_pos (by linarith [add_one_le_exp (1 : ℝ)])
    refine (exp_le_exp.2 (show _ ≤ (100 : ℕ) * (-1 : ℝ) by push_cast; nlinarith)).trans ?_
    rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le this _
  generalize exp (-2 * π ^ 2 * 32 ^ 2) = x at *
  have i : (1 - x)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by norm_num at x1 ⊢; linarith)
  have p : x ^ 4 ≤ x := pow_le_of_le_one x0.le (by norm_num at x1; linarith) (by norm_num)
  have : delta 32 ≤ 6 * 2⁻¹ ^ 100 := by nlinarith [mul_le_mul p i (inv_nonneg.2 (by norm_num at x1; linarith)) x0.le]
  rw [theta_zero_eq (by norm_num), e]
  refine (mul_le_mul b (add_le_add_right this 1) (by linarith [delta_nonneg (32 : ℝ)]) (by norm_num)).trans (by norm_num)
/-- The step of the table at y. -/
def cellAt (y : ℕ) : ℕ := sizes[y]! - if y = 0 then 0 else sizes[y - 1]!
theorem checked : sizes.length = 191 ∧ (∀ x < 191, sizes[x]! = ∑ y ∈ range (x + 1), cellAt y) ∧ ∀ y < 191, let c := if y = 0 then 2 ^ 31 else 2 ^ 32
    cellAt y * (80212104788192016078 * 2 ^ 100) ≤ c * (walk 1267031781299721506529526751569 0 y).1 * 10 ^ 18 ∧
    c * (walk 1267031781299721506529526751571 1 y).1 * 10 ^ 18 < (cellAt y + 1) * (80212104788192016077 * 2 ^ 100) := by
  unfold cellAt sizes glaze_joined.short.SIZES; decide +kernel
theorem cell_eq (y : ℕ) (hy : y < 191) : ⌊(if y = 0 then 2 ^ 31 else 2 ^ 32) * (gauss 32 0 y).toReal⌋₊ = cellAt y := by
  obtain ⟨h1, h2⟩ := checked.2.2 y hy
  obtain ⟨t1, t2⟩ := total
  have b := abs_le.1 base
  have lo := (walk_lo (a := 1267031781299721506529526751569) (r := exp (-(1 / 2048))) (by norm_num at b ⊢; linarith [b.1]) y).1
  have hi := (walk_hi (a := 1267031781299721506529526751571) (exp_pos (-(1 / 2048))).le (by norm_num at b ⊢; linarith [b.2]) y).1
  have e : rho 32 (((y : ℤ) : ℝ) - 0) = exp (-(1 / 2048)) ^ y ^ 2 := by rw [rho, ← exp_nat_mul]; congr 1; push_cast; ring
  have w0 : 0 < exp (-(1 / 2048) : ℝ) ^ y ^ 2 := by positivity
  rw [gauss_apply_real (by norm_num), e]
  generalize exp (-(1 / 2048) : ℝ) ^ y ^ 2 = w at *
  have c : ((if y = 0 then 2 ^ 31 else 2 ^ 32 : ℕ) : ℝ) = if y = 0 then 2 ^ 31 else 2 ^ 32 := by split_ifs <;> norm_num
  have h1 := (Nat.cast_le (α := ℝ)).2 h1
  have h2 := (Nat.cast_lt (α := ℝ)).2 h2
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, c] at h1 h2
  have c0 : (0 : ℝ) < if y = 0 then 2 ^ 31 else 2 ^ 32 := by split_ifs <;> norm_num
  generalize (if y = 0 then 2 ^ 31 else 2 ^ 32 : ℝ) = k at *
  have n0 : (0 : ℝ) ≤ cellAt y := Nat.cast_nonneg _
  push_cast at h1 h2
  rw [Nat.floor_eq_iff (by positivity), ← mul_div_assoc, le_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left t2 n0, mul_le_mul_of_nonneg_left lo c0.le]
  · nlinarith [mul_le_mul_of_nonneg_left t1 (add_nonneg n0 zero_le_one), mul_le_mul_of_nonneg_left hi c0.le]
theorem sizes' : Sizes := by
  refine List.ext_getElem (by simp [checked.1]) fun x h _ => ?_
  have hx : x < 191 := checked.1 ▸ h
  rw [List.getElem_map, List.getElem_range, ← getElem!_pos sizes x h, checked.2.1 x hx, Glaze.Game.Joined.sizes]
  exact sum_congr rfl fun y hy => (cell_eq y (by have := mem_range.1 hy; omega)).symm

end Refine.GlazeJoined.Numeric
