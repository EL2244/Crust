import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S.Orth.F
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem psi_zero (w x : ℝ) : psi w x 0 = 1 := rfl
theorem psi_one (w x : ℝ) : psi w x 1 = x / w := rfl
theorem psi_succ_succ (w x : ℝ) (n : ℕ) :
    psi w x (n + 2) = (x * psi w x (n + 1) - ((n : ℝ) + 1) * psi w x n) / w := rfl

theorem hasDerivAt_psi (w x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => psi w y (n + 1)) (((n : ℝ) + 1) / w * psi w x n) x := by
  have key : ∀ n : ℕ, (∀ x : ℝ, HasDerivAt (fun y => psi w y (n + 1)) (((n : ℝ) + 1) / w * psi w x n) x) ∧
      (∀ x : ℝ, HasDerivAt (fun y => psi w y (n + 1 + 1))
        ((((n + 1 : ℕ) : ℝ) + 1) / w * psi w x (n + 1)) x) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun x => ?_, fun x => ?_⟩
      · have hf : (fun y => psi w y (0 + 1)) = fun y => y / w := funext fun y => psi_one w y
        rw [hf]
        exact ((hasDerivAt_id' x).div_const w).congr_deriv (by simp [psi_zero])
      · have hf : (fun y => psi w y (0 + 1 + 1)) = fun y => (y * (y / w) - 1) / w := by
          funext y
          show psi w y (0 + 2) = _
          rw [psi_succ_succ, psi_one, psi_zero]; simp
        rw [hf]
        have h := (((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).div_const w)).sub_const 1).div_const w
        refine h.congr_deriv ?_
        simp [psi_one]; ring
    | succ k ih =>
      refine ⟨ih.2, fun x => ?_⟩
      have hf : (fun y => psi w y (k + 1 + 1 + 1)) =
          fun y => (y * psi w y (k + 1 + 1) - (((k + 1 : ℕ) : ℝ) + 1) * psi w y (k + 1)) / w := by
        funext y; exact psi_succ_succ w y (k + 1)
      rw [hf]
      have h := (((hasDerivAt_id' x).fun_mul (ih.2 x)).fun_sub
        ((ih.1 x).const_mul (((k + 1 : ℕ) : ℝ) + 1))).div_const w
      refine h.congr_deriv ?_
      have hA : psi w x (k + 1 + 1) = (x * psi w x (k + 1) - ((k : ℝ) + 1) * psi w x k) / w :=
        psi_succ_succ w x k
      rw [hA]
      push_cast
      ring
  exact (key n).1 x

theorem hasDerivAt_gN (w x : ℝ) : HasDerivAt (gN w) (-(x / w) * gN w x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -y ^ 2 / (2 * w)) (-((2 : ℕ) * x ^ (2 - 1)) / (2 * w)) x :=
    ((hasDerivAt_pow 2 x).neg).div_const (2 * w)
  have h2 := (h1.exp).div_const (√(2 * Real.pi * w))
  have hf : gN w = fun y => Real.exp (-y ^ 2 / (2 * w)) / √(2 * Real.pi * w) := rfl
  rw [hf]
  refine h2.congr_deriv ?_
  norm_num
  ring

theorem hasDerivAt_gNpsi (w x : ℝ) (n : ℕ) :
    HasDerivAt (fun y => gN w y * psi w y n) (-(gN w x * psi w x (n + 1))) x := by
  cases n with
  | zero =>
    have hf : (fun y => gN w y * psi w y 0) = gN w := by funext y; simp [psi_zero]
    rw [hf]
    exact (hasDerivAt_gN w x).congr_deriv (by rw [psi_one]; ring)
  | succ k =>
    have h := (hasDerivAt_gN w x).fun_mul (hasDerivAt_psi w x k)
    refine h.congr_deriv ?_
    rw [psi_succ_succ]; ring

theorem psi_le_poly {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |psi w x n| ≤ C * (1 + x ^ 2) ^ n := by
  have hx1 : ∀ x : ℝ, |x| ≤ 1 + x ^ 2 := by
    intro x; nlinarith [abs_nonneg x, sq_abs x, sq_nonneg (|x| - 1)]
  have key : ∀ n : ℕ, (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |psi w x n| ≤ C * (1 + x ^ 2) ^ n) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |psi w x (n + 1)| ≤ C * (1 + x ^ 2) ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨⟨1, by norm_num, fun x => by simp [psi_zero]⟩, ⟨1 / w, by positivity, fun x => ?_⟩⟩
      rw [psi_one, abs_div, abs_of_pos hw, zero_add, pow_one, div_le_iff₀ hw]
      have := hx1 x
      field_simp
      linarith
    | succ k ih =>
      obtain ⟨⟨C0, hC0, h0⟩, ⟨C1, hC1, h1⟩⟩ := ih
      refine ⟨⟨C1, hC1, h1⟩, ⟨(C1 + ((k : ℝ) + 1) * C0) / w, by positivity, fun x => ?_⟩⟩
      rw [show k + 1 + 1 = k + 2 by ring, psi_succ_succ, abs_div, abs_of_pos hw]
      have hA : 1 ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg x]
      have hp0 : 0 ≤ (1 + x ^ 2) ^ k := by positivity
      have e1 : |x * psi w x (k + 1)| ≤ C1 * (1 + x ^ 2) ^ (k + 2) := by
        rw [abs_mul]
        calc |x| * |psi w x (k + 1)| ≤ (1 + x ^ 2) * (C1 * (1 + x ^ 2) ^ (k + 1)) :=
              mul_le_mul (hx1 x) (h1 x) (abs_nonneg _) (by positivity)
          _ = C1 * (1 + x ^ 2) ^ (k + 2) := by ring
      have e2 : |((k : ℝ) + 1) * psi w x k| ≤ ((k : ℝ) + 1) * C0 * (1 + x ^ 2) ^ (k + 2) := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
        have h2 : (1 + x ^ 2) ^ k ≤ (1 + x ^ 2) ^ (k + 2) := pow_le_pow_right₀ hA (by omega)
        calc ((k : ℝ) + 1) * |psi w x k| ≤ ((k : ℝ) + 1) * (C0 * (1 + x ^ 2) ^ k) :=
              mul_le_mul_of_nonneg_left (h0 x) (by positivity)
          _ ≤ ((k : ℝ) + 1) * (C0 * (1 + x ^ 2) ^ (k + 2)) := by gcongr
          _ = ((k : ℝ) + 1) * C0 * (1 + x ^ 2) ^ (k + 2) := by ring
      rw [div_le_iff₀ hw]
      calc |x * psi w x (k + 1) - ((k : ℝ) + 1) * psi w x k|
          ≤ |x * psi w x (k + 1)| + |((k : ℝ) + 1) * psi w x k| := abs_sub _ _
        _ ≤ C1 * (1 + x ^ 2) ^ (k + 2) + ((k : ℝ) + 1) * C0 * (1 + x ^ 2) ^ (k + 2) := add_le_add e1 e2
        _ = (C1 + ((k : ℝ) + 1) * C0) / w * (1 + x ^ 2) ^ (k + 2) * w := by field_simp
  exact (key n).1

theorem gNpsi_le {w : ℝ} (hw : 0 < w) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, |gN w x * psi w x n| ≤ K * Real.exp (-x ^ 2 / (4 * w)) := by
  obtain ⟨C, hC, hb⟩ := psi_le_poly hw n
  refine ⟨C * ((n ! : ℝ) * (4 * w) ^ n * Real.exp (1 / (4 * w))) / √(2 * Real.pi * w), by positivity,
    fun x => ?_⟩
  have hs : 0 < √(2 * Real.pi * w) := Real.sqrt_pos.2 (by positivity)
  have hu : (0 : ℝ) ≤ (1 + x ^ 2) / (4 * w) := by positivity
  have hpow : (1 + x ^ 2) ^ n ≤ (n ! : ℝ) * (4 * w) ^ n * Real.exp ((1 + x ^ 2) / (4 * w)) := by
    have h := Real.pow_div_factorial_le_exp _ hu n
    have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
    calc (1 + x ^ 2) ^ n ≤ Real.exp ((1 + x ^ 2) / (4 * w)) * ((4 * w) ^ n * (n ! : ℝ)) := h
      _ = _ := by ring
  have hg : gN w x = Real.exp (-x ^ 2 / (2 * w)) / √(2 * Real.pi * w) := rfl
  rw [abs_mul, hg, abs_of_nonneg (by positivity)]
  have hexp : Real.exp (-x ^ 2 / (2 * w)) * Real.exp ((1 + x ^ 2) / (4 * w)) =
      Real.exp (1 / (4 * w)) * Real.exp (-x ^ 2 / (4 * w)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp; ring
  calc Real.exp (-x ^ 2 / (2 * w)) / √(2 * Real.pi * w) * |psi w x n|
      ≤ Real.exp (-x ^ 2 / (2 * w)) / √(2 * Real.pi * w) *
          (C * ((n ! : ℝ) * (4 * w) ^ n * Real.exp ((1 + x ^ 2) / (4 * w)))) := by
        gcongr
        exact (hb x).trans (mul_le_mul_of_nonneg_left hpow hC)
    _ = C * ((n ! : ℝ) * (4 * w) ^ n) / √(2 * Real.pi * w) *
          (Real.exp (-x ^ 2 / (2 * w)) * Real.exp ((1 + x ^ 2) / (4 * w))) := by ring
    _ = _ := by rw [hexp]; ring

end Rime.Lemmas.Sampler.S.Orth.F
