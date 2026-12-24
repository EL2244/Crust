import Rime.Proof.Lemmas.Laws.GHermLin
import Rime.Proof.Lemmas.Sampler.SDefs

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S
open Mldsa.LawG

theorem psi_succ_succ (W x : ℝ) (n : ℕ) :
    psi W x (n + 2) = (x * psi W x (n + 1) - ((n : ℝ) + 1) * psi W x n) / W := rfl

theorem psiM_succ_succ (W X : ℝ) (n : ℕ) :
    psiM W X (n + 2) = (X * psiM W X (n + 1) + ((n : ℝ) + 1) * psiM W X n) / W := rfl

theorem psi_sq_eq_He {s : ℝ} (hs : 0 < s) (x : ℝ) : ∀ n : ℕ,
    psi (s ^ 2) x n = (s⁻¹) ^ n * He n (x / s)
  | 0 => by simp [psi, He_zero]
  | 1 => by
    have hs0 : s ≠ 0 := hs.ne'
    simp only [psi, He_one, pow_one]
    field_simp
  | n + 2 => by
    have hs0 : s ≠ 0 := hs.ne'
    rw [psi_succ_succ, psi_sq_eq_He hs x (n + 1), psi_sq_eq_He hs x n, He_succ_succ]
    simp only [inv_pow]
    field_simp
    ring

theorem psi_eq_He {W : ℝ} (hW : 0 < W) (x : ℝ) (n : ℕ) :
    psi W x n = ((√W)⁻¹) ^ n * He n (x / √W) := by
  have h := psi_sq_eq_He (Real.sqrt_pos.2 hW) x n
  rwa [Real.sq_sqrt hW.le] at h

theorem psi_zero (W x : ℝ) : psi W x 0 = 1 := rfl
theorem psi_one (W x : ℝ) : psi W x 1 = x / W := rfl
theorem psiM_zero (W X : ℝ) : psiM W X 0 = 1 := rfl
theorem psiM_one (W X : ℝ) : psiM W X 1 = X / W := rfl

theorem psiM_nonneg {W X : ℝ} (hW : 0 < W) (hX : 0 ≤ X) : ∀ n, 0 ≤ psiM W X n
  | 0 => by simp [psiM]
  | 1 => by simp only [psiM]; positivity
  | n + 2 => by
    rw [psiM_succ_succ]
    have h1 := psiM_nonneg hW hX (n + 1)
    have h0 := psiM_nonneg hW hX n
    positivity

theorem abs_psi_le {W x X : ℝ} (hW : 0 < W) (hx : |x| ≤ X) : ∀ n, |psi W x n| ≤ psiM W X n
  | 0 => by simp [psi, psiM]
  | 1 => by
    simp only [psi, psiM, abs_div, abs_of_pos hW]
    exact div_le_div_of_nonneg_right hx hW.le
  | n + 2 => by
    have hX : 0 ≤ X := (abs_nonneg x).trans hx
    rw [psi_succ_succ, psiM_succ_succ, abs_div, abs_of_pos hW]
    apply div_le_div_of_nonneg_right _ hW.le
    have h1 := abs_psi_le hW hx (n + 1)
    have h0 := abs_psi_le hW hx n
    have hm1 := psiM_nonneg hW hX (n + 1)
    calc |x * psi W x (n + 1) - ((n : ℝ) + 1) * psi W x n|
        ≤ |x| * |psi W x (n + 1)| + ((n : ℝ) + 1) * |psi W x n| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      _ ≤ X * psiM W X (n + 1) + ((n : ℝ) + 1) * psiM W X n := by
          gcongr

theorem psiM_mono {W X X' : ℝ} (hW : 0 < W) (hX : 0 ≤ X) (hXX : X ≤ X') : ∀ n, psiM W X n ≤ psiM W X' n
  | 0 => le_rfl
  | 1 => by simp only [psiM]; exact div_le_div_of_nonneg_right hXX hW.le
  | n + 2 => by
    rw [psiM_succ_succ, psiM_succ_succ]
    apply div_le_div_of_nonneg_right _ hW.le
    have h1 := psiM_mono hW hX hXX (n + 1)
    have h0 := psiM_mono hW hX hXX n
    have hn1 := psiM_nonneg hW hX (n + 1)
    have hn1' := psiM_nonneg hW (hX.trans hXX) (n + 1)
    have : X * psiM W X (n + 1) ≤ X' * psiM W X' (n + 1) := mul_le_mul hXX h1 hn1 (hX.trans hXX)
    nlinarith

theorem psi_scale {T w : ℝ} (hT : T ≠ 0) (hw : w ≠ 0) (x : ℝ) : ∀ n,
    psi (T ^ 2 * w) (T * x) n = psi w x n / T ^ n
  | 0 => by simp [psi]
  | 1 => by simp only [psi, pow_one]; field_simp
  | n + 2 => by
    rw [psi_succ_succ, psi_succ_succ, psi_scale hT hw x (n + 1), psi_scale hT hw x n]
    field_simp
    ring

theorem psiM_scale {T w : ℝ} (hT : T ≠ 0) (hw : w ≠ 0) (X : ℝ) : ∀ n,
    psiM (T ^ 2 * w) (T * X) n = psiM w X n / T ^ n
  | 0 => by simp [psiM]
  | 1 => by simp only [psiM, pow_one]; field_simp
  | n + 2 => by
    rw [psiM_succ_succ, psiM_succ_succ, psiM_scale hT hw X (n + 1), psiM_scale hT hw X n]
    field_simp
    ring

theorem gN_pos {W : ℝ} (hW : 0 < W) (x : ℝ) : 0 < gN W x := by
  unfold gN; have := Real.pi_pos; positivity

theorem gN_scale {T : ℝ} (hT : 0 < T) (w x : ℝ) : gN (T ^ 2 * w) (T * x) = gN w x / T := by
  unfold gN
  have h1 : 2 * Real.pi * (T ^ 2 * w) = T ^ 2 * (2 * Real.pi * w) := by ring
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hT.le]
  have h2 : -(T * x) ^ 2 / (2 * (T ^ 2 * w)) = -x ^ 2 / (2 * w) := by
    rcases eq_or_ne w 0 with h | h
    · simp [h]
    · field_simp
  rw [h2, div_div, mul_comm T]

theorem psi_mul {W : ℝ} (hW : 0 < W) (x : ℝ) (j k : ℕ) :
    psi W x j * psi W x k = ∑ i ∈ range (min j k + 1),
      ((i ! * j.choose i * k.choose i : ℕ) : ℝ) / W ^ i * psi W x (j + k - 2 * i) := by
  set s := √W with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 hW
  have hW2 : W = s ^ 2 := (Real.sq_sqrt hW.le).symm
  rw [hW2, psi_sq_eq_He hs, psi_sq_eq_He hs, mul_mul_mul_comm, herm_lin j k (x / s), mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hij : 2 * i ≤ j + k := by simp at hi; omega
  rw [psi_sq_eq_He hs]
  have e : (s⁻¹) ^ j * (s⁻¹) ^ k = (s ^ 2)⁻¹ ^ i * (s⁻¹) ^ (j + k - 2 * i) := by
    rw [← pow_add, inv_pow, inv_pow, inv_pow, ← pow_mul, ← mul_inv, ← pow_add]
    congr 2; omega
  rw [← mul_assoc, e]
  have hs0 : s ≠ 0 := hs.ne'
  simp only [inv_pow]
  field_simp

end Rime.Lemmas.Sampler.S
