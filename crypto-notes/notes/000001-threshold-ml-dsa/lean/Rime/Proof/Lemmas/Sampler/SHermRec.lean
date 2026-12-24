import Rime.Proof.Lemmas.Sampler.SHermCoef
import Rime.Proof.Lemmas.Sampler.SHermS0
import Rime.Proof.Lemmas.Sampler.SHermSum
import Rime.Proof.Lemmas.Sampler.SStmt

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S
open Mldsa.LawG

theorem psi_succ' (W x : ℝ) (m : ℕ) : psi W x (m + 1) = (x * psi W x m - m * psi W x (m - 1)) / W := by
  cases m with
  | zero => simp [psi]
  | succ k => rw [psi_succ_succ]; push_cast; simp

private theorem psiM_le_beM_aux {W : ℝ} (hW : 0 < W) (X : ℝ) : ∀ n, psiM W |X| n ≤ beM W X n
  | 0 => le_rfl
  | 1 => by
    simp only [psiM, beM]
    apply div_le_div_of_nonneg_right _ hW.le
    rw [one_mul]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  | n + 2 => by
    rw [psiM_succ_succ]
    have h1 := psiM_le_beM_aux hW X (n + 1)
    have h0 := psiM_le_beM_aux hW X n
    have hb0 := (beM_pos' hW X n).le
    have hm1 := psiM_nonneg hW (abs_nonneg X) (n + 1)
    have e1 : beM W X (n + 1) = beM W X n * (|X| + √(W * ((n : ℝ) + 1))) / W := rfl
    have e2 : beM W X (n + 2) = beM W X (n + 1) * (|X| + √(W * (((n + 1 : ℕ) : ℝ) + 1))) / W := rfl
    rw [e2]
    apply div_le_div_of_nonneg_right _ hW.le
    have sq1 : √(W * ((n : ℝ) + 1)) * √(W * (((n + 1 : ℕ) : ℝ) + 1)) ≥ W * ((n : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.le_sqrt_of_sq_le
      push_cast; nlinarith
    have hX := abs_nonneg X
    have s1 := Real.sqrt_nonneg (W * ((n : ℝ) + 1))
    have s2 := Real.sqrt_nonneg (W * (((n + 1 : ℕ) : ℝ) + 1))
    have key : ((n : ℝ) + 1) * beM W X n ≤ beM W X (n + 1) * √(W * (((n + 1 : ℕ) : ℝ) + 1)) := by
      rw [e1, div_mul_eq_mul_div, le_div_iff₀ hW]
      have : beM W X n * (|X| + √(W * ((n : ℝ) + 1))) * √(W * (((n + 1 : ℕ) : ℝ) + 1)) ≥
          beM W X n * (√(W * ((n : ℝ) + 1)) * √(W * (((n + 1 : ℕ) : ℝ) + 1))) := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ hb0
        nlinarith
      nlinarith
    have : |X| * psiM W |X| (n + 1) ≤ |X| * beM W X (n + 1) := mul_le_mul_of_nonneg_left h1 hX
    have : ((n : ℝ) + 1) * psiM W |X| n ≤ ((n : ℝ) + 1) * beM W X n :=
      mul_le_mul_of_nonneg_left h0 (by positivity)
    nlinarith

theorem hasSum_shift1 {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fun n => if 1 ≤ n then f (n - 1) else 0) s := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using h

theorem hasSum_shiftj (j : ℕ) {f : ℕ → ℝ} {s : ℝ} (h : HasSum f s) :
    HasSum (fun n => if j ≤ n then f (n - j) else 0) s := by
  rw [← hasSum_nat_add_iff' j]
  have e : ∑ i ∈ Finset.range j, (if j ≤ i then f (i - j) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by simp at hi; simp [show ¬ j ≤ i by omega]
  rw [e, sub_zero]
  simpa using h

section
variable {A W : ℝ} (hA : 0 < A) (hAW : A < W) (l X : ℝ)
include hA hAW

theorem summable_t (k : ℕ) : Summable (fun n => aC A l n * psi W X (n + k)) := by
  have hW : 0 < W := hA.trans hAW
  refine Summable.of_norm_bounded (summable_maj hA hAW l X k) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_aC_le hA.le l n
  have h2 := (abs_psi_le hW (le_refl |X|) (n + k)).trans (psiM_le_beM_aux hW X (n + k))
  exact mul_le_mul h1 h2 (abs_nonneg _) (alM_nonneg A l n)

theorem S_rec (k : ℕ) :
    (W - A) * ∑' n, aC A l n * psi W X (n + (k + 1)) =
      (X - l) * ∑' n, aC A l n * psi W X (n + k) - k * ∑' n, aC A l n * psi W X (n + (k - 1)) := by
  have hW : 0 < W := hA.trans hAW
  set t : ℕ → ℕ → ℝ := fun j n => aC A l n * psi W X (n + j) with ht
  have hS : ∀ j, HasSum (t j) (∑' n, t j n) := fun j => (summable_t hA hAW l X j).hasSum
  have hu : HasSum (fun n : ℕ => (n : ℝ) * aC A l n * psi W X (n + k - 1))
      (l * ∑' n, t k n - A * ∑' n, t (k + 1) n) := by
    have h1 := (hasSum_shift1 (hS k)).mul_left l
    have h2 := (hasSum_shiftj 2 (hS (k + 1))).mul_left A
    have e : (fun n : ℕ => (n : ℝ) * aC A l n * psi W X (n + k - 1)) =
        fun n => l * (if 1 ≤ n then t k (n - 1) else 0) - A * (if 2 ≤ n then t (k + 1) (n - 2) else 0) := by
      funext n
      rcases n with _ | _ | n
      · simp
      · simp [t, aC_zero, aC_one]
      · have hr := aC_rec A l n
        simp only [t, show 1 ≤ n + 1 + 1 by omega, show 2 ≤ n + 1 + 1 by omega, if_true]
        rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 + 1 - 2 = n by omega,
          show n + 1 + 1 + k - 1 = n + 1 + k by omega, show n + (k + 1) = n + 1 + k by omega]
        have e3 : ((n + 1 + 1 : ℕ) : ℝ) * aC A l (n + 1 + 1) = l * aC A l (n + 1) - A * aC A l n := by
          rw [← hr]; simp only [show n + 1 + 1 = n + 2 from rfl]; push_cast; ring
        rw [e3]; ring
    rw [e]; exact h1.sub h2
  have hv : HasSum (fun n : ℕ => (k : ℝ) * aC A l n * psi W X (n + k - 1)) (k * ∑' n, t (k - 1) n) := by
    rcases k with _ | k
    · simp
    · have := (hS k).mul_left ((k : ℝ) + 1)
      have e1 : (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * aC A l n * psi W X (n + (k + 1) - 1)) =
          fun n => ((k : ℝ) + 1) * t k n := by
        funext n; simp only [t]; push_cast; rw [show n + (k + 1) - 1 = n + k by omega]; ring
      have e2 : ((k + 1 : ℕ) : ℝ) * ∑' n, t (k + 1 - 1) n = ((k : ℝ) + 1) * ∑' n, t k n := by
        push_cast; simp
      rw [e1, e2]; exact this
  have hL : HasSum (fun n => W * t (k + 1) n) (W * ∑' n, t (k + 1) n) := (hS (k + 1)).mul_left W
  have hR : HasSum (fun n => W * t (k + 1) n)
      (X * ∑' n, t k n - (l * ∑' n, t k n - A * ∑' n, t (k + 1) n) - k * ∑' n, t (k - 1) n) := by
    have := (((hS k).mul_left X).sub hu).sub hv
    have e : (fun n => W * t (k + 1) n) = fun n => X * t k n - (n : ℝ) * aC A l n * psi W X (n + k - 1) -
        (k : ℝ) * aC A l n * psi W X (n + k - 1) := by
      funext n
      simp only [t]
      rw [show n + (k + 1) = (n + k) + 1 by ring, psi_succ' W X (n + k)]
      field_simp
      push_cast
      ring
    rw [e]; exact this
  have := hL.unique hR
  simp only [t] at this ⊢
  linarith

theorem S_eq : ∀ k : ℕ, ∑' n, aC A l n * psi W X (n + k) =
    psi (W - A) (X - l) k * ∑' n, aC A l n * psi W X n
  | 0 => by simp [psi]
  | 1 => by
    have h := S_rec hA hAW l X 0
    have hU : W - A ≠ 0 := (sub_pos.2 hAW).ne'
    simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, add_zero] at h
    rw [psi_one]
    field_simp
    linarith
  | k + 2 => by
    have h := S_rec hA hAW l X (k + 1)
    have hU : W - A ≠ 0 := (sub_pos.2 hAW).ne'
    rw [show k + 1 + 1 = k + 2 by ring, show k + 1 - 1 = k by omega, S_eq (k + 1), S_eq k] at h
    rw [psi_succ_succ]
    field_simp
    push_cast at h
    linarith

end

theorem expand : Expand := by
  intro m W l X hA hAW
  set A : ℝ := (Asum m 1 : ℝ) with hAdef
  have hW : 0 < W := hA.trans hAW
  have hS0 : HasSum (fun n => aC A l n * psi W X n) (gN (W - A) (X - l) / gN W X) :=
    hasSum_S0 hA hAW l X (aC A l) (aC_eq_He hA l)
  have hS0' : ∑' n, aC A l n * psi W X n = gN (W - A) (X - l) / gN W X := hS0.tsum_eq
  have hr : ∀ r ∈ Finset.range 11, HasSum
      (fun n => if 2 * r ≤ n then (-1) ^ r * dR m r * aC A l (n - 2 * r) * psi W X n else 0)
      ((-1) ^ r * dR m r * (psi (W - A) (X - l) (2 * r) * (gN (W - A) (X - l) / gN W X))) := by
    intro r _
    have h := ((summable_t hA hAW l X (2 * r)).hasSum).mul_left ((-1) ^ r * dR m r)
    rw [S_eq hA hAW l X (2 * r), hS0'] at h
    have h2 := hasSum_shiftj (2 * r) h
    convert h2 using 1
    funext n
    split_ifs with hn
    · rw [show n - 2 * r + 2 * r = n by omega]; ring
    · rfl
  have hsum := hasSum_sum hr
  convert hsum using 1
  · funext n
    rw [coeff_PS_eS, ← hAdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  · unfold Fr sR
    rw [← hAdef, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring

end Rime.Lemmas.Sampler.S
