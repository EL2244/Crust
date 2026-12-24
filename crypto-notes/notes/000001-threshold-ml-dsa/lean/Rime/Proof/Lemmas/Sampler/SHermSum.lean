import Rime.Proof.Lemmas.Sampler.SHermMaj

open scoped BigOperators Nat
open Filter

namespace Rime.Lemmas.Sampler.S

theorem alM_pos' {A : ℝ} (hA : 0 < A) (l : ℝ) : ∀ n, 0 < alM A l n
  | 0 => by simp [alM]
  | n + 1 => by
    simp only [alM]
    have := alM_pos' hA l n
    have : 0 < √(A * ((n : ℝ) + 1)) := Real.sqrt_pos.2 (by positivity)
    positivity

theorem beM_pos' {W : ℝ} (hW : 0 < W) (X : ℝ) : ∀ n, 0 < beM W X n
  | 0 => by simp [beM]
  | n + 1 => by
    simp only [beM]
    have := beM_pos' hW X n
    have : 0 < √(W * ((n : ℝ) + 1)) := Real.sqrt_pos.2 (by positivity)
    positivity

theorem ratio_alg {a x A W k q : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hA : 0 ≤ A) (hW : 0 < W) (hk : 0 ≤ k)
    (hq : 1 ≤ q) :
    (a + √A * q) / q ^ 2 * ((x + √W * (q + √k)) / W) ≤
      √A / √W + (a * x / W + a / √W + a * √k / √W + √A * x / W + √A * √k / √W) / q := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ W = s ^ 2 := ⟨√W, Real.sqrt_pos.2 hW, (Real.sq_sqrt hW.le).symm⟩
  rw [Real.sqrt_sq hs.le]
  have hq0 : 0 < q := by linarith
  have sA := Real.sqrt_nonneg A
  have sk := Real.sqrt_nonneg k
  rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
  have key : (a + √A * q) * (x + s * (q + √k)) + (q - 1) * (a * x + a * s * √k) =
      (√A / s + (a * x / s ^ 2 + a / s + a * √k / s + √A * x / s ^ 2 + √A * √k / s) / q) *
        (q ^ 2 * s ^ 2) := by
    field_simp
    ring
  have h1 : 0 ≤ (q - 1) * (a * x + a * s * √k) := by
    apply mul_nonneg (by linarith); positivity
  linarith

theorem sqrt_add_le' {p k : ℝ} (hp : 0 ≤ p) (hk : 0 ≤ k) : √(p + k) ≤ √p + √k := by
  rw [Real.sqrt_le_left (by positivity)]
  have := Real.sq_sqrt hp
  have := Real.sq_sqrt hk
  nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg k, mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg k)]

theorem maj_succ (A W l X : ℝ) (k n : ℕ) :
    alM A l (n + 1) * beM W X (n + 1 + k) =
      alM A l n * beM W X (n + k) *
        ((|l| + √(A * ((n : ℝ) + 1))) / ((n : ℝ) + 1) * ((|X| + √(W * (((n + k : ℕ) : ℝ) + 1))) / W)) := by
  rw [show n + 1 + k = (n + k) + 1 by ring]
  simp only [alM, beM]
  ring

theorem summable_maj {A W : ℝ} (hA : 0 < A) (hAW : A < W) (l X : ℝ) (k : ℕ) :
    Summable (fun n => alM A l n * beM W X (n + k)) := by
  have hW : 0 < W := hA.trans hAW
  have sW : 0 < √W := Real.sqrt_pos.2 hW
  set ρ := √A / √W with hρ
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one sW]; exact Real.sqrt_lt_sqrt hA.le hAW
  have hρ0 : 0 ≤ ρ := by positivity
  set a := |l|
  set x := |X|
  set C := a * x / W + a / √W + a * √(k : ℝ) / √W + √A * x / W + √A * √(k : ℝ) / √W with hC
  have hC0 : 0 ≤ C := by positivity
  refine summable_of_ratio_norm_eventually_le (r := (1 + ρ) / 2) (by linarith) ?_
  rw [eventually_atTop]
  refine ⟨⌈(2 * C / (1 - ρ)) ^ 2⌉₊, fun n hn => ?_⟩
  have hf0 : 0 < alM A l n * beM W X (n + k) := mul_pos (alM_pos' hA l n) (beM_pos' hW X _)
  have hf1 : 0 < alM A l (n + 1) * beM W X (n + 1 + k) :=
    mul_pos (alM_pos' hA l _) (beM_pos' hW X _)
  rw [Real.norm_of_nonneg hf1.le, Real.norm_of_nonneg hf0.le, maj_succ, mul_comm ((1 + ρ) / 2)]
  apply mul_le_mul_of_nonneg_left _ hf0.le
  set q := √((n : ℝ) + 1) with hqdef
  have hp : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hq2 : q ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hp
  have hq1 : 1 ≤ q := by rw [hqdef, Real.one_le_sqrt]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have e1 : √(A * ((n : ℝ) + 1)) = √A * q := Real.sqrt_mul hA.le _
  have e2 : √(W * (((n + k : ℕ) : ℝ) + 1)) ≤ √W * (q + √(k : ℝ)) := by
    have : ((n + k : ℕ) : ℝ) + 1 = ((n : ℝ) + 1) + k := by push_cast; ring
    rw [this, Real.sqrt_mul hW.le]
    exact mul_le_mul_of_nonneg_left (sqrt_add_le' hp (Nat.cast_nonneg k)) (Real.sqrt_nonneg W)
  have step1 : (|l| + √(A * ((n : ℝ) + 1))) / ((n : ℝ) + 1) * ((|X| + √(W * (((n + k : ℕ) : ℝ) + 1))) / W) ≤
      (a + √A * q) / q ^ 2 * ((x + √W * (q + √(k : ℝ))) / W) := by
    rw [e1, ← hq2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith) hW.le
  refine step1.trans ((ratio_alg (abs_nonneg l) (abs_nonneg X) hA.le hW (Nat.cast_nonneg k) hq1).trans ?_)
  have hN : (2 * C / (1 - ρ)) ^ 2 ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil ((2 * C / (1 - ρ)) ^ 2)
    have h2 : ((⌈(2 * C / (1 - ρ)) ^ 2⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hq3 : 2 * C / (1 - ρ) ≤ q := by
    rw [hqdef]; apply Real.le_sqrt_of_sq_le hN
  have h1ρ : 0 < 1 - ρ := by linarith
  have : C / q ≤ (1 - ρ) / 2 := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ h1ρ] at hq3
    nlinarith
  rw [← hC]
  linarith

end Rime.Lemmas.Sampler.S
