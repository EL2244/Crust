import Graupel.Proof.Rejection.AdStepRho

open Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb.LStepP

noncomputable def Fam (gb cb zs K t1 Kx S : ℝ) (N : ℕ) : ℝ :=
  K / (1 - zs / (1 - cb)) * (∑ n ∈ Icc 1 N, gb ^ n * Real.exp (n * S) +
    (gb * Real.exp t1) ^ (N + 1) / (1 - gb * Real.exp t1) +
    cb ^ 2 / (1 - cb) * Real.exp (-(Kx * t1)) * Real.exp (Kx * S))

lemma B_le {gb cb zs K t1 Kx S : ℝ} {N : ℕ} (hN : 1 ≤ N) (hgb : 0 < gb) (hcb0 : 0 ≤ cb) (hcb : cb < 1)
    (hzs : 0 ≤ zs) (hz : zs < 1 - cb) (hK : 1 ≤ K) (hKx : 0 ≤ Kx) (hr : gb * Real.exp t1 < 1) :
    gb * Real.exp S + K * min (gb * Real.exp S) cb ^ 2 / (1 - min (gb * Real.exp S) cb - zs) ≤
      Fam gb cb zs K t1 Kx S N := by
  set X := gb * Real.exp S with hXd
  set M := min X cb with hMd
  set r := gb * Real.exp t1 with hrd
  have hX0 : 0 < X := by positivity
  have hM0 : 0 ≤ M := le_min hX0.le hcb0
  have hMc : M ≤ cb := min_le_right _ _
  have hMX : M ≤ X := min_le_left _ _
  have hr0 : 0 < r := by positivity
  have hq : 0 < 1 - cb := by linarith
  set κ := 1 / (1 - zs / (1 - cb)) with hκd
  have hz1 : zs / (1 - cb) < 1 := (div_lt_one hq).2 hz
  have hz0 : 0 ≤ zs / (1 - cb) := div_nonneg hzs hq.le
  have hκ1 : 1 ≤ κ := by rw [hκd, le_div_iff₀ (by linarith)]; linarith
  have hM1 : 0 < 1 - M := by linarith
  have hMz : 0 < 1 - M - zs := by linarith
  have e1 : M ^ 2 / (1 - M - zs) ≤ κ * (M ^ 2 / (1 - M)) := by
    rw [hκd, div_mul_div_comm, one_mul, div_le_div_iff₀ hMz (by nlinarith)]
    have : (1 - zs / (1 - cb)) * (1 - M) ≤ 1 - M - zs := by
      have : zs / (1 - cb) * (1 - M) ≥ zs := by
        rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hq]; nlinarith
      nlinarith
    nlinarith [sq_nonneg M]
  have e2 : M ^ 2 / (1 - M) ≤ ∑ n ∈ Icc 2 N, X ^ n + r ^ (N + 1) / (1 - r) +
      cb ^ 2 / (1 - cb) * Real.exp (Kx * (S - t1)) := by
    have hs2 : 0 ≤ ∑ n ∈ Icc 2 N, X ^ n := sum_nonneg fun n _ => pow_nonneg hX0.le n
    have hR : 0 ≤ r ^ (N + 1) / (1 - r) := div_nonneg (pow_nonneg hr0.le _) (by linarith)
    have hT : 0 ≤ cb ^ 2 / (1 - cb) * Real.exp (Kx * (S - t1)) := by
      have : 0 ≤ cb ^ 2 / (1 - cb) := div_nonneg (sq_nonneg _) hq.le
      positivity
    rcases le_or_gt S t1 with hS | hS
    · have hXr : X ≤ r := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hS) hgb.le
      have hX1 : X < 1 := hXr.trans_lt hr
      have k1 : M ^ 2 / (1 - M) ≤ X ^ 2 / (1 - X) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hM0 hMX 2) (by linarith) (by linarith)
      have k2 := Ad.StepP.RhoP.geom_Icc (ne_of_lt hX1) 2 N (by omega)
      have k3 := Ad.StepP.RhoP.tail_mono hX0.le hXr hr (N + 1)
      linarith
    · have k1 : M ^ 2 / (1 - M) ≤ cb ^ 2 / (1 - cb) :=
        div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hM0 hMc 2) hq (by linarith)
      have he : 1 ≤ Real.exp (Kx * (S - t1)) := Real.one_le_exp (mul_nonneg hKx (by linarith))
      have : cb ^ 2 / (1 - cb) ≤ cb ^ 2 / (1 - cb) * Real.exp (Kx * (S - t1)) :=
        le_mul_of_one_le_right (div_nonneg (sq_nonneg _) hq.le) he
      linarith
  have e3 : ∑ n ∈ Icc 1 N, gb ^ n * Real.exp (n * S) = X + ∑ n ∈ Icc 2 N, X ^ n := by
    have : ∀ n : ℕ, gb ^ n * Real.exp (n * S) = X ^ n := fun n => by
      rw [hXd, mul_pow, ← Real.exp_nat_mul]
    simp_rw [this]
    rw [← Finset.sum_Ioc_add_eq_sum_Icc hN, pow_one, add_comm]
    rfl
  have e4 : Real.exp (-(Kx * t1)) * Real.exp (Kx * S) = Real.exp (Kx * (S - t1)) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold Fam
  rw [e3, mul_assoc (cb ^ 2 / (1 - cb)), e4]
  have hKκ : 1 ≤ K * κ := by nlinarith
  have e5 : K / (1 - zs / (1 - cb)) = K * κ := by rw [hκd]; ring
  rw [e5]
  have hK0 : 0 ≤ K := by linarith
  have e6 := mul_le_mul_of_nonneg_left e1 hK0
  have e7 := mul_le_mul_of_nonneg_left e2 (by positivity : (0:ℝ) ≤ K * κ)
  have e8 : X ≤ K * κ * X := le_mul_of_one_le_left hX0.le hKκ
  have e9 : K * M ^ 2 / (1 - M - zs) = K * (M ^ 2 / (1 - M - zs)) := by ring
  rw [e9]
  nlinarith

end Mldsa.LawG.Lb.LStepP
