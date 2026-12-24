import Rime.Proof.Lemmas.Sampler.SHermRec
import Rime.Proof.Lemmas.Sampler.SHermTailNum
import Rime.Proof.Lemmas.Sampler.WAllS

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S

theorem asum_one_ge (m : List ℕ) (hj : 1 ≤ m.length) (hpos : ∀ l < m.length, 1 ≤ m.getD l 0) :
    (1 : ℝ) ≤ (Asum m 1 : ℝ) := by
  have e := WAll.Asum_eq m 1
  have h : (1 : ℤ) ≤ Asum m 1 := by
    rw [e]
    have h0 : (0 : ℕ) ∈ Finset.range m.length := Finset.mem_range.2 (by omega)
    calc (1 : ℤ) ≤ (m.getD 0 0 : ℤ) * 4 ^ (1 * 0) := by
          simp only [mul_zero, pow_zero, mul_one]; exact_mod_cast hpos 0 (by omega)
      _ ≤ ∑ l ∈ Finset.range m.length, (m.getD l 0 : ℤ) * 4 ^ (1 * l) :=
          Finset.single_le_sum (f := fun l => (m.getD l 0 : ℤ) * 4 ^ (1 * l)) (fun l _ => by positivity) h0
  exact_mod_cast h

noncomputable def Gt (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range 11, (dMax r : ℝ) * (alM 1 5.1 (n - 2 * r) * beM 124 (12 * √124 + 5.1) n)

theorem Gt_nonneg (n : ℕ) : 0 ≤ Gt n := by
  unfold Gt
  refine Finset.sum_nonneg fun r hr => mul_nonneg ?_ (mul_nonneg (tn_alM_nonneg _ zero_le_one _)
    (beM_pos _ (by norm_num) _).le)
  have : (0 : ℚ) ≤ dMax r := by
    have hr' := Finset.mem_range.1 hr
    interval_cases r <;> decide +kernel
  exact_mod_cast this

theorem Gt_succ {n : ℕ} (hn : 97 ≤ n) : Gt (n + 1) ≤ (1 / 2) * Gt n := by
  unfold Gt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hr' := Finset.mem_range.1 hr
  have hd : (0 : ℝ) ≤ (dMax r : ℝ) := by
    have : (0 : ℚ) ≤ dMax r := by interval_cases r <;> decide +kernel
    exact_mod_cast this
  have hX : |12 * √124 + 5.1| ≤ 12 * √(124 : ℝ) + 5.1 * 1 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have h := ratio_half (T := 1) (A := 1) (l := 5.1) (W := 124) (X := 12 * √124 + 5.1) one_pos zero_le_one
    (by norm_num) (by norm_num) (by norm_num) hX (j := n - 2 * r) (k := 2 * r) (by omega) (by omega)
  rw [show n - 2 * r + 1 + 2 * r = n + 1 by omega, show n - 2 * r + 2 * r = n by omega,
    show n - 2 * r + 1 = n + 1 - 2 * r by omega] at h
  calc (dMax r : ℝ) * (alM 1 5.1 (n + 1 - 2 * r) * beM 124 (12 * √124 + 5.1) (n + 1))
      ≤ (dMax r : ℝ) * ((1 / 2) * (alM 1 5.1 (n - 2 * r) * beM 124 (12 * √124 + 5.1) n)) :=
        mul_le_mul_of_nonneg_left h hd
    _ = 1 / 2 * ((dMax r : ℝ) * (alM 1 5.1 (n - 2 * r) * beM 124 (12 * √124 + 5.1) n)) := by ring

theorem Gt_geom (i : ℕ) : Gt (i + 97) ≤ (1 / 2) ^ i * Gt 97 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i + 1 + 97 = (i + 97) + 1 by ring]
    refine (Gt_succ (by omega)).trans ?_
    rw [pow_succ]
    nlinarith [Gt_nonneg (i + 97)]

theorem term_le {m : List ℕ} {W l X : ℝ} (hP : Par m W) (hl : |l| ≤ (mu m 0 m.length : ℝ))
    (hX : |X| ≤ Xw m W) {n : ℕ} (hn : 97 ≤ n) :
    |PowerSeries.coeff n (PS m * eS l) * psi W X n| ≤ Gt n := by
  set T := TT m with hTdef
  have hT : 0 < T := by rw [hTdef]; unfold TT; positivity
  have hA1 := asum_one_ge m hP.j1 hP.pos
  set A : ℝ := (Asum m 1 : ℝ) with hAdef
  have hA0 : 0 ≤ A := by linarith
  have hW : 0 < W := lt_of_lt_of_le (by positivity) hP.lo
  have hl' : |l| ≤ 5.1 * T := hl.trans hP.muHi
  have hX' : |X| ≤ 12 * √W + 5.1 * T := by
    have := hP.muHi; unfold Xw at hX; linarith
  rw [coeff_PS_eS, Finset.sum_mul]
  unfold Gt
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  have hr' := Finset.mem_range.1 hr
  have h2r : 2 * r ≤ n := by omega
  rw [if_pos h2r]
  obtain ⟨hd0, hd1⟩ := hP.d r
  have hα : |aC A l (n - 2 * r)| ≤ T ^ (n - 2 * r) * alM 1 5.1 (n - 2 * r) := by
    refine (abs_aC_le hA0 l _).trans ?_
    rw [← alM_scale hT]
    refine alM_mono hA0 (by rw [mul_one]; exact hP.a1) ?_ _
    rw [abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 5.1)]; linarith
  have hβ : |psi W X n| ≤ beM 124 (12 * √124 + 5.1) n / T ^ n :=
    (abs_psi_le hW le_rfl n).trans ((psiM_le_beM X hW n).trans (beM_scale_le hT hP.lo hX' n))
  have hpow : T ^ (2 * r) * T ^ (n - 2 * r) = T ^ n := by rw [← pow_add]; congr 1; omega
  have hTn : 0 < T ^ n := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hd0]
  calc dR m r * |aC A l (n - 2 * r)| * |psi W X n|
      ≤ ((dMax r : ℝ) * T ^ (2 * r)) * (T ^ (n - 2 * r) * alM 1 5.1 (n - 2 * r)) *
          (beM 124 (12 * √124 + 5.1) n / T ^ n) := by
        have hdm : (0 : ℝ) ≤ (dMax r : ℝ) * T ^ (2 * r) := hd0.trans hd1
        apply mul_le_mul (mul_le_mul hd1 hα (abs_nonneg _) hdm) hβ (abs_nonneg _)
        exact mul_nonneg hdm (mul_nonneg (by positivity) (tn_alM_nonneg _ zero_le_one _))
    _ = (dMax r : ℝ) * (alM 1 5.1 (n - 2 * r) * beM 124 (12 * √124 + 5.1) n) := by
        rw [← hpow]; field_simp

theorem tailB : TailB := by
  intro m W l X hP hl hX
  have hA1 := asum_one_ge m hP.j1 hP.pos
  have hT : 0 < TT m := by unfold TT; positivity
  have hAW : (Asum m 1 : ℝ) < W := by
    have := hP.a1; have := hP.lo; nlinarith [sq_nonneg (TT m)]
  have hE := expand m W l X (by linarith) hAW
  set f := fun n => PowerSeries.coeff n (PS m * eS l) * psi W X n with hf
  have hsplit := (hE.summable.sum_add_tsum_nat_add 97)
  rw [hE.tsum_eq] at hsplit
  have hbound : ∀ i, ‖f (i + 97)‖ ≤ (1 / 2) ^ i * Gt 97 := fun i =>
    (term_le hP hl hX (by omega : 97 ≤ i + 97)).trans (Gt_geom i)
  have hgs : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i * Gt 97) :=
    summable_geometric_two.mul_right _
  have hns : Summable (fun i => ‖f (i + 97)‖) := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hbound hgs
  have htail : |∑' i, f (i + 97)| ≤ 2 * Gt 97 := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hns).trans ?_
    refine (hns.tsum_le_tsum hbound hgs).trans ?_
    rw [tsum_mul_right, tsum_geometric_two]
  have hG : 2 * Gt 97 ≤ 1 / 2 ^ 65 := by
    have := tail_num
    unfold Gt
    rw [Finset.mul_sum]
    convert this using 2 with r
    ring
  have e : Fr m W (X - l) / gN W X - ∑ n ∈ Finset.range (NN + 1), f n = ∑' i, f (i + 97) := by
    rw [show NN + 1 = 97 from rfl]; linarith
  rw [e]
  linarith

end Rime.Lemmas.Sampler.S
