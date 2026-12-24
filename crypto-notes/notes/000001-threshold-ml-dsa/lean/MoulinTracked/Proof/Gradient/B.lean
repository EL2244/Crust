import MoulinTracked.Proof.Gradient.A

open MeasureTheory Matrix Finset MvPolynomial
open scoped Nat

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Chaos.Ph2Hol

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad.XiP

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma cs_weighted (s : Finset ℕ) (c b y : ℕ → ℝ) (hc : ∀ d ∈ s, 0 ≤ c d) (hy : ∀ d ∈ s, 0 < y d) :
    (∑ d ∈ s, c d * b d) ^ 2 ≤ (∑ d ∈ s, c d * y d) * ∑ d ∈ s, c d * b d ^ 2 / y d := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun d => √(c d * y d)) (fun d => √(c d / y d) * b d)
  have e1 : ∀ d ∈ s, √(c d * y d) * (√(c d / y d) * b d) = c d * b d := fun d hd => by
    have hy0 := (hy d hd).ne'
    rw [← mul_assoc, ← Real.sqrt_mul (mul_nonneg (hc d hd) (hy d hd).le)]
    rw [show c d * y d * (c d / y d) = c d ^ 2 by field_simp, Real.sqrt_sq (hc d hd)]
  have e2 : ∀ d ∈ s, √(c d * y d) ^ 2 = c d * y d := fun d hd =>
    Real.sq_sqrt (mul_nonneg (hc d hd) (hy d hd).le)
  have e3 : ∀ d ∈ s, (√(c d / y d) * b d) ^ 2 = c d * b d ^ 2 / y d := fun d hd => by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hc d hd) (hy d hd).le)]; ring
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3] at h
  exact h

lemma binom_fac (g x : ℝ) (d : ℕ) :
    ∑ m ∈ range (d + 1), g ^ m / (m ! : ℝ) * (x ^ (d - m) / ((d - m)! : ℝ)) = (g + x) ^ d / (d ! : ℝ) := by
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmd : m ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hc := Nat.choose_mul_factorial_mul_factorial hmd
  have h1 : (m ! : ℝ) ≠ 0 := by positivity
  have h2 : ((d - m)! : ℝ) ≠ 0 := by positivity
  have h3 : (d ! : ℝ) = (d.choose m : ℝ) * (m ! : ℝ) * ((d - m)! : ℝ) := by exact_mod_cast hc.symm
  have h4 : (d.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmd).ne'
  rw [h3]; field_simp

lemma schur (N : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 1 < t) (b : ℕ → ℝ) :
    ∑ m ∈ range (N + 1), ((m ! : ℝ))⁻¹ * (∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * b d) ^ 2
      ≤ Real.exp (x ^ 2 / (t - 1)) * ∑ d ∈ range (N + 1), t ^ d * b d ^ 2 / (d ! : ℝ) := by
  rcases hx.eq_or_lt with hx0 | hx0
  · subst hx0
    have e : ∀ m ∈ range (N + 1),
        (∑ d ∈ Ico m (N + 1), (0 : ℝ) ^ (d - m) / ((d - m)! : ℝ) * b d) = b m := by
      intro m hm
      rw [Finset.sum_eq_single m]
      · simp
      · intro d hd hdm
        have : 0 < d - m := by have := (Finset.mem_Ico.1 hd).1; omega
        simp [zero_pow this.ne']
      · intro h; exact absurd (Finset.mem_Ico.2 ⟨le_rfl, Finset.mem_range.1 hm⟩) h
    rw [Finset.sum_congr rfl fun m hm => by rw [e m hm]]
    rw [show (0 : ℝ) ^ 2 / (t - 1) = 0 by ring, Real.exp_zero, one_mul]
    refine Finset.sum_le_sum fun m _ => ?_
    have h1 : 1 ≤ t ^ m := one_le_pow₀ ht.le
    have h2 : 0 ≤ b m ^ 2 / (m ! : ℝ) := by positivity
    calc (m ! : ℝ)⁻¹ * b m ^ 2 = 1 * (b m ^ 2 / (m ! : ℝ)) := by ring
      _ ≤ t ^ m * (b m ^ 2 / (m ! : ℝ)) := mul_le_mul_of_nonneg_right h1 h2
      _ = t ^ m * b m ^ 2 / (m ! : ℝ) := by ring
  · set g := x / (t - 1) with hg
    have ht1 : 0 < t - 1 := by linarith
    have hg0 : 0 < g := div_pos hx0 ht1
    have hxg : x * g = x ^ 2 / (t - 1) := by rw [hg]; ring
    have hgx : g + x = t * g := by rw [hg]; field_simp; ring
    have key : ∀ m ∈ range (N + 1),
        ((m ! : ℝ))⁻¹ * (∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * b d) ^ 2 ≤
          Real.exp (x * g) * ∑ d ∈ Ico m (N + 1),
            g ^ m / (m ! : ℝ) * (x ^ (d - m) / ((d - m)! : ℝ)) * (b d ^ 2 / g ^ d) := by
      intro m _
      have hcs := cs_weighted (Ico m (N + 1)) (fun d => x ^ (d - m) / ((d - m)! : ℝ)) b (fun d => g ^ d)
        (fun d _ => by positivity) (fun d _ => by positivity)
      have hs : ∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * g ^ d ≤ g ^ m * Real.exp (x * g) := by
        rw [Finset.sum_Ico_eq_sum_range]
        have e : ∀ j, x ^ (m + j - m) / ((m + j - m)! : ℝ) * g ^ (m + j) =
            g ^ m * ((x * g) ^ j / (j ! : ℝ)) := fun j => by
          rw [show m + j - m = j by omega, pow_add, mul_pow]; ring
        simp only [e, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) _) (by positivity)
      have hR : 0 ≤ ∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * b d ^ 2 / g ^ d :=
        Finset.sum_nonneg fun d _ => by positivity
      calc ((m ! : ℝ))⁻¹ * (∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * b d) ^ 2
          ≤ (m ! : ℝ)⁻¹ * ((g ^ m * Real.exp (x * g)) *
              ∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * b d ^ 2 / g ^ d) := by
            gcongr; exact hcs.trans (mul_le_mul_of_nonneg_right hs hR)
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
    refine (Finset.sum_le_sum key).trans ?_
    rw [← Finset.mul_sum, hxg]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.exp_pos _).le
    rw [Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    have e : ∀ m, g ^ m / (m ! : ℝ) * (x ^ (d - m) / ((d - m)! : ℝ)) * (b d ^ 2 / g ^ d) =
        (b d ^ 2 / g ^ d) * (g ^ m / (m ! : ℝ) * (x ^ (d - m) / ((d - m)! : ℝ))) := fun m => by ring
    simp only [e, ← Finset.mul_sum]
    rw [← Finset.range_eq_Ico, binom_fac, hgx, mul_pow]
    have : (g ^ d) ≠ 0 := by positivity
    have : (d ! : ℝ) ≠ 0 := by positivity
    field_simp

theorem transl_Dl {I : Finset ι} {v : ι → ℝ} (hv : ∀ i, i ∉ I → v i = 0) {t : ℝ} (ht : 1 < t) (q : MP ι) :
    fis (transl (-v) q) (transl (-v) q) ≤ Real.exp (sqn v / (t - 1)) * fis (Dl I (√t) q) (Dl I (√t) q) := by
  set N := q.totalDegree
  set x := √(sqn v) with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx2 : x ^ 2 = sqn v := Real.sq_sqrt (sqn_nonneg v)
  set qd : ℕ → MP ι := fun d => cI I d q with hqd
  set c : ℕ → ℝ := fun j => ((j ! : ℝ))⁻¹ * (-1) ^ j with hc
  set D : ℕ → ℕ → MP ι := fun j d => dvn v j (qd d) with hD
  have hDI : ∀ j d, DI I (d - j) (D j d) := fun j d => DI_dvn (DI_cI I d q) hv j
  have hD0 : ∀ j d, d < j → D j d = 0 := fun j d h => dvn_DI_zero (DI_cI I d q) hv h
  have hT : transl (-v) q = ∑ j ∈ range (N + 1), ∑ d ∈ range (N + 1), c j • D j d := by
    rw [taylor (Dg_of_totalDegree le_rfl) (-v), tay]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dvn_neg, smul_smul, ← Finset.smul_sum]
    congr 1
    conv_lhs => rw [← sum_cI I q (le_refl N)]
    rw [dvn, map_sum]; rfl
  have hpart : ∀ m, cI I m (transl (-v) q) = ∑ d ∈ Ico m (N + 1), c (d - m) • D (d - m) d := by
    intro m
    rw [hT]
    simp only [cI_sum]
    rw [Finset.sum_comm]
    have e : ∀ d ∈ range (N + 1), ∑ j ∈ range (N + 1), cI I m (c j • D j d) =
        if m ≤ d then c (d - m) • D (d - m) d else 0 := by
      intro d hd
      have hdN : d ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
      have e2 : ∀ j ∈ range (N + 1), cI I m (c j • D j d) =
          if j = d - m then (if m ≤ d then c j • D j d else 0) else 0 := by
        intro j _
        rw [cI_smul, cI_of_DI (hDI j d)]
        by_cases hjd : d < j
        · simp [hD0 j d hjd]
        · split_ifs <;> first | rfl | omega | simp
      rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.2 (by omega))]
    rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
    congr 1
    ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have hsum : ∑ m ∈ range (N + 1), cI I m (transl (-v) q) = transl (-v) q := by
    simp only [hpart]
    conv_rhs => rw [hT, Finset.sum_comm]
    rw [Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdN : d < N + 1 := (Finset.mem_Ico.1 hd).2
    rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico]
    rw [← Finset.sum_subset (f := fun j => c j • D j d) (Finset.range_mono (show d + 1 ≤ N + 1 by omega))
      (fun j hj hj' => by rw [hD0 j d (by simp at hj hj'; omega), smul_zero])]
    rw [← Finset.sum_range_reflect (fun j => c j • D j d) (d + 1)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' : m < d + 1 := Finset.mem_range.1 hm
    simp only [show d + 1 - 1 - m = d - m by omega]
  have hsplit : fis (transl (-v) q) (transl (-v) q) =
      ∑ m ∈ range (N + 1), fis (cI I m (transl (-v) q)) (cI I m (transl (-v) q)) := by
    conv_lhs => rw [← hsum]
    exact alg.pyth _ _ fun a _ b _ hab => fis_DI (DI_cI I a _) (DI_cI I b _) hab
  set bb : ℕ → ℝ := fun d => √((d ! : ℝ) * fis (qd d) (qd d)) with hbb
  have hbb2 : ∀ d, bb d ^ 2 = (d ! : ℝ) * fis (qd d) (qd d) := fun d =>
    Real.sq_sqrt (mul_nonneg (by positivity) (alg.nonneg _))
  have hpb : ∀ m ∈ range (N + 1), fis (cI I m (transl (-v) q)) (cI I m (transl (-v) q)) ≤
      ((m ! : ℝ))⁻¹ * (∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * bb d) ^ 2 := by
    intro m _
    have hsm : (0 : ℝ) < √(m ! : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hn : nn (cI I m (transl (-v) q)) ≤ ((√(m ! : ℝ)))⁻¹ *
        ∑ d ∈ Ico m (N + 1), x ^ (d - m) / ((d - m)! : ℝ) * bb d := by
      rw [hpart, Finset.mul_sum]
      refine (nn_sum alg _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      have hmd : m ≤ d := (Finset.mem_Ico.1 hd).1
      rw [nn_smul alg]
      have habs : |c (d - m)| = ((d - m)! : ℝ)⁻¹ := by
        simp only [hc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        exact abs_of_pos (by positivity)
      rw [habs]
      have hfd := fis_dvn_DI (DI_cI I d q) hv (d - m)
      have hdf : (d.descFactorial (d - m) : ℝ) = (d ! : ℝ) / (m ! : ℝ) := by
        have h := Nat.factorial_mul_descFactorial (show d - m ≤ d by omega)
        rw [show d - (d - m) = m by omega] at h
        have hm0 : (m ! : ℝ) ≠ 0 := by positivity
        rw [eq_div_iff hm0, mul_comm]; exact_mod_cast h
      have hsq : nn (D (d - m) d) ^ 2 ≤ (x ^ (d - m) * (bb d / √(m ! : ℝ))) ^ 2 := by
        rw [nn_sq alg, mul_pow, div_pow, hbb2, Real.sq_sqrt (show (0 : ℝ) ≤ (m ! : ℝ) by positivity), ← pow_mul,
          mul_comm (d - m) 2, pow_mul, hx2]
        calc fis (D (d - m) d) (D (d - m) d) ≤ sqn v ^ (d - m) * (d.descFactorial (d - m) : ℝ) * fis (qd d) (qd d) := hfd
          _ = _ := by rw [hdf]; ring
      have hnn : nn (D (d - m) d) ≤ x ^ (d - m) * (bb d / √(m ! : ℝ)) :=
        (pow_le_pow_iff_left₀ (nn_nonneg _) (by positivity) two_ne_zero).1 hsq
      calc ((d - m)! : ℝ)⁻¹ * nn (D (d - m) d) ≤ ((d - m)! : ℝ)⁻¹ * (x ^ (d - m) * (bb d / √(m ! : ℝ))) :=
            mul_le_mul_of_nonneg_left hnn (by positivity)
        _ = _ := by field_simp
    have h2 := pow_le_pow_left₀ (nn_nonneg _) hn 2
    rw [nn_sq alg, mul_pow, inv_pow, Real.sq_sqrt (by positivity)] at h2
    exact h2
  rw [hsplit]
  refine (Finset.sum_le_sum hpb).trans ?_
  refine (schur N hx0 ht bb).trans (le_of_eq ?_)
  rw [hx2, fis_Dl I (√t) q (le_refl N), Real.sq_sqrt (by linarith)]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hbb2]
  have : (d ! : ℝ) ≠ 0 := by positivity
  field_simp <;> rfl

end MoulinTracked.Proof.Chaos.Ph2Hol
