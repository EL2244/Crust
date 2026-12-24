import Glaze.Proof.CombPoisson

/-! # Glaze, lemma 1: the comb -/
noncomputable section
namespace Glaze
open Real Complex MeasureTheory ProbabilityTheory

section
variable {N : ℕ} (table : Fin N → ℝ)

/-- `S_n = Σ_J e^{ε_J} e^{i φ_n ε_J}`. -/
def tableSum (n : ℤ) : ℂ := ∑ J, (Real.exp (table J) : ℂ) * cexp (I * (freq n : ℂ) * (table J : ℂ))

lemma freq_neg (n : ℤ) : freq (-n) = -freq n := by unfold freq; push_cast; ring

lemma freq_zero : freq 0 = 0 := by simp [freq]

lemma tableSum_zero : tableSum table 0 = ((∑ J, Real.exp (table J) : ℝ) : ℂ) := by
  simp [tableSum, freq_zero]

lemma norm_tableSum_le (n : ℤ) : ‖tableSum table n‖ ≤ ∑ J, Real.exp (table J) := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun J _ => ?_))
  rw [norm_mul, Complex.norm_exp, mul_re, mul_re, I_re, I_im, ofReal_re, ofReal_im, ofReal_re, ofReal_im]
  simp

lemma tableSum_neg (n : ℤ) : tableSum table (-n) = (starRingEnd ℂ) (tableSum table n) := by
  simp only [tableSum, map_sum, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, conj_I, freq_neg]
  refine Finset.sum_congr rfl fun J _ => ?_
  push_cast; ring_nf

lemma norm_tableSum_neg (n : ℤ) : ‖tableSum table (-n)‖ = ‖tableSum table n‖ := by
  rw [tableSum_neg, Complex.norm_conj]

lemma coeff_eq (k : ℤ) : coeff table k = tableSum table (-k) / tableSum table 0 := by
  rw [coeff, tableSum_zero]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [ofReal_exp, ← Complex.exp_add, freq_neg]
  congr 1; push_cast; ring

lemma tableSum_zero_pos (hN : 0 < N) : 0 < ∑ J, Real.exp (table J) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩

end

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- One term of the comb, times `e^x`. -/
lemma comb_term (N : ℕ) (D x ε : ℝ) (hD : D ≠ 0) (K : ℤ) :
    Real.exp x * ((2 : ℝ) ^ (-(K + 1)) / N * gaussianPDFReal (-D ^ 2 / 2) (D ^ 2).toNNReal (x - (K * Real.log 2 + ε))) =
      Real.exp ε / (2 * N) * (√(2 * π * D ^ 2))⁻¹ *
        Real.exp (-(K * Real.log 2 - (x - ε - D ^ 2 / 2)) ^ 2 / (2 * D ^ 2)) := by
  have hD2 : 0 < D ^ 2 := by positivity
  rw [gaussianPDFReal, Real.coe_toNNReal _ hD2.le]
  have h2 : (2 : ℝ) ^ (-(K + 1)) = Real.exp (-(K + 1) * Real.log 2) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos two_pos]; push_cast; ring_nf
  rw [h2]
  have h2' : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  have e1 : Real.exp x * (Real.exp (-(K + 1) * Real.log 2) / N *
      ((√(2 * π * D ^ 2))⁻¹ * Real.exp (-(x - (K * Real.log 2 + ε) - -D ^ 2 / 2) ^ 2 / (2 * D ^ 2)))) =
      (√(2 * π * D ^ 2))⁻¹ / N * Real.exp (x + -(K + 1) * Real.log 2 + -(x - (K * Real.log 2 + ε) - -D ^ 2 / 2) ^ 2 / (2 * D ^ 2)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  have e2 : Real.exp ε / (2 * N) * (√(2 * π * D ^ 2))⁻¹ *
      Real.exp (-(K * Real.log 2 - (x - ε - D ^ 2 / 2)) ^ 2 / (2 * D ^ 2)) =
      (√(2 * π * D ^ 2))⁻¹ / N * Real.exp (ε - Real.log 2 + -(K * Real.log 2 - (x - ε - D ^ 2 / 2)) ^ 2 / (2 * D ^ 2)) := by
    rw [Real.exp_add, Real.exp_sub, ← h2']; ring
  rw [e1, e2]
  congr 2
  field_simp
  ring

/-- The comb times `e^x`, in Fourier form. -/
lemma comb_fourier {N : ℕ} (table : Fin N → ℝ) (D : ℝ) (hN : 0 < N) (hD : D ≠ 0) (x : ℝ) :
    ((combDensity N table D x * Real.exp x : ℝ) : ℂ) =
      ((1 / (2 * N * Real.log 2) : ℝ) : ℂ) * ∑' n : ℤ, (Real.exp (-(freq n) ^ 2 * D ^ 2 / 2) : ℂ) *
        cexp (-I * (freq n : ℂ) * ((x - D ^ 2 / 2 : ℝ) : ℂ)) * tableSum table n := by
  have hD2 : 0 < D ^ 2 := by positivity
  have hL := log_two_pos'
  set L := Real.log 2
  -- the real comb as a finite sum of Gaussian combs
  have hsum : ∀ J, Summable fun K : ℤ => Real.exp (table J) / (2 * N) * (√(2 * π * D ^ 2))⁻¹ *
      Real.exp (-(K * L - (x - table J - D ^ 2 / 2)) ^ 2 / (2 * D ^ 2)) := fun J =>
    (summable_gauss_comb hL hD2 _).mul_left _
  have hreal : combDensity N table D x * Real.exp x = ∑ J, Real.exp (table J) / (2 * N) * (√(2 * π * D ^ 2))⁻¹ *
      ∑' K : ℤ, Real.exp (-(K * L - (x - table J - D ^ 2 / 2)) ^ 2 / (2 * D ^ 2)) := by
    rw [combDensity, mul_comm, ← tsum_mul_left]
    simp_rw [Finset.mul_sum, comb_term N D x _ hD]
    rw [Summable.tsum_finsetSum fun J _ => hsum J]
    exact Finset.sum_congr rfl fun J _ => tsum_mul_left
  rw [hreal, ofReal_sum]
  have hpois : ∀ J : Fin N, ((∑' K : ℤ, Real.exp (-(K * L - (x - table J - D ^ 2 / 2)) ^ 2 / (2 * D ^ 2)) : ℝ) : ℂ) =
      ((√(2 * π * D ^ 2) / L : ℝ) : ℂ) * ∑' n : ℤ, (Real.exp (-(2 * π * n / L) ^ 2 * D ^ 2 / 2) : ℂ) *
        cexp (-I * (2 * π * n / L : ℝ) * ((x - table J - D ^ 2 / 2 : ℝ) : ℂ)) := fun J =>
    poisson_gauss hL hD2 _
  have hnorm : ∀ (r t : ℝ), ‖cexp (-I * (r : ℂ) * (t : ℂ))‖ = 1 := fun r t => by
    rw [show -I * (r : ℂ) * (t : ℂ) = ((-(r * t) : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hG : ∀ J : Fin N, Summable fun n : ℤ => (Real.exp (-(2 * π * n / L) ^ 2 * D ^ 2 / 2) : ℂ) *
      cexp (-I * (2 * π * n / L : ℝ) * ((x - table J - D ^ 2 / 2 : ℝ) : ℂ)) := by
    intro J
    refine Summable.of_norm ((summable_gauss_dual hL hD2).congr fun n => ?_)
    rw [norm_mul, hnorm, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hsqrt : (√(2 * π * D ^ 2) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  calc ∑ J, ((Real.exp (table J) / (2 * N) * (√(2 * π * D ^ 2))⁻¹ *
        ∑' K : ℤ, Real.exp (-(K * L - (x - table J - D ^ 2 / 2)) ^ 2 / (2 * D ^ 2)) : ℝ) : ℂ)
      = ∑ J, ∑' n : ℤ, ((Real.exp (table J) / (2 * N) * (√(2 * π * D ^ 2))⁻¹ : ℝ) : ℂ) *
          ((√(2 * π * D ^ 2) / L : ℝ) : ℂ) * ((Real.exp (-(2 * π * n / L) ^ 2 * D ^ 2 / 2) : ℂ) *
          cexp (-I * (2 * π * n / L : ℝ) * ((x - table J - D ^ 2 / 2 : ℝ) : ℂ))) := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [ofReal_mul, hpois J, tsum_mul_left]; ring
    _ = ∑' n : ℤ, ∑ J, ((Real.exp (table J) / (2 * N) * (√(2 * π * D ^ 2))⁻¹ : ℝ) : ℂ) *
          ((√(2 * π * D ^ 2) / L : ℝ) : ℂ) * ((Real.exp (-(2 * π * n / L) ^ 2 * D ^ 2 / 2) : ℂ) *
          cexp (-I * (2 * π * n / L : ℝ) * ((x - table J - D ^ 2 / 2 : ℝ) : ℂ))) :=
        (Summable.tsum_finsetSum fun J _ => (hG J).mul_left _).symm
    _ = _ := by
        rw [← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [tableSum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        have hf : freq n = 2 * π * n / L := rfl
        rw [hf]
        have hsplit : cexp (-I * ((2 * π * n / L : ℝ) : ℂ) * ((x - table J - D ^ 2 / 2 : ℝ) : ℂ)) =
            cexp (-I * ((2 * π * n / L : ℝ) : ℂ) * ((x - D ^ 2 / 2 : ℝ) : ℂ)) *
              cexp (I * ((2 * π * n / L : ℝ) : ℂ) * (table J : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hsplit]
        push_cast
        field_simp

lemma norm_cexp_neg_I_mul (r t : ℝ) : ‖cexp (-I * (r : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show -I * (r : ℂ) * (t : ℂ) = ((-(r * t) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma summable_dither_weights {D : ℝ} (hD : D ≠ 0) :
    Summable fun n : ℤ => Real.exp (-(freq n) ^ 2 * D ^ 2 / 2) :=
  summable_gauss_dual log_two_pos' (by positivity)

theorem comb : Comb := by
  intro N table D hN hD
  have hS0 := tableSum_zero_pos table hN
  have hL := log_two_pos'
  have hC : 0 < level table := by unfold level; positivity
  refine ⟨fun x => combDensity N table D x * Real.exp x / level table - 1, fun x => ⟨?_, ?_⟩⟩
  · show combDensity N table D x =
      level table * Real.exp (-x) * (1 + (combDensity N table D x * Real.exp x / level table - 1))
    rw [add_sub_cancel, Real.exp_neg]
    have := Real.exp_pos x
    field_simp
  -- the Fourier form, divided by `C`
  set S0 := ∑ J, Real.exp (table J) with hS0def
  set g : ℤ → ℝ := fun n => Real.exp (-(freq n) ^ 2 * D ^ 2 / 2) with hgdef
  set F : ℤ → ℂ := fun n => (g n : ℂ) * cexp (-I * (freq n : ℂ) * ((x - D ^ 2 / 2 : ℝ) : ℂ)) * tableSum table n /
    (S0 : ℂ) with hFdef
  have hg : Summable g := summable_dither_weights hD
  have hS0' : (S0 : ℂ) ≠ 0 := by exact_mod_cast hS0.ne'
  have hFn : ∀ n, ‖F n‖ = g n * ‖tableSum table n‖ / S0 := by
    intro n
    simp only [F, norm_div, norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_of_nonneg hS0.le, g]
  have hFle : ∀ n, ‖F n‖ ≤ g n := by
    intro n
    rw [hFn, div_le_iff₀ hS0]
    exact mul_le_mul_of_nonneg_left (norm_tableSum_le table n) (Real.exp_pos _).le
  have hFs : Summable F := Summable.of_norm_bounded hg hFle
  have hF0 : F 0 = 1 := by
    simp only [F, g, freq_zero, tableSum_zero, ← hS0def]
    simp [hS0']
  have hT : (∑' n : ℤ, (Real.exp (-(freq n) ^ 2 * D ^ 2 / 2) : ℂ) * cexp (-I * (freq n : ℂ) * ((x - D ^ 2 / 2 : ℝ) : ℂ)) *
      tableSum table n) = (S0 : ℂ) * ∑' n, F n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [F, g]
    field_simp
  have hmain : ((combDensity N table D x * Real.exp x / level table - 1 : ℝ) : ℂ) = ∑' n, F n - 1 := by
    rw [ofReal_sub, ofReal_div, comb_fourier table D hN hD x, hT, ofReal_one]
    congr 1
    unfold level
    rw [← hS0def]
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hL' : (Real.log 2 : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  -- the terms other than `n = 0`
  set G : ℤ → ℂ := fun n => if n = 0 then 0 else F n with hGdef
  have hsplit : ∑' n, F n - 1 = ∑' n, G n := by
    rw [hFs.tsum_eq_add_tsum_ite 0, hF0]; ring
  set H : ℤ → ℝ := fun n => if n = 0 then 0 else g n * ‖tableSum table n‖ / S0 with hHdef
  have hGH : ∀ n, ‖G n‖ = H n := by
    intro n; by_cases h : n = 0 <;> simp [G, H, h, hFn]
  have hH : Summable H := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hg
    · rw [← hGH]; exact norm_nonneg _
    · rw [← hGH]; by_cases h : n = 0
      · simp [G, h]; exact (Real.exp_pos _).le
      · simp only [G, h, if_false]; exact hFle n
  have hbound : |combDensity N table D x * Real.exp x / level table - 1| ≤ ∑' n, H n := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hmain, hsplit]
    calc ‖∑' n, G n‖ ≤ ∑' n, ‖G n‖ := norm_tsum_le_tsum_norm (hH.congr fun n => (hGH n).symm)
      _ = ∑' n, H n := tsum_congr hGH
  -- the sum over `n ≠ 0` is the ripple
  have hpair : ∀ n : ℕ, H n + H (-n) = if n = 0 then 0 else 2 * (‖coeff table n‖ * g n) := by
    intro n
    by_cases h : n = 0
    · subst h; simp [H]
    · have h1 : (n : ℤ) ≠ 0 := by exact_mod_cast h
      have h2 : -(n : ℤ) ≠ 0 := neg_ne_zero.mpr h1
      have hgneg : g (-n) = g n := by simp only [g, freq_neg, neg_sq]
      simp only [H, h1, h2, if_false, h, hgneg, coeff_eq, norm_div, norm_tableSum_neg, tableSum_zero,
        ← hS0def, Complex.norm_of_nonneg hS0.le]
      ring
  have hsumH := hH.hasSum.nat_add_neg
  have hH0 : H 0 = 0 := by simp [H]
  rw [hH0, add_zero] at hsumH
  refine hbound.trans (le_of_eq ?_)
  rw [← hsumH.tsum_eq]
  simp_rw [hpair]
  have hs2 : Summable fun n : ℕ => if n = 0 then (0 : ℝ) else 2 * (‖coeff table n‖ * g n) :=
    hsumH.summable.congr hpair
  rw [hs2.tsum_eq_zero_add]
  simp only [if_true, zero_add, Nat.succ_ne_zero, if_false, ripple, g]
  rw [tsum_mul_left]
  push_cast
  rfl

end Glaze
