import Common.Tools.SpectrumEnergy
/-! # Rounding with small discrepancy, and self-adjoint elements by their values

Each real may be rounded up or down so that given linear forms in the errors stay small: the method of conditional means on
Hoeffding's bound. The cosines at the 128 roots in the upper half plane carry a self-adjoint element to its values and back. -/
noncomputable section
namespace Common.Spectrum
open Classical Finset Real MeasureTheory ProbabilityTheory
variable {ι κ : Type} [Fintype ι]

/-- Hoeffding's lemma on two points. -/
theorem two_point {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : ℝ) : (1 - p) * exp (b * -p) + p * exp (b * (1 - p)) ≤ exp (b ^ 2 / 8) := by
  let ν : PMF Bool := PMF.ofFintype (fun c => if c then .ofReal p else .ofReal (1 - p)) (by
    rw [Fintype.sum_bool, if_pos rfl, if_neg (by simp), ← ENNReal.ofReal_add h0 (by linarith)]; simp)
  let μ := ν.toMeasure
  let X : Bool → ℝ := fun c => if c then 1 - p else -p
  have int : ∀ f : Bool → ℝ, ∫ c, f c ∂μ = (1 - p) * f false + p * f true := fun f => by
    rw [PMF.integral_eq_sum, Fintype.sum_bool, add_comm]
    simp [ν, ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (sub_nonneg.2 h1)]
  have hs := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := μ) (X := X) (a := -p) (b := 1 - p)
    (measurable_of_countable _).aemeasurable (ae_of_all _ fun c => by cases c <;> simp [X])
    (by rw [int]; simp [X]; ring)
  have hle := hs.mgf_le b
  have hpar : (((‖(1 - p) - -p‖₊ / 2) ^ 2 : NNReal) : ℝ) = 1 / 4 := by rw [show 1 - p - -p = 1 by ring]; norm_num
  rw [hpar, mgf, int, show 1 / 4 * b ^ 2 / 2 = b ^ 2 / 8 by ring] at hle
  simpa [X] using hle

theorem exists_round_aux (y : κ → ℝ) (b : ι → κ → ℝ) (s : Finset κ) : ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) → ∃ z : κ → ℤ,
    (∀ t, ⌊y t⌋ ≤ z t ∧ z t ≤ ⌈y t⌉) ∧ ∑ i, c i * exp (∑ t ∈ s, b i t * (z t - y t)) ≤ ∑ i, c i * exp (∑ t ∈ s, b i t ^ 2 / 8) := by
  induction s using Finset.induction_on with
  | empty => intro c _; exact ⟨fun t => ⌊y t⌋, fun t => ⟨le_rfl, Int.floor_le_ceil _⟩, by simp⟩
  | insert t₀ s ht ih =>
    intro c hc
    obtain ⟨z, hz, h⟩ := ih (fun i => c i * exp (b i t₀ ^ 2 / 8)) fun i => mul_nonneg (hc i) (exp_pos _).le
    set p := Int.fract (y t₀)
    set c' := fun i => c i * exp (∑ t ∈ s, b i t * (z t - y t))
    have val : ∀ n : ℤ, ∑ i, c i * exp (∑ t ∈ insert t₀ s, b i t * (Function.update z t₀ n t - y t)) =
        ∑ i, c' i * exp (b i t₀ * (n - y t₀)) := fun n => sum_congr rfl fun i _ => by
      rw [sum_insert ht, Function.update_self, sum_congr rfl fun t h => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem h ht)], exp_add]
      simp only [c']; ring
    have top : ∑ i, c' i * exp (b i t₀ ^ 2 / 8) ≤ ∑ i, c i * exp (∑ t ∈ insert t₀ s, b i t ^ 2 / 8) := by
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (h.trans_eq (sum_congr rfl fun i _ => ?_))
      · simp only [c']; ring
      · rw [sum_insert ht, exp_add, mul_assoc]
    have avg : (1 - p) * ∑ i, c' i * exp (b i t₀ * -p) + p * ∑ i, c' i * exp (b i t₀ * (1 - p)) ≤ ∑ i, c' i * exp (b i t₀ ^ 2 / 8) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (two_point (Int.fract_nonneg (y t₀)) (Int.fract_lt_one _).le (b i t₀)) (mul_nonneg (hc i) (exp_pos _).le))
      simp only [c', p]; ring
    have mem : ∀ n : ℤ, ⌊y t₀⌋ ≤ n → n ≤ ⌈y t₀⌉ → ∀ t, ⌊y t⌋ ≤ Function.update z t₀ n t ∧ Function.update z t₀ n t ≤ ⌈y t⌉ := by
      intro n h1 h2 t
      by_cases e : t = t₀
      · subst e; rw [Function.update_self]; exact ⟨h1, h2⟩
      · rw [Function.update_of_ne e]; exact hz t
    have e1 : ((⌊y t₀⌋ : ℤ) : ℝ) - y t₀ = -p := by simp only [p, Int.fract]; ring
    by_cases low : ∑ i, c' i * exp (b i t₀ * -p) ≤ ∑ i, c' i * exp (b i t₀ ^ 2 / 8)
    · exact ⟨_, mem _ le_rfl (Int.floor_le_ceil _), by rw [val, e1]; exact low.trans top⟩
    · have p0 : 0 ≤ p := Int.fract_nonneg _
      have p1 : p < 1 := Int.fract_lt_one _
      have pos : 0 < p := lt_of_le_of_ne p0 fun e => low (by rw [← e] at avg ⊢; simpa using avg)
      refine ⟨_, mem (⌊y t₀⌋ + 1) (by omega) ?_, ?_⟩
      · rw [Int.add_one_le_iff, Int.lt_ceil]; linarith
      · rw [val, show ((⌊y t₀⌋ + 1 : ℤ) : ℝ) - y t₀ = 1 - p by push_cast; linarith]
        refine le_trans ?_ top
        nlinarith [not_le.1 low]

/-- **Rounding.** If Hoeffding's bounds for the forms `b i` at the levels `θ i` sum to less than one, some rounding keeps each form
below its level. -/
theorem exists_round [Fintype κ] (y : κ → ℝ) (b : ι → κ → ℝ) (θ : ι → ℝ) (h : ∑ i, exp (∑ t, b i t ^ 2 / 8 - θ i) < 1) :
    ∃ z : κ → ℤ, (∀ t, ⌊y t⌋ ≤ z t ∧ z t ≤ ⌈y t⌉) ∧ ∀ i, ∑ t, b i t * (z t - y t) ≤ θ i := by
  obtain ⟨z, hz, hs⟩ := exists_round_aux y b univ (fun i => exp (-θ i)) fun _ => (exp_pos _).le
  refine ⟨z, hz, fun i => ?_⟩
  have h1 := single_le_sum (f := fun i => exp (-θ i) * exp (∑ t, b i t * (z t - y t))) (fun _ _ => by positivity) (mem_univ i)
  have h2 : exp (-θ i) * exp (∑ t, b i t * (z t - y t)) < 1 := (h1.trans hs).trans_lt (by
    simpa only [← exp_add, neg_add_eq_sub] using h)
  rw [← exp_add, exp_lt_one_iff] at h2
  linarith

/-! ## Cosines -/

/-- The cosine of `t` times the angle of the root `j`. -/
def cs (t j : Fin 128) : ℝ := (Spectral.zz j ^ (t : ℕ)).re
/-- How often coefficient `t` counts in a self-adjoint element. -/
def twice (t : Fin 128) : ℝ := if t = 0 then 1 else 2
/-- The value at the root `j` of the self-adjoint element with the first coefficients `k`. -/
def vals (k : Fin 128 → ℝ) (j : Fin 128) : ℝ := ∑ t, twice t * k t * cs t j
/-- The first coefficients of the self-adjoint element with the values `v`. -/
def coef (v : Fin 128 → ℝ) (t : Fin 128) : ℝ := (∑ j, v j * cs t j) / 128

theorem cs_zero (j : Fin 128) : cs 0 j = 1 := by simp [cs]
theorem abs_cs_le (t j : Fin 128) : |cs t j| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, Spectral.zz_norm, one_pow])
theorem re_mirror (j k : ℕ) (hk : k ≤ 256) : (Spectral.zz j ^ (256 - k)).re = -(Spectral.zz j ^ k).re := by
  have h1 : Spectral.zz j ^ (256 - k) * Spectral.zz j ^ k = -1 := by rw [← pow_add, Nat.sub_add_cancel hk, Spectral.zz_pow]
  have h2 : Spectral.zz j ^ k * (starRingEnd ℂ) (Spectral.zz j ^ k) = 1 := by
    rw [Complex.mul_conj', norm_pow, Spectral.zz_norm]; simp
  have : Spectral.zz j ^ (256 - k) = -(starRingEnd ℂ) (Spectral.zz j ^ k) := by
    linear_combination (starRingEnd ℂ) (Spectral.zz j ^ k) * h1 - Spectral.zz j ^ (256 - k) * h2
  rw [this, Complex.neg_re, Complex.conj_re]
/-- A sum over 256 places that is even under `k ↦ 256 - k` and has no term at 128. -/
theorem sum_fold (f : ℕ → ℝ) (h : ∀ k ≤ 256, f (256 - k) = f k) (h0 : f 128 = 0) :
    ∑ k : Fin 256, f k = ∑ t : Fin 128, twice t * f t := by
  have e : ∑ t : Fin 128, twice t * f t = f 0 + 2 * ∑ t ∈ range 127, f (t + 1) := by
    rw [Fin.sum_univ_succ, mul_sum, Finset.sum_range]
    simp [twice, Fin.succ_ne_zero]
  rw [e, ← Finset.sum_range, show 256 = 128 + 128 from rfl, sum_range_add, sum_range_succ', sum_range_succ' (fun x => f (128 + x)),
    ← sum_range_reflect (fun x => f (128 + (x + 1)))]
  have e2 : ∑ t ∈ range 127, f (128 + (127 - 1 - t + 1)) = ∑ t ∈ range 127, f (t + 1) := sum_congr rfl fun t ht => by
    rw [← h (t + 1) (by have := mem_range.1 ht; omega)]; congr 1; have := mem_range.1 ht; omega
  rw [e2, add_zero, h0]; ring
theorem cs_orth (j l : Fin 128) : ∑ t, twice t * (cs t j * cs t l) = if j = l then 128 else 0 := by
  have h := wave_orth j l true true
  simp only [wave, if_true, and_true] at h
  rw [← h, sum_fold (fun k => (Spectral.zz j ^ k).re * (Spectral.zz l ^ k).re) (fun k hk => by
    rw [re_mirror _ _ hk, re_mirror _ _ hk, neg_mul_neg]) (by
    have := re_mirror j 128 (by norm_num); rw [show (Spectral.zz j ^ 128).re = 0 by linarith, zero_mul])]
  rfl
theorem cs_orth' (t u : Fin 128) : twice t * ∑ j, cs t j * cs u j = if t = u then 128 else 0 := by
  have h : (Matrix.of fun j t => cs t j / 128) * (Matrix.of fun t l => twice t * cs t l) = (1 : Matrix (Fin 128) (Fin 128) ℝ) := by
    ext j l
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [sum_congr rfl (g := fun t => twice t * (cs t j * cs t l) / 128) fun t _ => by ring, ← sum_div, cs_orth]
    split_ifs <;> simp
  have h' := mul_eq_one_comm.1 h
  have := congrFun (congrFun h' t) u
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at this
  rw [sum_congr rfl (g := fun j => twice t * (cs t j * cs u j) / 128) fun j _ => by ring, ← sum_div, ← mul_sum] at this
  split_ifs at this ⊢ <;> linarith
theorem vals_coef (v : Fin 128 → ℝ) : vals (coef v) = v := by
  funext j
  simp only [vals, coef]
  rw [sum_congr rfl (g := fun t => ∑ l, v l / 128 * (twice t * (cs t l * cs t j))) fun t _ => by
    rw [sum_div, mul_sum, sum_mul]; exact sum_congr rfl fun l _ => by ring, sum_comm]
  simp only [← mul_sum, cs_orth]
  simp
/-- A mean against values, in coefficients. -/
theorem mean_mul_vals (w k : Fin 128 → ℝ) : (∑ j, w j * vals k j) / 128 = ∑ t, twice t * coef w t * k t := by
  simp only [vals, coef, mul_sum]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_div, sum_div, mul_sum, sum_mul]
  exact sum_congr rfl fun j _ => by ring
theorem coef_vals (k : Fin 128 → ℝ) : coef (vals k) = k := by
  funext u
  have : ∀ t, ∑ j, twice t * k t * cs t j * cs u j = k t * if t = u then 128 else 0 := fun t => by
    rw [← cs_orth', mul_sum, mul_sum]; exact sum_congr rfl fun j _ => by ring
  simp only [vals, coef, sum_mul]
  rw [sum_comm]
  simp [this]
/-- Parseval's identity, from coefficients and from values. -/
theorem mean_vals_sq (k : Fin 128 → ℝ) : (∑ j, vals k j ^ 2) / 128 = ∑ t, twice t * k t ^ 2 := by
  simp only [sq, mean_mul_vals, coef_vals, mul_assoc]
theorem sum_coef_sq (w : Fin 128 → ℝ) : ∑ t, twice t * coef w t ^ 2 = (∑ j, w j ^ 2) / 128 := by
  rw [← mean_vals_sq, vals_coef]
theorem sum_cs {t : Fin 128} (ht : t ≠ 0) : ∑ j, cs t j = 0 ∧ ∑ j, cs t j ^ 2 = 64 := by
  have h1 := cs_orth' t 0
  have h2 := cs_orth' t t
  simp only [twice, if_neg ht, cs_zero, mul_one, if_true, ← sq] at h1 h2
  exact ⟨by linarith, by linarith⟩
theorem sum_cs_pow {t : Fin 128} (ht : t ≠ 0) : ∑ j, cs t j ^ 3 = 0 ∧ ∑ j, cs t j ^ 4 ≤ 48 := by
  have t0 : t.val ≠ 0 := fun e => ht (Fin.ext e)
  have dbl : ∀ j : Fin 128, cs t j ^ 2 = (1 + (Spectral.zz j ^ (2 * t.val)).re) / 2 := fun j => by
    have h := Complex.sq_norm (Spectral.zz j ^ t.val)
    rw [norm_pow, Spectral.zz_norm, Complex.normSq_apply] at h
    rw [mul_comm, pow_mul, sq (Spectral.zz j ^ t.val), Complex.mul_re, cs]
    norm_num at h
    linarith
  obtain ⟨u, e, u0, ut, e1, h⟩ : ∃ (u : Fin 128) (e : ℝ), u ≠ 0 ∧ t ≠ u ∧ e ^ 2 ≤ 1 ∧ ∀ j, cs t j ^ 2 = (1 + e * cs u j) / 2 := by
    have := t.2
    rcases lt_trichotomy (2 * t.val) 128 with h | h | h
    · exact ⟨⟨2 * t, h⟩, 1, fun e => by have : 2 * t.val = 0 := congrArg Fin.val e; omega,
        fun e => by have : t.val = 2 * t.val := congrArg Fin.val e; omega, by norm_num, fun j => by rw [dbl, one_mul]; rfl⟩
    · refine ⟨⟨1, by norm_num⟩, 0, fun e => by simpa using congrArg Fin.val e, fun e => by
        have : t.val = 1 := congrArg Fin.val e
        omega, by norm_num, fun j => ?_⟩
      have := re_mirror j 128 (by norm_num)
      rw [dbl, h, show (Spectral.zz j ^ 128).re = 0 by linarith, zero_mul]
    · refine ⟨⟨256 - 2 * t, by omega⟩, -1, fun e => by have : 256 - 2 * t.val = 0 := congrArg Fin.val e; omega,
        fun e => by have : t.val = 256 - 2 * t.val := congrArg Fin.val e; omega, by norm_num, fun j => ?_⟩
      rw [dbl, cs, re_mirror j (2 * t) (by omega)]; ring
  have o := cs_orth' t u
  rw [if_neg ut, twice, if_neg ht] at o
  constructor
  · have : ∀ j, cs t j ^ 3 = cs t j / 2 + e / 2 * (cs t j * cs u j) := fun j => by rw [pow_succ, h]; ring
    simp only [this, sum_add_distrib, ← sum_div, ← mul_sum, (sum_cs ht).1]
    linear_combination e / 4 * o
  · have : ∀ j, cs t j ^ 4 = 1 / 4 + e / 2 * cs u j + e ^ 2 / 4 * cs u j ^ 2 := fun j => by
      rw [show cs t j ^ 4 = (cs t j ^ 2) ^ 2 by ring, h]; ring
    simp only [this, sum_add_distrib, ← mul_sum, (sum_cs u0).1, (sum_cs u0).2, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
theorem sum_twice_cs_sq (j : Fin 128) : ∑ t, (twice t * cs t j) ^ 2 = 255 := by
  have h := cs_orth j j
  rw [if_pos rfl] at h
  have : ∀ t, (twice t * cs t j) ^ 2 = 2 * (twice t * (cs t j * cs t j)) - if t = 0 then 1 else 0 := fun t => by
    unfold twice; split_ifs with e
    · subst e; rw [cs_zero]; norm_num
    · ring
  simp only [this, sum_sub_distrib, ← mul_sum, h]
  simp; norm_num
end Common.Spectrum
