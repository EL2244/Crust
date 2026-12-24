import Glaze.Proof.Lack
import Glaze.Proof.Release

/-! # Glaze: the mass of the missing terms below zero is convex

The comb's density falls when its ripple and the slope of the ripple are small. The density of the terms `K < 0` then
falls on the whole line, and its mass from `Λ - a` on is convex in `a`. -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

variable {N : ℕ} {table : Fin N → ℝ} {s D₀ : ℝ}

/-! ## The comb's density falls -/

/-- The terms of the ripple over all integers other than zero, before the division by `Σ e^{ε_J}`. -/
def rippleTerm (table : Fin N → ℝ) (D : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else exp (-(freq n) ^ 2 * D ^ 2 / 2) * ‖tableSum table n‖

lemma hasSum_rippleTerm (hN : 0 < N) {D : ℝ} (hD : D ≠ 0) :
    HasSum (rippleTerm table D) ((∑ J, exp (table J)) * ripple table D) := by
  have hS := tableSum_zero_pos table hN
  have hH : Summable (rippleTerm table D) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      ((summable_dither_weights hD).mul_right (∑ J, exp (table J)))
    · unfold rippleTerm; split_ifs <;> positivity
    · unfold rippleTerm; split_ifs
      · positivity
      · exact mul_le_mul_of_nonneg_left (norm_tableSum_le table n) (exp_pos _).le
  have hpair : ∀ n : ℕ, rippleTerm table D ((n + 1 : ℕ) : ℤ) + rippleTerm table D (-((n + 1 : ℕ) : ℤ)) =
      (∑ J, exp (table J)) * (2 * (‖coeff table (n + 1)‖ * exp (-freq (n + 1) ^ 2 * D ^ 2 / 2))) := by
    intro n
    have h1 : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    have h2 : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [rippleTerm, rippleTerm, if_neg h1, if_neg h2, freq_neg, neg_sq, norm_tableSum_neg, coeff_eq, norm_div,
      norm_tableSum_neg, tableSum_zero, Complex.norm_of_nonneg hS.le]
    push_cast
    field_simp
    ring
  have hsum := hH.hasSum.nat_add_neg
  have h0 : rippleTerm table D 0 = 0 := if_pos rfl
  rw [h0, add_zero] at hsum
  convert hH.hasSum using 1
  rw [← hsum.tsum_eq, hsum.summable.tsum_eq_zero_add]
  simp only [hpair, Nat.cast_zero, neg_zero, h0, zero_add]
  rw [tsum_mul_left, tsum_mul_left, ripple]

lemma ripple_nonneg (table : Fin N → ℝ) (D : ℝ) : 0 ≤ ripple table D :=
  mul_nonneg two_pos.le (tsum_nonneg fun _ => by positivity)

lemma norm_phase_sub (r a b : ℝ) :
    ‖Complex.exp (-Complex.I * (r : ℂ) * (a : ℂ)) - Complex.exp (-Complex.I * (r : ℂ) * (b : ℂ))‖ ≤ |r| * |a - b| := by
  have e : Complex.exp (-Complex.I * (r : ℂ) * (a : ℂ)) - Complex.exp (-Complex.I * (r : ℂ) * (b : ℂ)) =
      Complex.exp (-Complex.I * (r : ℂ) * (b : ℂ)) * (Complex.exp (Complex.I * ((r * (b - a) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast; ring
  rw [e, norm_mul, norm_cexp_neg_I_mul, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_sub_comm]

lemma weight_slope (h : D₀ ^ 2 < s ^ 2) (φ : ℝ) :
    exp (-φ ^ 2 * s ^ 2 / 2) * |φ| ≤ exp (-φ ^ 2 * D₀ ^ 2 / 2) * (1 / √(s ^ 2 - D₀ ^ 2)) := by
  have hw : 0 < s ^ 2 - D₀ ^ 2 := by linarith
  have hr := Real.sqrt_pos.2 hw
  have hsq : (|φ| * √(s ^ 2 - D₀ ^ 2)) ^ 2 = φ ^ 2 * (s ^ 2 - D₀ ^ 2) := by rw [mul_pow, sq_abs, Real.sq_sqrt hw.le]
  have h1 : |φ| * √(s ^ 2 - D₀ ^ 2) ≤ exp (φ ^ 2 * (s ^ 2 - D₀ ^ 2) / 2) := by
    refine le_trans ?_ (add_one_le_exp _)
    rw [← hsq]
    nlinarith [sq_nonneg (|φ| * √(s ^ 2 - D₀ ^ 2) - 1)]
  have e : exp (-φ ^ 2 * D₀ ^ 2 / 2) = exp (-φ ^ 2 * s ^ 2 / 2) * exp (φ ^ 2 * (s ^ 2 - D₀ ^ 2) / 2) := by
    rw [← exp_add]; congr 1; ring
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [mul_one_div, le_div_iff₀ hr]
  exact h1

/-- The comb's density times `e^x` moves slowly. -/
lemma comb_slope (hN : 0 < N) (h0 : 0 < D₀) (h : D₀ < s) (x y : ℝ) :
    |combDensity N table s x * exp x - combDensity N table s y * exp y| ≤
      level table * (ripple table D₀ * (1 / √(s ^ 2 - D₀ ^ 2))) * |x - y| := by
  have hs : s ≠ 0 := (h0.trans h).ne'
  have hsq : D₀ ^ 2 < s ^ 2 := pow_lt_pow_left₀ h h0.le two_ne_zero
  have hL := log_two_pos'
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℝ → ℤ → ℂ := fun x n => (exp (-(freq n) ^ 2 * s ^ 2 / 2) : ℂ) *
    Complex.exp (-Complex.I * (freq n : ℂ) * ((x - s ^ 2 / 2 : ℝ) : ℂ)) * tableSum table n with hF
  have hFs : ∀ x, Summable (F x) := fun x =>
    Summable.of_norm_bounded ((summable_dither_weights hs).mul_right (∑ J, exp (table J))) fun n => by
      simp only [F, norm_mul, norm_cexp_neg_I_mul, mul_one, Complex.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (norm_tableSum_le table n) (exp_pos _).le
  have hb : ∀ n, ‖F x n - F y n‖ ≤ rippleTerm table D₀ n * (1 / √(s ^ 2 - D₀ ^ 2) * |x - y|) := fun n => by
    have e : F x n - F y n = (exp (-(freq n) ^ 2 * s ^ 2 / 2) : ℂ) *
        (Complex.exp (-Complex.I * (freq n : ℂ) * ((x - s ^ 2 / 2 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * (freq n : ℂ) * ((y - s ^ 2 / 2 : ℝ) : ℂ))) * tableSum table n := by
      simp only [F]; ring
    have p := norm_phase_sub (freq n) (x - s ^ 2 / 2) (y - s ^ 2 / 2)
    rw [sub_sub_sub_cancel_right] at p
    rw [e, norm_mul, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p (exp_pos _).le) (norm_nonneg _)).trans ?_
    unfold rippleTerm
    split_ifs with hn
    · simp [hn, freq_zero]
    · have := mul_le_mul_of_nonneg_right (weight_slope hsq (freq n))
        (mul_nonneg (abs_nonneg (x - y)) (norm_nonneg (tableSum table n)))
      calc _ = exp (-freq n ^ 2 * s ^ 2 / 2) * |freq n| * (|x - y| * ‖tableSum table n‖) := by ring
        _ ≤ _ := this
        _ = _ := by ring
  have hR := (hasSum_rippleTerm (table := table) hN h0.ne').mul_right (1 / √(s ^ 2 - D₀ ^ 2) * |x - y|)
  have hsum := tsum_of_norm_bounded hR hb
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, comb_fourier table s hN hs x,
    comb_fourier table s hN hs y, ← mul_sub, ← (hFs x).tsum_sub (hFs y), norm_mul,
    Complex.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans (le_of_eq ?_)
  unfold level
  field_simp

lemma combDensity_anti (hN : 0 < N) (h0 : 0 < D₀) (h : D₀ < s)
    (hr : ripple table D₀ * (1 + 1 / √(s ^ 2 - D₀ ^ 2)) ≤ 1) : Antitone (combDensity N table s) := by
  intro x y hxy
  obtain ⟨e, he⟩ := comb N table s hN (h0.trans h).ne'
  have hC := level_pos table hN
  have low : level table * (1 - ripple table D₀) ≤ combDensity N table s x * exp x := by
    have e1 := (abs_le.1 ((he x).2.trans (ripple_anti table hN h0 h.le))).1
    rw [(he x).1, show level table * exp (-x) * (1 + e x) * exp x = level table * (1 + e x) * (exp (-x) * exp x) by ring,
      ← exp_add, neg_add_cancel, exp_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le
  have slope := (abs_le.1 (comb_slope (table := table) hN h0 h y x)).2
  rw [abs_of_nonneg (sub_nonneg.2 hxy)] at slope
  have small : ripple table D₀ * (1 / √(s ^ 2 - D₀ ^ 2)) ≤ 1 - ripple table D₀ := by linarith
  have pos : 0 ≤ ripple table D₀ * (1 / √(s ^ 2 - D₀ ^ 2)) := mul_nonneg (ripple_nonneg _ _) (by positivity)
  have u0 : 0 ≤ combDensity N table s x * exp x := (mul_nonneg hC.le (pos.trans small)).trans low
  have step : combDensity N table s y * exp y ≤ combDensity N table s x * exp x * exp (y - x) := by
    have a := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left small hC.le).trans low) (sub_nonneg.2 hxy)
    have b := mul_le_mul_of_nonneg_left (add_one_le_exp (y - x)) u0
    linarith
  rw [mul_assoc, ← exp_add, add_sub_cancel] at step
  exact le_of_mul_le_mul_right step (exp_pos y)

/-! ## The density of the terms below zero falls -/

/-- The density, after the honest scores, of the terms whose integer lies in `I`. -/
def partDensity (table : Fin N → ℝ) (I : Set ℤ) (s x : ℝ) : ℝ≥0∞ :=
  ∫⁻ e, gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - e) ∂tablePart N table I

open Classical in
lemma partDensity_eq (I : Set ℤ) (x : ℝ) : partDensity table I s x = ∑' K : ℤ, if K ∈ I then
    ∑' J, wt N K * gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - (K * log 2 + table J)) else 0 :=
  lintegral_tablePart table _ (g := fun e => gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - e))
    ((measurable_gaussianPDF _ _).comp (by fun_prop))

lemma parts_add (hs : s ≠ 0) (x : ℝ) :
    partDensity table (Iio 0) s x + partDensity table (Ici 0) s x = ENNReal.ofReal (combDensity N table s x) := by
  have hnn : ∀ (K : ℤ) (J : Fin N), 0 ≤ (2 : ℝ) ^ (-(K + 1)) / N *
      gaussianPDFReal (-s ^ 2 / 2) (s ^ 2).toNNReal (x - (K * log 2 + table J)) := fun K J =>
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg _ _ _)
  rw [partDensity_eq, partDensity_eq, ← ENNReal.tsum_add, combDensity,
    ENNReal.ofReal_tsum_of_nonneg (fun K => Finset.sum_nonneg fun J _ => hnn K J) (summable_comb_terms N table hs x)]
  refine tsum_congr fun K => ?_
  have e : ∑' J, wt N K * gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - (K * log 2 + table J)) =
      ENNReal.ofReal (∑ J, (2 : ℝ) ^ (-(K + 1)) / N *
        gaussianPDFReal (-s ^ 2 / 2) (s ^ 2).toNNReal (x - (K * log 2 + table J))) := by
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun J _ => hnn K J]
    exact Finset.sum_congr rfl fun J _ => by rw [wt, gaussianPDF, ← ENNReal.ofReal_mul (by positivity)]
  rcases lt_or_ge K 0 with h | h
  · rw [if_pos (mem_Iio.2 h), if_neg (by simpa using h), add_zero, e]
  · rw [if_neg (by simpa using h), if_pos (mem_Ici.2 h), zero_add, e]

lemma gaussianPDF_le {μ a b : ℝ} (v : NNReal) (h : (b - μ) ^ 2 ≤ (a - μ) ^ 2) : gaussianPDF μ v a ≤ gaussianPDF μ v b := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
  exact div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)

lemma lowPart_anti (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (hs : s ≠ 0) (hc : Antitone (combDensity N table s)) :
    Antitone (partDensity table (Iio 0) s) := by
  have above : ∀ x y, -s ^ 2 / 2 ≤ x → x ≤ y → partDensity table (Iio 0) s y ≤ partDensity table (Iio 0) s x := by
    intro x y hx hxy
    rw [partDensity_eq, partDensity_eq]
    refine ENNReal.tsum_le_tsum fun K => ?_
    split_ifs with hK
    · refine ENNReal.tsum_le_tsum fun J => mul_le_mul_right (gaussianPDF_le _ ?_) _
      have := (atom_neg_iff ht K J).2 hK
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    · exact le_rfl
  have below : ∀ x y, y ≤ -s ^ 2 / 2 → x ≤ y → partDensity table (Iio 0) s y ≤ partDensity table (Iio 0) s x := by
    intro x y hy hxy
    have rise : partDensity table (Ici 0) s x ≤ partDensity table (Ici 0) s y := by
      rw [partDensity_eq, partDensity_eq]
      refine ENNReal.tsum_le_tsum fun K => ?_
      split_ifs with hK
      · refine ENNReal.tsum_le_tsum fun J => mul_le_mul_right (gaussianPDF_le _ ?_) _
        have : 0 ≤ K * log 2 + table J := not_lt.1 fun e => absurd ((atom_neg_iff ht K J).1 e) (not_lt.2 hK)
        nlinarith
      · exact le_rfl
    have fin : partDensity table (Ici 0) s y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans (parts_add hs y).le)
    refine ENNReal.le_of_add_le_add_right fin ?_
    rw [parts_add hs y]
    exact (ENNReal.ofReal_le_ofReal (hc hxy)).trans ((parts_add hs x).ge.trans (add_le_add le_rfl rise))
  intro x y hxy
  rcases le_total (-s ^ 2 / 2) x with hx | hx
  · exact above x y hx hxy
  rcases le_total y (-s ^ 2 / 2) with hy | hy
  · exact below x y hy hxy
  · exact (above _ y le_rfl hy).trans (below x _ le_rfl hx)

/-! ## From the density to its mass -/

lemma part_conv (I : Set ℤ) (hs : 0 < s ^ 2) {A : Set ℝ} (hA : MeasurableSet A) :
    Measure.conv (tablePart N table I) (dither s) A = ∫⁻ x in A, partDensity table I s x := by
  have hv : (s ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs).ne'
  have hI : Measurable (A.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator hA
  have hp := measurable_gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal
  rw [← lintegral_indicator_one hA, Measure.lintegral_conv hI, ← lintegral_indicator hA]
  have e : ∀ e : ℝ, ∫⁻ y, A.indicator 1 (e + y) ∂dither s =
      ∫⁻ x, gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - e) * A.indicator 1 x := fun e => by
    rw [dither, gaussianReal_of_var_ne_zero _ hv, lintegral_withDensity_eq_lintegral_mul _ hp
      (g := fun y => A.indicator 1 (e + y)) (hI.comp (by fun_prop)), ← lintegral_add_left_eq_self
      (fun x => gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - e) * A.indicator 1 x) e]
    simp only [Pi.mul_apply, add_sub_cancel_left]
  simp_rw [e]
  rw [lintegral_lintegral_swap (((hp.comp (measurable_snd.sub measurable_fst)).mul (hI.comp measurable_snd)).aemeasurable)]
  refine lintegral_congr fun x => ?_
  rw [lintegral_mul_const _ (f := fun e => gaussianPDF (-s ^ 2 / 2) (s ^ 2).toNNReal (x - e)) (hp.comp (by fun_prop))]
  by_cases hx : x ∈ A <;> simp [partDensity, hx]

/-- If the density of the terms `K < 0` falls, then `δ` is convex. -/
lemma convex_of_anti (hN : 0 < N) (ht : ∀ J, 0 ≤ table J ∧ table J < log 2) (hs0 : 0 < s ^ 2)
    (anti : Antitone (partDensity table (Iio 0) s)) (Λ : ℝ) : ConvexOn ℝ univ (lackLow N table s Λ) := by
  have step : ∀ {a b : ℝ}, a ≤ b → ENNReal.ofReal (lackLow N table s Λ b) =
      (∫⁻ x in Ico (Λ - b) (Λ - a), partDensity table (Iio 0) s x) + ENNReal.ofReal (lackLow N table s Λ a) :=
    fun {a b} h => by
    rw [← low_mass hN ht, ← low_mass hN ht, ← part_conv _ hs0 measurableSet_Ico,
      ← measure_union (s₁ := Ico (Λ - b) (Λ - a)) (s₂ := Ici (Λ - a))
        (disjoint_left.2 fun x hx hx' => absurd hx.2 (not_lt.2 hx')) measurableSet_Ici, Ico_union_Ici_eq_Ici (by linarith)]
  refine convexOn_of_slope_mono_adjacent convex_univ fun {a b c} _ _ hab hbc => ?_
  have up : ENNReal.ofReal (lackLow N table s Λ b) ≤
      partDensity table (Iio 0) s (Λ - b) * ENNReal.ofReal (b - a) + ENNReal.ofReal (lackLow N table s Λ a) := by
    rw [step hab.le]
    refine add_le_add ((setLIntegral_mono' measurableSet_Ico fun x hx => anti hx.1).trans (le_of_eq ?_)) le_rfl
    rw [setLIntegral_const, Real.volume_Ico]; congr 2; ring
  have down : partDensity table (Iio 0) s (Λ - b) * ENNReal.ofReal (c - b) + ENNReal.ofReal (lackLow N table s Λ b) ≤
      ENNReal.ofReal (lackLow N table s Λ c) := by
    rw [step hbc.le]
    refine add_le_add (le_trans (le_of_eq ?_)
      (setLIntegral_mono' measurableSet_Ico fun x hx => anti hx.2.le)) le_rfl
    rw [setLIntegral_const, Real.volume_Ico]; congr 2; ring
  have fin : partDensity table (Iio 0) s (Λ - b) ≠ ⊤ := fun e => by
    rw [e, ENNReal.top_mul (by simpa using hbc), top_add] at down
    exact ENNReal.ofReal_ne_top (top_le_iff.1 down)
  obtain ⟨r, hr, e⟩ : ∃ r : ℝ, 0 ≤ r ∧ partDensity table (Iio 0) s (Λ - b) = ENNReal.ofReal r :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal fin).symm⟩
  have p1 : 0 ≤ r * (b - a) := mul_nonneg hr (by linarith)
  have p2 : 0 ≤ r * (c - b) := mul_nonneg hr (by linarith)
  rw [e, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add p1 (lackLow_nonneg ..),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg p1 (lackLow_nonneg ..))] at up
  rw [e, ← ENNReal.ofReal_mul hr, ← ENNReal.ofReal_add p2 (lackLow_nonneg ..),
    ENNReal.ofReal_le_ofReal_iff (lackLow_nonneg ..)] at down
  calc (lackLow N table s Λ b - lackLow N table s Λ a) / (b - a) ≤ r := by
        rw [div_le_iff₀ (by linarith)]; linarith
    _ ≤ _ := by rw [le_div_iff₀ (by linarith)]; linarith

theorem lackConvex : LackConvex := fun _ _ _ Λ _ hN ht h0 h hr =>
  convex_of_anti hN ht (pow_pos (h0.trans h) 2) (lowPart_anti ht (h0.trans h).ne' (combDensity_anti hN h0 h hr)) Λ

end Glaze.Proof
