import LowerBounds.Reject.Rests.Proof.NumTail
/-! # A bound on the mean of `u` at a gamma variable -/
noncomputable section
namespace LowerBounds.Reject.Rests.Num
open MeasureTheory ProbabilityTheory Real Set
open LowerBounds.Reject.Gauss (phi phi_pos phi_eq)
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.Counts
open scoped ENNReal

theorem alternating (n : ℕ) : ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1) ^ n * (exp (-y) - ∑ m ∈ Finset.range n, (-y) ^ m / m.factorial) := by
  induction n with
  | zero => intro y _; simpa using (exp_pos _).le
  | succ n ih =>
    intro y hy
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (-1 : ℝ) ^ (n + 1) * (exp (-y) - ∑ m ∈ Finset.range (n + 1), (-y) ^ m / m.factorial))
        ((-1) ^ n * (exp (-x) - ∑ m ∈ Finset.range n, (-x) ^ m / m.factorial)) x := fun x => by
      simp only [Finset.sum_range_succ']
      have h1 := HasDerivAt.fun_sum (u := Finset.range n) fun m _ =>
        ((hasDerivAt_neg' x).fun_pow (m + 1)).div_const ((m + 1).factorial : ℝ)
      refine (((hasDerivAt_neg' x).exp.fun_sub (h1.add_const ((-x) ^ 0 / (Nat.factorial 0 : ℝ)))).const_mul
        ((-1 : ℝ) ^ (n + 1))).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun y => by simp)
      rw [Finset.sum_congr rfl (g := fun m => -((-x) ^ m / m.factorial)) fun m _ => by
        rw [Nat.factorial_succ]; push_cast; field_simp, Finset.sum_neg_distrib]
      ring
    have := monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact ih x (le_of_lt (by simpa using hx))) self_mem_Ici hy hy
    simpa [Finset.sum_range_succ'] using this

/-- The coefficients of a polynomial of even degree `n` over `exp(-y)`. -/
def coef {F : Type} [Field F] (n m : ℕ) : F := if m < n then (-1) ^ m / m.factorial else 2 / n.factorial

theorem exp_neg_le {n : ℕ} (hn : Even n) {y : ℝ} (hy : -((n + 1 : ℝ) / 2) ≤ y) :
    exp (-y) ≤ ∑ m ∈ Finset.range (n + 1), coef n m * y ^ m := by
  have e : ∑ m ∈ Finset.range (n + 1), coef n m * y ^ m = ∑ m ∈ Finset.range n, (-y) ^ m / m.factorial + y ^ n / n.factorial * 2 := by
    rw [Finset.sum_range_succ, coef, if_neg (lt_irrefl n)]
    refine congrArg₂ _ (Finset.sum_congr rfl fun m hm => ?_) (by ring)
    rw [coef, if_pos (Finset.mem_range.1 hm), neg_pow y]; ring
  rw [e]
  rcases le_total 0 y with h | h
  · have := alternating (n + 1) y h
    rw [hn.add_one.neg_one_pow, Finset.sum_range_succ, hn.neg_pow] at this
    linarith [show 0 ≤ y ^ n / n.factorial by positivity]
  · have := Complex.exp_bound' (x := ((-y : ℝ) : ℂ)) (n := n) (by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith), div_le_iff₀ (by positivity)]; push_cast; linarith)
    rw [Complex.norm_real, Real.norm_eq_abs, hn.pow_abs, hn.neg_pow] at this
    norm_cast at this
    linarith [(abs_le.1 this).2]

theorem gamma_eq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (Integrable f (gammaMeasure a r) ↔ IntegrableOn (fun t => r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t)) * f t) (Ioi 0)) ∧
      ∫ t, f t ∂gammaMeasure a r = ∫ t in Ioi 0, r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t)) * f t := by
  have e : gammaMeasure a r =
      (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t))) := by
    rw [← withDensity_indicator measurableSet_Ioi, gammaMeasure]
    refine withDensity_congr_ae ((Measure.ae_ne volume 0).mono fun t ht => ?_)
    rcases lt_or_gt_of_ne ht with h | h
    · rw [gammaPDF_of_neg h, indicator_of_notMem (by simpa using h.le)]
    · rw [gammaPDF_of_nonneg h.le, indicator_of_mem (by simpa using h)]
  have m : Measurable fun t => ENNReal.ofReal (r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t))) := by fun_prop
  have same : (fun t => (ENNReal.ofReal (r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t)))).toReal • f t) =ᵐ[volume.restrict (Ioi 0)]
      fun t => r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t)) * f t := (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
    have : 0 < t := ht
    have := Gamma_pos_of_pos ha
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
  rw [e, integrable_withDensity_iff_integrable_smul' m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact ⟨integrable_congr same, integral_congr_ae same⟩

/-- Scaling a gamma variable. -/
theorem gamma_scale {a r l : ℝ} (ha : 0 < a) (hr : 0 < r) (hl : 0 < l) (f : ℝ → ℝ) :
    ∫ t, f t ∂gammaMeasure a r = ∫ t, f (l * t) ∂gammaMeasure a (r * l) := by
  rw [(gamma_eq ha hr f).2, (gamma_eq ha (mul_pos hr hl) _).2]
  have := integral_comp_mul_left_Ioi' (fun t => r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t)) * f t) 0 hl
  rw [mul_zero] at this
  rw [← this, smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have : 0 < t := ht
  rw [mul_rpow hl.le this.le, mul_rpow hr.le hl.le, rpow_sub_one hl.ne', mul_assoc r l t]
  field_simp

theorem gamma_moment {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 ≤ c) (i : ℕ) :
    Integrable (fun t => √t ^ i * exp (-(c * t))) (gammaMeasure a r) ∧ ∫ t, √t ^ i * exp (-(c * t)) ∂gammaMeasure a r =
      (r / (r + c)) ^ a * (Gamma (a + i / 2) / Gamma a / √(r + c) ^ i) := by
  have hp : 0 < r + c := by linarith
  have hi : 0 < a + i / 2 := by positivity
  have e : EqOn (fun t => r ^ a / Gamma a * t ^ (a - 1) * exp (-(r * t)) * (√t ^ i * exp (-(c * t))))
      (fun t => r ^ a / Gamma a * (t ^ (a + i / 2 - 1) * exp (-((r + c) * t)))) (Ioi 0) := fun t ht => by
    have : 0 < t := ht
    simp only
    rw [sqrt_eq_rpow, ← rpow_mul_natCast this.le, show a + i / 2 - 1 = a - 1 + 1 / 2 * i by ring, rpow_add this, add_mul, neg_add,
      exp_add]
    ring
  obtain ⟨h1, h2⟩ := gamma_eq ha hr fun t => √t ^ i * exp (-(c * t))
  rw [h1, h2, integrableOn_congr_fun e measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_Ioi hi hp]
  refine ⟨Integrable.const_mul ?_ _, ?_⟩
  · have h3 : -1 < a + i / 2 - 1 := by linarith
    have h4 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) h3 one_pos hp
    simp only [rpow_one, neg_mul] at h4
    exact h4
  · rw [rpow_add (by positivity), one_div, inv_rpow hp.le, inv_rpow hp.le, div_rpow hr.le hp.le, sqrt_eq_rpow,
      ← rpow_mul_natCast hp.le, show 1 / 2 * (i : ℝ) = i / 2 by ring]
    field_simp

theorem keep_eq (K χ : ℝ) : keep K χ = exp (-χ ^ 2 / 4) * (tail (K + χ / 2) / tail K) ^ 2 := by
  rw [keep, above, mul_div_assoc, mul_pow, ← exp_nat_mul, mul_right_comm, ← exp_add]
  congr 2; push_cast; ring

theorem keep_nonneg (K χ : ℝ) : 0 ≤ keep K χ := by rw [keep_eq]; positivity

theorem measurable_keep (K : ℝ) : Measurable (keep K) := by
  have : Measurable tail := Antitone.measurable fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)
  rw [funext (keep_eq K)]; fun_prop

/-- The function `u` lies under a falling exponential of a quadratic. -/
theorem keep_le {K χ r₀ lo a c : ℝ} (hK : 2 ≤ K) (hχ : 0 ≤ χ) (h0 : r₀ = 1 / K - 1 / K ^ 3 + 3 / K ^ 5)
    (hlo : lo = 1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7) (ha : a ≤ K + (1 / K ^ 2 - 3 / K ^ 4) / r₀)
    (hc : c ≤ 1 / 2 - 1 / K ^ 3 / (2 * r₀)) : keep K χ ≤ (r₀ / lo) ^ 2 * (exp (-(a * χ)) * exp (-(c * χ ^ 2))) := by
  have K0 : 0 < K := by linarith
  have l0 : 0 < lo := by
    rw [hlo, show 1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7 = (K ^ 6 - K ^ 4 + 3 * K ^ 2 - 15) / K ^ 7 by field_simp]
    have h2 : 4 ≤ K ^ 2 := by nlinarith
    have h4 : 16 ≤ K ^ 4 := by nlinarith
    exact div_pos (by nlinarith) (by positivity)
  have r0 : 0 < r₀ := by rw [h0]; rw [hlo] at l0; linarith [show 0 ≤ 15 / K ^ 7 by positivity]
  set δ := χ / 2 with hδ
  have d0 : 0 ≤ δ := by positivity
  have x0 : 0 < K + δ := by linarith
  have p1 : 1 / (K + δ) ≤ 1 / K - δ / K ^ 2 + δ ^ 2 / K ^ 3 := by
    rw [← sub_nonneg, show 1 / K - δ / K ^ 2 + δ ^ 2 / K ^ 3 - 1 / (K + δ) = δ ^ 3 / (K ^ 3 * (K + δ)) by field_simp; ring]
    positivity
  have p2 : 1 / K ^ 3 - 3 * δ / K ^ 4 ≤ 1 / (K + δ) ^ 3 := by
    rw [← sub_nonneg, show 1 / (K + δ) ^ 3 - (1 / K ^ 3 - 3 * δ / K ^ 4) =
      δ ^ 2 * (6 * K ^ 2 + 8 * K * δ + 3 * δ ^ 2) / (K ^ 4 * (K + δ) ^ 3) by field_simp; ring]
    positivity
  have p3 : 3 / (K + δ) ^ 5 ≤ 3 / K ^ 5 := by gcongr; linarith
  have p4 : 1 / (K + δ) - 1 / (K + δ) ^ 3 + 3 / (K + δ) ^ 5 ≤
      r₀ * exp ((-(1 / K ^ 2 - 3 / K ^ 4) * δ + δ ^ 2 / K ^ 3) / r₀) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) r0.le)
    rw [mul_add, mul_div_cancel₀ _ r0.ne', mul_one, h0]
    have : 3 * δ / K ^ 4 = 3 / K ^ 4 * δ := by ring
    have : δ / K ^ 2 = 1 / K ^ 2 * δ := by ring
    linarith
  have t1 := (tail_le_three (x := K + δ) (by linarith)).trans (mul_le_mul_of_nonneg_right p4 (phi_pos _).le)
  have t2 : phi K * lo ≤ tail K := hlo ▸ tail_ge hK
  have t3 : tail (K + δ) / tail K ≤ r₀ / lo * exp ((-(1 / K ^ 2 - 3 / K ^ 4) * δ + δ ^ 2 / K ^ 3) / r₀ - K * δ - δ ^ 2 / 2) := by
    refine (div_le_div₀ ((tail_pos _).le.trans t1) t1 (mul_pos (phi_pos K) l0) t2).trans_eq ?_
    generalize (-(1 / K ^ 2 - 3 / K ^ 4) * δ + δ ^ 2 / K ^ 3) / r₀ = z
    rw [phi_eq, phi_eq, show -(K + δ) ^ 2 / 2 = -K ^ 2 / 2 + (-(K * δ) - δ ^ 2 / 2) by ring,
      show z - K * δ - δ ^ 2 / 2 = z + (-(K * δ) - δ ^ 2 / 2) by ring, exp_add, exp_add]
    generalize exp (-K ^ 2 / 2) = u, exp (-(K * δ) - δ ^ 2 / 2) = w, exp z = x, (exp_pos (-K ^ 2 / 2)).ne' = hu
    field_simp
  rw [keep_eq]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (tail_pos _).le (tail_pos _).le) t3 2) (exp_pos _).le).trans ?_
  rw [mul_pow, mul_left_comm, ← exp_nat_mul, ← exp_add, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg _)
  have e : -χ ^ 2 / 4 + (2 : ℕ) * ((-(1 / K ^ 2 - 3 / K ^ 4) * δ + δ ^ 2 / K ^ 3) / r₀ - K * δ - δ ^ 2 / 2) =
      -((K + (1 / K ^ 2 - 3 / K ^ 4) / r₀) * χ) + -((1 / 2 - 1 / K ^ 3 / (2 * r₀)) * χ ^ 2) := by
    rw [hδ]; push_cast; field_simp; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right ha hχ, mul_le_mul_of_nonneg_right hc (sq_nonneg χ)]

/-- The mean of such an exponential, for any rate `r` up to `q² - c`. -/
theorem kept_le {K C a c k r q y : ℝ} {n : ℕ} (hk : 0 < k) (hr : 0 < r) (hC : 0 ≤ C) (ha : 0 ≤ a) (hc : 0 ≤ c) (hq : 0 < q)
    (hrq : r ≤ q ^ 2 - c) (hn : Even n) (hy : y ≤ (n + 1 : ℝ) / 2)
    (h : ∀ χ, 0 ≤ χ → keep K χ ≤ C * (exp (-(a * χ)) * exp (-(c * χ ^ 2)))) :
    ∫ t, keep K √t ∂gammaMeasure k r ≤ C * exp (-y) * ((q ^ 2 - c) / q ^ 2) ^ k *
      ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (j + 1),
        coef n j * (-y) ^ (j - i) * j.choose i * (a / q) ^ i * (Gamma (k + i / 2) / Gamma k) := by
  have hp : 0 < q ^ 2 - c := hr.trans_le hrq
  have hl : 1 ≤ (q ^ 2 - c) / r := (one_le_div hr).2 hrq
  rw [gamma_scale hk hr (one_pos.trans_le hl), mul_div_cancel₀ _ hr.ne']
  have mom := gamma_moment hk hp hc
  simp only [sub_add_cancel, sqrt_sq hq.le] at mom
  have int : ∀ j i : ℕ, Integrable (fun t => C * exp (-y) * (coef n j * (-y) ^ (j - i) * j.choose i * a ^ i) *
      (√t ^ i * exp (-(c * t)))) (gammaMeasure k (q ^ 2 - c)) := fun j i => (mom i).1.const_mul _
  have pos : ∀ᵐ t ∂gammaMeasure k (q ^ 2 - c), 0 ≤ t := by
    rw [gammaMeasure, ae_withDensity_iff (f := gammaPDF _ _) (measurable_gammaPDFReal _ _).ennreal_ofReal]
    exact ae_of_all _ fun t ht => not_lt.1 fun h => ht (gammaPDF_of_neg h)
  refine (integral_mono_of_nonneg (ae_of_all _ fun t => keep_nonneg _ _)
    (integrable_finsetSum (Finset.range (n + 1)) fun j _ => integrable_finsetSum (Finset.range (j + 1)) fun i _ => int j i)
    (pos.mono fun t ht => ?_)).trans_eq ?_
  · have h1 : t ≤ (q ^ 2 - c) / r * t := le_mul_of_one_le_left ht hl
    refine (h _ (sqrt_nonneg _)).trans ?_
    rw [sq_sqrt (ht.trans h1)]
    have h2 := exp_neg_le hn (y := a * √t - y) (by nlinarith [mul_nonneg ha (sqrt_nonneg t)])
    calc _ ≤ C * (exp (-y) * exp (-(a * √t - y)) * exp (-(c * t))) := by
          rw [← exp_add (-y), show -y + -(a * √t - y) = -(a * √t) by ring]
          gcongr
      _ ≤ C * (exp (-y) * (∑ m ∈ Finset.range (n + 1), coef n m * (a * √t - y) ^ m) * exp (-(c * t))) := by gcongr
      _ = _ := by
          simp only [sub_eq_add_neg (a * √t), add_pow, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  · rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => int j i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun i _ => int j i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, (mom i).2, div_pow]; ring

end LowerBounds.Reject.Rests.Num
