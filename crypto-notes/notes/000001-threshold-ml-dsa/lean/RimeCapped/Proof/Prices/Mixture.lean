import RimeCapped.Proof.Prices.Costs
/-! # A convex function of the exponent under a Gaussian on a coset

One coordinate is written as a mixture of narrow normal values. Each translate is a narrowed density, which Lemma 1 sums. -/
noncomputable section
namespace RimeCapped
open Classical Finset Real Common MeasureTheory ProbabilityTheory Row
open Rime.Lemmas.Renyi
open scoped ENNReal NNReal
variable {ρ : Row} {κ : Choice} {H : ℝ → ℝ} {A : Mat}

theorem pdf_eq_dens (y : ℝ) (w : ℝ≥0) (x : ℝ) : gaussianPDFReal y w x = dens w (x - y) := by
  rw [dens, gaussianPDFReal, div_eq_inv_mul (exp _)]
theorem mixture_tsum {α : Type} [Countable α] {ξ f : α → ℝ} (f0 : ∀ r, 0 ≤ f r) (hH : ConvexOn ℝ Set.univ H) (H0 : ∀ y, 0 ≤ H y)
    {z : ℝ} (z0 : 0 < z) (z1 : z < 1) {C : ℝ≥0∞} (hC : ∀ t, ∑' r, ENNReal.ofReal (dens z (ξ r - t) * f r) ≤ C) :
    ∑' r, ENNReal.ofReal (H (ξ r) * (dens 1 (ξ r) * f r)) ≤ C * ∫⁻ x, .ofReal (H (x / √(1 - z))) ∂gaussianReal 0 1 := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have g0 : 0 < 1 - z := sub_pos.2 z1
  obtain ⟨g, hg⟩ : ∃ g : ℝ≥0, g = 1 - z := ⟨⟨_, g0.le⟩, rfl⟩
  lift z to ℝ≥0 using z0.le
  have m : Measurable H := (continuousOn_univ.1 (hH.continuousOn isOpen_univ)).measurable
  have h := Resp.mixture_bound (Measure.count : Measure α) (ξ := ξ) measurable_from_top measurable_from_top f0 hH H0
    (g := g) (w := z) (NNReal.coe_pos.1 (hg ▸ g0)).ne' (NNReal.coe_pos.1 z0).ne' (hg ▸ sub_add_cancel _ _) 0 (C := C) fun t => by rw [lintegral_count]; simpa only [pdf_eq_dens] using hC t
  rw [lintegral_count, Rime.Lemmas.LiftOpen.gaussianReal_eq_map_std, lintegral_map (by fun_prop) (by fun_prop)] at h
  simp only [hg, Resp.scale_arg g0, zero_mul, Resp.phi, pdf_eq_dens, NNReal.coe_one] at h
  simpa only [sub_zero] using h

variable (I : Places ρ.m)
theorem inner_comm (x y : Centre) : Row.inner I x y = Row.inner I y x := by simp only [Row.inner, mul_comm]
theorem inner_add (x y v : Centre) : Row.inner I (x + y) v = Row.inner I x v + Row.inner I y v := by
  simp only [Row.inner, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, add_div, sum_add_distrib]
  exact add_add_add_comm ..
theorem inner_smul (t : ℝ) (x v : Centre) : Row.inner I (t • x) v = t * Row.inner I x v := by
  simp only [Row.inner, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_assoc, mul_div_assoc]
theorem inner_neg (x v : Centre) : Row.inner I (-x) v = -Row.inner I x v := by
  rw [← neg_one_smul ℝ x, inner_smul, neg_one_mul]
theorem dens_add (v a b : ℝ) : dens v (a + b) = dens v a * exp (-(a * b / v) - b * b / v / 2) := by
  rw [dens, dens, div_mul_eq_mul_div, ← exp_add]
  congr 2
  ring
theorem prod_dens_add {n : ℕ} (v a b : Fin n → ℝ) : ∏ i, dens (v i) (a i + b i) =
    (∏ i, dens (v i) (a i)) * exp (-(∑ i, a i * b i / v i) - (∑ i, b i * b i / v i) / 2) := by
  simp only [dens_add, prod_mul_distrib, ← exp_sum, sum_sub_distrib, sum_neg_distrib, sum_div]
/-- The density at a shifted point. -/
theorem density_add (x y : Centre) : density I (x + y) = density I x * exp (-Row.inner I x y - Row.inner I y y / 2) := by
  have e (a b c d : ℝ) : -a - b / 2 + (-c - d / 2) = -(a + c) - (b + d) / 2 := by ring
  refine (congrArg₂ (· * ·) (prod_dens_add (fun _ => ρ.V1) x.1 y.1) (prod_dens_add (var I) x.2 y.2)).trans ?_
  rw [mul_mul_mul_comm, ← exp_add, e, density, Row.inner, Row.inner]
variable {I}
theorem Fit.inner_nonneg (F : Fit ρ κ) (v : Centre) : 0 ≤ Row.inner I v v :=
  add_nonneg (sum_nonneg fun _ _ => div_nonneg (mul_self_nonneg _) F.variances.1.le)
    (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (F.var_pos I p).le)
theorem Fit.eq_zero (F : Fit ρ κ) {v : Centre} (h : Row.inner I v v = 0) : v = 0 := by
  have n1 (i) (_ : i ∈ univ) : 0 ≤ v.1 i * v.1 i / ρ.V1 := div_nonneg (mul_self_nonneg _) F.variances.1.le
  have n2 (p) (_ : p ∈ univ) : 0 ≤ v.2 p * v.2 p / var I p := div_nonneg (mul_self_nonneg _) (F.var_pos I p).le
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg n1) (sum_nonneg n2)).1 h
  refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
  · exact mul_self_eq_zero.1 ((div_eq_zero_iff.1 ((sum_eq_zero_iff_of_nonneg n1).1 h1 i (mem_univ _))).resolve_right
      F.variances.1.ne')
  · exact mul_self_eq_zero.1 ((div_eq_zero_iff.1 ((sum_eq_zero_iff_of_nonneg n2).1 h2 p (mem_univ _))).resolve_right
      (F.var_pos I p).ne')
theorem density_nonneg (x : Centre) : 0 ≤ density I x := density_eq_bell I x ▸ bell_nonneg _ _

/-- A translate of the narrowed density along a unit vector. -/
theorem narrowed_shift {z : ℝ} (z0 : 0 < z) {v : Centre} (hv : Row.inner I v v = 1) (x : Centre) (t : ℝ) :
    narrowed I z v (x + t • v) =
      dens z (-Row.inner I x v - t) * (density I x * (√(2 * π) * exp (Row.inner I x v ^ 2 / 2))) := by
  have e : Row.inner I x (t • v) = t * Row.inner I x v := by rw [inner_comm, inner_smul, inner_comm]
  have e' : Row.inner I (t • v) (t • v) = t * t := by rw [inner_smul, inner_comm, inner_smul, hv, mul_one]
  rw [narrowed, density_add, inner_add, e, e', inner_smul, hv, dens, sqrt_mul (by positivity) z]
  generalize Row.inner I x v = s
  generalize density I x = D
  have : exp (-(t * s) - t * t / 2) * exp (-(1 / z - 1) * (s + t * 1) ^ 2 / 2) =
      exp (-(-s - t) ^ 2 / (2 * z)) * exp (s ^ 2 / 2) := by
    rw [← exp_add, ← exp_add]; exact congrArg exp (by field_simp; ring)
  have r : √(2 * π) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, mul_assoc, this]
  field_simp
theorem dens_one_mul (s D : ℝ) : dens 1 (-s) * (D * (√(2 * π) * exp (s ^ 2 / 2))) = D := by
  have r : √(2 * π) ≠ 0 := by positivity
  have : exp (-(-s) ^ 2 / (2 * 1)) * exp (s ^ 2 / 2) = 1 := by rw [← exp_add, exp_eq_one_iff]; ring
  rw [dens, mul_one (2 * π), div_mul_eq_mul_div, div_eq_iff r]
  linear_combination D * √(2 * π) * this

/-- **The claim in Rime's Lemma 8.** The sum of H(θ) under the ideal weight on a coset is bounded by the mean of H(Θ). -/
theorem ramp_sum_le (N : Narrowing) (F : Fit ρ κ) (G : Good ρ κ A) (h : Ramp H) (I : Places ρ.m) (c : Challenge) (x : Centre)
    (w : Vec 6 Fq) : ∑' y : Pair, ENNReal.ofReal ((if image A y = w then density I (cast y + ρ.shift c x) else 0) * H (theta I c x y)) ≤
      .ofReal ((1 + κ.narrow) / q ^ 1536 * κ.meanOf ρ.M H (nu I c x)) := by
  obtain ⟨-, ⟨e0, -⟩, ⟨z0, z1⟩, -⟩ := F.smoothing
  have hν : nu I c x ^ 2 = Row.inner I (ρ.shift c x) (ρ.shift c x) := sq_sqrt (F.inner_nonneg _)
  unfold theta
  generalize ρ.shift c x = v at hν ⊢
  have ν0 : 0 ≤ nu I c x := sqrt_nonneg _
  generalize nu I c x = ν at hν ν0 ⊢
  rcases ν0.eq_or_lt with rfl | ν0
  · obtain rfl : v = 0 := F.eq_zero (hν.symm.trans (by norm_num))
    have e (y : Pair) : Row.inner I (cast y) 0 = 0 := by simp [Row.inner]
    have l : -0 - 0 ^ 2 / 2 - log ρ.M ≤ 0 := by simpa using log_nonneg F.orders.1.le
    simp only [e, h.zero _ l, mul_zero, ENNReal.ofReal_zero, tsum_zero, zero_le]
  have hu : Row.inner I (ν⁻¹ • v) (ν⁻¹ • v) = 1 := by
    rw [inner_smul, inner_comm, inner_smul, ← hν]; field_simp
  have cv : ConvexOn ℝ Set.univ fun s => H (ν * s + ν ^ 2 / 2 - log ρ.M) := ⟨convex_univ, fun s _ t _ a b a0 b0 ab => by
    have := h.convex.2 (Set.mem_univ (ν * s + ν ^ 2 / 2 - log ρ.M)) (Set.mem_univ (ν * t + ν ^ 2 / 2 - log ρ.M)) a0 b0 ab
    refine le_of_eq_of_le (congrArg H ?_) this
    simp only [smul_eq_mul]
    linear_combination (log ρ.M - ν ^ 2 / 2) * ab⟩
  have key := mixture_tsum (α := Pair) (ξ := fun y => -Row.inner I (cast y + v) (ν⁻¹ • v))
    (f := fun y => if image A y = w then density I (cast y + v) * (√(2 * π) * exp (Row.inner I (cast y + v) (ν⁻¹ • v) ^ 2 / 2)) else 0)
    (fun y => by
      split_ifs
      exacts [mul_nonneg (density_nonneg _) (mul_nonneg (sqrt_nonneg _) (exp_pos _).le), le_rfl])
    cv (fun _ => h.nonneg _) z0 z1 fun t => by
      refine le_of_eq_of_le (tsum_congr fun y => ?_) (N ρ κ F A G I (ν⁻¹ • v) (-(v + t • ν⁻¹ • v)) w hu)
      split_ifs
      · rw [← narrowed_shift z0 hu, sub_neg_eq_add, add_assoc]
      · rw [mul_zero, ENNReal.ofReal_zero]
  have n0 : 0 ≤ 1 + κ.narrow := add_nonneg zero_le_one (e0.trans F.eps_le_narrow)
  rw [ENNReal.ofReal_mul (div_nonneg n0 qpow_pos.le), h.ofReal_meanOf]
  refine le_of_eq_of_le (tsum_congr fun y => congrArg _ ?_) (key.trans_eq ?_)
  · split_ifs
    · rw [dens_one_mul, mul_comm, inner_comm I _ (ν⁻¹ • v), inner_smul, inner_comm I v, inner_add, ← hν]
      generalize Row.inner I (cast y) v = s, density I (cast y + v) = D
      exact congrArg (fun t => H t * D) (by field_simp; ring)
    · simp only [mul_zero, zero_mul]
  · simp only [Choice.wide, mul_div_assoc]
end RimeCapped
