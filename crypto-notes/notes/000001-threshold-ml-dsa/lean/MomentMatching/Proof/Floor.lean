import MomentMatching.Proof.Steps
/-! # The Hermite floor -/

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Polynomial
namespace MomentMatching.Proof

theorem int_poly_R (B : ℝ) (ψ : Rule) (P : ℝ[X]) :
    ∫ u, P.eval u * Rf B (pr ψ.ψ) ψ.ψ u ∂γ1 = (∫ t, P.eval (t + B) * ψ.ψ t ∂γ1) / pr ψ.ψ := by
  have := integral_Rf B (pr ψ.ψ) (fun t => P.eval (t + B) * ψ.ψ t)
  rw [← this]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Rf]
  rw [sub_add_cancel]; ring

theorem integrable_shift_poly (B : ℝ) (ψ : Rule) (P : ℝ[X]) :
    Integrable (fun t => P.eval (t + B) * ψ.ψ t) γ1 := by
  have hP : Integrable (fun t => (P.comp (X + C B)).eval t) γ1 := Hermite.integrable_poly _
  simp only [eval_comp, eval_add, eval_X, eval_C] at hP
  refine hP.mono ((P.continuous.comp (continuous_id.add continuous_const)).measurable.mul
    ψ.meas).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs (ψ.ψ t), abs_of_nonneg (ψ.mem t).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (ψ.mem t).2

theorem int_R_one (B : ℝ) (ψ : Rule) (hp : 0 < pr ψ.ψ) : ∫ u, Rf B (pr ψ.ψ) ψ.ψ u ∂γ1 = 1 := by
  rw [integral_Rf]; exact div_self hp.ne'

theorem moments_R (j : ℕ) (B : ℝ) (ψ : Rule) (hp : 0 < pr ψ.ψ)
    (hR : ∀ k ∈ Finset.Icc 1 (2 * j - 2), Rhat B ψ.ψ k = 0) :
    ∀ n, ∀ P : ℝ[X], P.natDegree ≤ n → n ≤ 2 * j - 2 →
      ∫ u, P.eval u * Rf B (pr ψ.ψ) ψ.ψ u ∂γ1 = ∫ u, P.eval u ∂γ1 := by
  intro n
  induction n with
  | zero =>
    intro P hP _
    rw [natDegree_eq_zero.1 (Nat.le_zero.1 hP) |>.choose_spec.symm]
    simp only [eval_C]
    rw [integral_const_mul, int_R_one B ψ hp]
    simp
  | succ n ih =>
    intro P hP hn
    by_cases hd : P.natDegree ≤ n
    · exact ih P hd (by omega)
    have hd' : P.natDegree = n + 1 := by omega
    set c := P.leadingCoeff
    set P' := P - C c * Hermite.Hp (n + 1)
    have hHn : (C c * Hermite.Hp (n + 1)).natDegree = n + 1 := by
      have hc : c ≠ 0 := by
        intro h0; rw [leadingCoeff_eq_zero] at h0; rw [h0] at hd'; simp at hd'
      rw [natDegree_C_mul hc, Hermite.Hp_natDegree]
    have hP' : P'.natDegree ≤ n := by
      by_cases h0 : P' = 0
      · rw [h0]; simp
      have hP0 : P ≠ 0 := by intro h; rw [h] at hd'; simp at hd'
      have hH0 : C c * Hermite.Hp (n + 1) ≠ 0 := by intro h; rw [h] at hHn; simp at hHn
      have hdeg : P'.degree < P.degree := by
        refine degree_sub_lt_left ?_ hP0 ?_
        · rw [degree_eq_natDegree hP0, degree_eq_natDegree hH0, hd', hHn]
        · rw [leadingCoeff_mul, leadingCoeff_C, (Hermite.Hp_monic _).leadingCoeff, mul_one]
      have := natDegree_lt_natDegree h0 hdeg
      omega
    have hsplit : P = P' + C c * Hermite.Hp (n + 1) := by simp [P']
    have hfact : (0 : ℝ) < √(((n + 1).factorial : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast Nat.factorial_pos _)
    have hHR : ∫ u, (Hermite.Hp (n + 1)).eval u * Rf B (pr ψ.ψ) ψ.ψ u ∂γ1 = 0 := by
      have h1 := hR (n + 1) (Finset.mem_Icc.2 ⟨by omega, hn⟩)
      unfold Rhat at h1
      have e : ∀ u, Rf B (pr ψ.ψ) ψ.ψ u * h (n + 1) u =
          ((Hermite.Hp (n + 1)).eval u * Rf B (pr ψ.ψ) ψ.ψ u) / √(((n + 1).factorial : ℕ) : ℝ) := fun u => by
        simp only [h, Hermite.He_eq_eval]; ring
      simp only [e] at h1
      rw [integral_div] at h1
      exact (div_eq_zero_iff.1 h1).resolve_right hfact.ne'
    have hH : ∫ u, (Hermite.Hp (n + 1)).eval u ∂γ1 = 0 := by
      have h1 := Hermite.herm_ortho (n + 1) 0
      simp only [Nat.add_one_ne_zero, if_false] at h1
      have e : ∀ u, h (n + 1) u * h 0 u = (Hermite.Hp (n + 1)).eval u / √(((n + 1).factorial : ℕ) : ℝ) := fun u => by
        simp only [h, Hermite.He_eq_eval, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one]
        rw [show (Hermite.Hp 0).eval u = 1 by simp [Hermite.Hp]]; ring
      simp only [e] at h1
      rw [integral_div] at h1
      exact (div_eq_zero_iff.1 h1).resolve_right hfact.ne'
    have hIP' := ih P' hP' (by omega)
    have hp0 := hp.ne'
    have eP' := int_poly_R B ψ P'
    have eH := int_poly_R B ψ (Hermite.Hp (n + 1))
    rw [hIP'] at eP'
    rw [hHR] at eH
    rw [int_poly_R, hsplit]
    simp only [eval_add, eval_mul, eval_C]
    rw [show (fun t => (P'.eval (t + B) + c * (Hermite.Hp (n + 1)).eval (t + B)) * ψ.ψ t) =
        fun t => P'.eval (t + B) * ψ.ψ t + c * ((Hermite.Hp (n + 1)).eval (t + B) * ψ.ψ t) from
        funext fun t => by ring, integral_add (integrable_shift_poly B ψ P')
        ((integrable_shift_poly B ψ _).const_mul c), integral_const_mul,
      integral_add (Hermite.integrable_poly _) ((Hermite.integrable_poly _).const_mul c),
      integral_const_mul, hH, mul_zero, add_zero, add_div]
    have e2 : c * (∫ t, (Hermite.Hp (n + 1)).eval (t + B) * ψ.ψ t ∂γ1) / pr ψ.ψ = 0 := by
      rw [mul_div_assoc, ← eH, mul_zero]
    rw [e2, add_zero, ← eP']

theorem int_sq_pos (Q : ℝ[X]) (hQ : Q ≠ 0) : 0 < ∫ z, Q.eval z ^ 2 ∂γ1 := by
  have hint : Integrable (fun z => Q.eval z ^ 2) γ1 := by
    have := Hermite.integrable_poly (Q ^ 2); simpa [eval_pow] using this
  rw [integral_pos_iff_support_of_nonneg (fun z => sq_nonneg _) hint]
  have hs : Function.support (fun z => Q.eval z ^ 2) = (Q.roots.toFinset : Set ℝ)ᶜ := by
    ext z
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff two_ne_zero, Set.mem_compl_iff,
      Finset.mem_coe, Multiset.mem_toFinset, mem_roots hQ, IsRoot.def]
  rw [hs]
  have h0 : γ1 (Q.roots.toFinset : Set ℝ) = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero ((Finset.finite_toSet _).measure_zero volume)
  rw [measure_compl (Finset.finite_toSet _).measurableSet (measure_ne_top _ _), h0, measure_univ]
  simp

theorem floor_holds : Floor := by
  intro j B ψ q hj hB hp hR hq hq0
  have hdeg : (q ^ 2).natDegree ≤ 2 * j - 2 := by
    calc (q ^ 2).natDegree ≤ 2 * q.natDegree := natDegree_pow_le
      _ ≤ 2 * j - 2 := by omega
  have hA : ∫ z, q.eval z ^ 2 ∂γ1 = ∫ u, (q ^ 2).eval u * Rf B (pr ψ.ψ) ψ.ψ u ∂γ1 := by
    rw [moments_R j B ψ hp hR (2 * j - 2) (q ^ 2) hdeg le_rfl]; simp [eval_pow]
  have hqs : q.comp (X + C B) ≠ 0 := by
    intro h
    rcases comp_eq_zero_iff.1 h with h1 | ⟨_, h2⟩
    · exact hq0 h1
    · have := congrArg natDegree h2
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  have hBpos : 0 < ∫ z, q.eval (z + B) ^ 2 ∂γ1 := by
    have := int_sq_pos _ hqs
    simpa [eval_comp] using this
  have hApos : 0 < ∫ z, q.eval z ^ 2 ∂γ1 := int_sq_pos q hq0
  have hle : ∫ z, q.eval z ^ 2 ∂γ1 ≤ (∫ z, q.eval (z + B) ^ 2 ∂γ1) / pr ψ.ψ := by
    rw [hA, int_poly_R]
    refine div_le_div_of_nonneg_right ?_ hp.le
    refine integral_mono (integrable_shift_poly B ψ _) ?_ fun t => ?_
    · have := Hermite.integrable_poly ((q ^ 2).comp (X + C B)); simpa [eval_comp, eval_pow] using this
    · simp only [eval_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (ψ.mem t).2
  refine Real.log_le_log (div_pos hApos hBpos) ?_
  rw [div_le_iff₀ hBpos, one_div, ← div_eq_inv_mul]
  exact hle

theorem int_He_low (j : ℕ) (Q : ℝ[X]) (hQ : Q.natDegree < j) : ∫ z, (Hermite.Hp j).eval z * Q.eval z ∂γ1 = 0 := by
  have key : ∀ k (P : ℝ[X]), ∫ z, (Hermite.Hp k).eval z * P.eval z ∂γ1 = ∫ z, (derivative^[k] P).eval z ∂γ1 := by
    intro k
    induction k with
    | zero => intro P; simp [Hermite.Hp]
    | succ k ih =>
      intro P
      have hs := Hermite.herm_stein k P
      simp only [Hermite.He_eq_eval] at hs
      rw [hs, ih, Function.iterate_succ_apply]
  rw [key, iterate_derivative_eq_zero hQ]
  simp

theorem stein1 (P : ℝ[X]) : ∫ z, (derivative P).eval z ∂γ1 = ∫ z, z * P.eval z ∂γ1 := by
  have hs := Hermite.herm_stein 0 P
  simp only [Hermite.He_eq_eval] at hs
  have e0 : ∀ x : ℝ, (Hermite.Hp 0).eval x = 1 := fun x => by simp [Hermite.Hp]
  have e1 : ∀ x : ℝ, (Hermite.Hp (0 + 1)).eval x = x := fun x => by simp [Hermite.Hp]
  simp only [e0, e1, one_mul] at hs
  exact hs.symm

theorem int_shift_poly (P : ℝ[X]) (B : ℝ) :
    ∫ z, P.eval (z + B) ∂γ1 = ∑ n ∈ Finset.range (P.natDegree + 1), (∫ z, (hasseDeriv n P).eval z ∂γ1) * B ^ n := by
  have e : ∀ z, P.eval (z + B) = ∑ n ∈ Finset.range (P.natDegree + 1), (hasseDeriv n P).eval z * B ^ n := by
    intro z
    rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
    exact Finset.sum_congr rfl fun n _ => by rw [taylor_coeff]
  simp_rw [e]
  rw [integral_finsetSum _ fun n _ => (Hermite.integrable_poly _).mul_const _]
  exact Finset.sum_congr rfl fun n _ => integral_mul_const _ _

theorem floorSlope_holds : FloorSlope := by
  intro j x hj hx
  set H := Hermite.Hp j
  have hroot : IsRoot H (-x) := by
    have := Hermite.herm_parity j x
    rw [hx, mul_zero] at this
    show H.eval (-x) = 0
    rw [← Hermite.He_eq_eval]; exact this
  set q := H /ₘ (X - C (-x))
  have hHq : (X - C (-x)) * q = H := mul_divByMonic_eq_iff_isRoot.2 hroot
  have hH0 : H ≠ 0 := (Hermite.Hp_monic j).ne_zero
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hHq; exact hH0 hHq.symm
  have hqdeg : q.natDegree < j := by
    rw [natDegree_divByMonic _ (monic_X_sub_C _), Hermite.Hp_natDegree, natDegree_X_sub_C]; omega
  set P := q ^ 2
  set a : ℕ → ℝ := fun n => ∫ z, (hasseDeriv n P).eval z ∂γ1
  have ha0 : a 0 = ∫ z, q.eval z ^ 2 ∂γ1 := by simp [a, P, eval_pow]
  have ha0pos : 0 < a 0 := by rw [ha0]; exact int_sq_pos q hq0
  have ha1 : a 1 = -x * a 0 := by
    have h1 : a 1 = ∫ z, z * P.eval z ∂γ1 := by
      show ∫ z, (hasseDeriv 1 P).eval z ∂γ1 = _
      rw [hasseDeriv_one, stein1]
    rw [h1, ha0]
    have e : ∀ z, z * P.eval z = H.eval z * q.eval z - x * q.eval z ^ 2 := fun z => by
      rw [← hHq]; simp [P, eval_pow]; ring
    simp_rw [e]
    have i1 : Integrable (fun z => H.eval z * q.eval z) γ1 := by
      simpa [eval_mul] using Hermite.integrable_poly (H * q)
    have i2 : Integrable (fun z => x * q.eval z ^ 2) γ1 := by
      refine ((Hermite.integrable_poly (q ^ 2)).const_mul x).congr (ae_of_all _ fun z => ?_)
      simp [eval_pow]
    rw [integral_sub i1 i2, int_He_low j q hqdeg, integral_const_mul]
    ring
  set N := P.natDegree + 1
  set K : ℝ := (∑ n ∈ Finset.range (N + 2), |a n|) / a 0
  refine ⟨K, fun B hB0 hB1 ψ hp hR => ?_⟩
  have hfl := floor_holds j B ψ q hj hB0 hp hR hqdeg hq0
  have hf : ∫ z, q.eval (z + B) ^ 2 ∂γ1 = ∑ n ∈ Finset.range N, a n * B ^ n := by
    have := int_shift_poly P B
    rw [show (fun z => q.eval (z + B) ^ 2) = fun z => P.eval (z + B) from funext fun z => by simp [P, eval_pow]]
    exact this
  have hfpos : 0 < ∫ z, q.eval (z + B) ^ 2 ∂γ1 := by
    have hqs : q.comp (X + C B) ≠ 0 := by
      intro hc
      rcases comp_eq_zero_iff.1 hc with h1 | ⟨_, h2⟩
      · exact hq0 h1
      · have := congrArg natDegree h2
        rw [natDegree_X_add_C, natDegree_C] at this
        exact one_ne_zero this
    simpa [eval_comp] using int_sq_pos _ hqs
  have hK : K * a 0 = ∑ n ∈ Finset.range (N + 2), |a n| := by
    simp only [K]; field_simp
  have hzero : ∀ n, N ≤ n → a n = 0 := fun n hn => by
    simp only [a]; rw [hasseDeriv_eq_zero_of_lt_natDegree P n (by omega)]; simp
  have hext : ∑ n ∈ Finset.range (N + 2), a n * B ^ n = ∑ n ∈ Finset.range N, a n * B ^ n := by
    rw [Finset.sum_range_add]
    have : ∑ k ∈ Finset.range 2, a (N + k) * B ^ (N + k) = 0 :=
      Finset.sum_eq_zero fun k _ => by rw [hzero (N + k) (by omega), zero_mul]
    rw [this, add_zero]
  have hS : ∑ n ∈ Finset.range (N + 2), a n * B ^ n =
      ∑ n ∈ Finset.range N, a (n + 2) * B ^ (n + 2) + a 1 * B + a 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_one, zero_add]
  have hA : ∑ n ∈ Finset.range (N + 2), |a n| = ∑ n ∈ Finset.range N, |a (n + 2)| + |a 1| + |a 0| := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hs : ∑ n ∈ Finset.range N, a (n + 2) * B ^ (n + 2) ≤ (∑ n ∈ Finset.range N, |a (n + 2)|) * B ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    calc a (n + 2) * B ^ (n + 2) ≤ |a (n + 2)| * B ^ (n + 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |a (n + 2)| * B ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hB0.le hB1 (by omega)) (abs_nonneg _)
  have hsplit : ∑ n ∈ Finset.range N, a n * B ^ n ≤ a 0 - x * a 0 * B + K * a 0 * B ^ 2 := by
    rw [← hext, hS, hK, hA, ha1]
    have h0 : 0 ≤ (|-x * a 0| + |a 0|) * B ^ 2 := by positivity
    nlinarith [hs, h0]
  have hlogle : Real.log (a 0 / ∫ z, q.eval (z + B) ^ 2 ∂γ1) ≤ Real.log (1 / pr ψ.ψ) := by
    rw [ha0]; exact hfl
  have hy : (∫ z, q.eval (z + B) ^ 2 ∂γ1) / a 0 ≤ 1 - x * B + K * B ^ 2 := by
    rw [div_le_iff₀ ha0pos, hf]; nlinarith [hsplit]
  have hlog2 : Real.log ((∫ z, q.eval (z + B) ^ 2 ∂γ1) / a 0) ≤ -x * B + K * B ^ 2 := by
    refine (Real.log_le_sub_one_of_pos (div_pos hfpos ha0pos)).trans ?_
    linarith
  have hinv : Real.log (a 0 / ∫ z, q.eval (z + B) ^ 2 ∂γ1) = -Real.log ((∫ z, q.eval (z + B) ^ 2 ∂γ1) / a 0) := by
    rw [← Real.log_inv, inv_div]
  rw [hinv] at hlogle
  linarith

end MomentMatching.Proof
