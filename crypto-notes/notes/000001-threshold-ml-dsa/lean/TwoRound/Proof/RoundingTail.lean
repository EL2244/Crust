import TwoRound.Statement.Link

/-! # Proof that honest sums are small (Hoeffding's inequality for the local roundings)

A rounding error `e - U' = ⌊(â M + U + U')/P⌋ P - â M - U'` is `-φ` or `P - φ` and has mean 0 over `U`, so Hoeffding's lemma bounds its
moment generating function by `exp(t² P²/8)`. The coins `U` of distinct values are independent, so the moments multiply, and
Chernoff's bound at `t = 4τ/(w P²)` gives `exp(-2τ²/(w P²))` for each side. -/

noncomputable section
namespace TwoRound
open Classical Finset Common MeasureTheory ProbabilityTheory

theorem roundErr_eq (P M a u' U : ℕ) (hP : 0 < P) (hU : U < P) :
    roundErr P M a u' U = (if P ≤ (a * M + u') % P + U then (P : ℤ) else 0) - ((a * M + u') % P : ℕ) := by
  unfold roundErr
  have h := Nat.div_add_mod (a * M + u') P
  have hm := Nat.mod_lt (a * M + u') hP
  have e : (a * M + U + u') / P = (a * M + u') / P + ((a * M + u') % P + U) / P := by
    rw [show a * M + U + u' = P * ((a * M + u') / P) + ((a * M + u') % P + U) by omega, Nat.mul_add_div hP]
  have e2 : ((a * M + u') % P + U) / P = if P ≤ (a * M + u') % P + U then 1 else 0 := by
    split_ifs with h'
    · exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · exact Nat.div_eq_of_lt (by omega)
  rw [e, e2]
  split_ifs with h' <;> push_cast <;> nlinarith [h]

theorem roundErr_sum (P M a u' : ℕ) (hP : 0 < P) : ∑ U : Fin P, (roundErr P M a u' U : ℝ) = 0 := by
  set φ := (a * M + u') % P with hφ
  have hφP : φ < P := Nat.mod_lt _ hP
  have e : ∀ U : Fin P, (roundErr P M a u' U : ℝ) = (if P - φ ≤ (U : ℕ) then (P : ℝ) else 0) - φ := by
    intro U
    rw [roundErr_eq P M a u' U hP U.2]
    push_cast
    congr 1
    by_cases h : P - φ ≤ (U : ℕ)
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  simp_rw [e]
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite, sum_const_zero, add_zero, sum_const,
    nsmul_eq_mul]
  have hc : (univ.filter fun U : Fin P => P - φ ≤ (U : ℕ)).card = φ := by
    have : (univ.filter fun U : Fin P => P - φ ≤ (U : ℕ)) = (Ico (P - φ) P).attachFin (fun m hm => (mem_Ico.1 hm).2) := by
      ext U; simp
    rw [this, card_attachFin, Nat.card_Ico]; omega
  rw [hc]; ring

theorem roundErr_mem (P M a u' : ℕ) (hP : 0 < P) (U : Fin P) :
    (roundErr P M a u' U : ℝ) ∈ Set.Icc (-(((a * M + u') % P : ℕ) : ℝ)) (P - ((a * M + u') % P : ℕ)) := by
  have e := roundErr_eq P M a u' U hP U.2
  constructor
  · have : (-(((a * M + u') % P : ℕ) : ℤ)) ≤ roundErr P M a u' U := by rw [e]; split_ifs <;> omega
    exact_mod_cast this
  · have : roundErr P M a u' U ≤ (P : ℤ) - ((a * M + u') % P : ℕ) := by rw [e]; split_ifs <;> omega
    exact_mod_cast this

/-- **Hoeffding's lemma** for one rounding error. -/
theorem mgf_round (P M a u' : ℕ) [NeZero P] (t : ℝ) (ht : 0 < t) :
    (∑ U : Fin P, Real.exp (t * roundErr P M a u' U)) / P ≤ Real.exp (t ^ 2 * P ^ 2 / 8) := by
  have hP := NeZero.pos P
  set μ : Measure (Fin P) := (PMF.uniformOfFintype (Fin P)).toMeasure
  have hμ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  set X : Fin P → ℝ := fun U => (roundErr P M a u' U : ℝ)
  have hX : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-(((a * M + u') % P : ℕ) : ℝ)) (P - ((a * M + u') % P : ℕ)) :=
    ae_of_all _ fun U => roundErr_mem P M a u' hP U
  have hc : μ[X] = 0 := by
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, smul_eq_mul, X]
    rw [← mul_sum, roundErr_sum P M a u' hP, mul_zero]
  have h := ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hX hb hc ht
  have hm : mgf X μ t = (∑ U : Fin P, Real.exp (t * roundErr P M a u' U)) / P := by
    rw [mgf, PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, smul_eq_mul, X]
    rw [← mul_sum, ENNReal.toReal_inv, ENNReal.toReal_natCast]; ring
  rw [← hm]
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ‖(P : ℝ) - ((a * M + u') % P : ℕ) - -(((a * M + u') % P : ℕ) : ℝ)‖₊ = (P : NNReal) := by
    rw [show (P : ℝ) - ((a * M + u') % P : ℕ) - -(((a * M + u') % P : ℕ) : ℝ) = P by ring]
    ext; simp
  rw [this]; push_cast; ring

/-- Hoeffding's lemma for one rounding error, at any `t`. -/
theorem mgf_round' (P M a u' : ℕ) [NeZero P] (t : ℝ) :
    (∑ U : Fin P, Real.exp (t * roundErr P M a u' U)) / P ≤ Real.exp (t ^ 2 * P ^ 2 / 8) := by
  have hP := NeZero.pos P
  set μ : Measure (Fin P) := (PMF.uniformOfFintype (Fin P)).toMeasure
  have hμ : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  set X : Fin P → ℝ := fun U => (roundErr P M a u' U : ℝ)
  have hX : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (-(((a * M + u') % P : ℕ) : ℝ)) (P - ((a * M + u') % P : ℕ)) :=
    ae_of_all _ fun U => roundErr_mem P M a u' hP U
  have hc : μ[X] = 0 := by
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, smul_eq_mul, X]
    rw [← mul_sum, roundErr_sum P M a u' hP, mul_zero]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX hb hc).mgf_le t
  have hm : mgf X μ t = (∑ U : Fin P, Real.exp (t * roundErr P M a u' U)) / P := by
    rw [mgf, PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, smul_eq_mul, X]
    rw [← mul_sum, ENNReal.toReal_inv, ENNReal.toReal_natCast]; ring
  rw [← hm]
  refine h.trans (le_of_eq ?_)
  congr 1
  have : ‖(P : ℝ) - ((a * M + u') % P : ℕ) - -(((a * M + u') % P : ℕ) : ℝ)‖₊ = (P : NNReal) := by
    rw [show (P : ℝ) - ((a * M + u') % P : ℕ) - -(((a * M + u') % P : ℕ) : ℝ) = P by ring]
    ext; simp
  rw [this]; push_cast; ring

/-- Chernoff's bound for the uniform law on a finite set. -/
theorem unif_tail {Ω : Type} [Fintype Ω] [Nonempty Ω] (S : Ω → ℝ) (τ t : ℝ) (ht : 0 ≤ t) :
    ((unif Ω).toOuterMeasure {x | τ < S x}).toReal ≤ Real.exp (-(t * τ)) * ((∑ x, Real.exp (t * S x)) / Fintype.card Ω) := by
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun x _ => by
    unfold Set.indicator; split_ifs <;> simp)]
  rw [mul_div_assoc', mul_sum, sum_div]
  refine sum_le_sum fun x _ => ?_
  unfold Set.indicator
  split_ifs with hx
  · simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    rw [← Real.exp_add, div_eq_mul_inv]
    refine le_mul_of_one_le_left (by positivity) (Real.one_le_exp ?_)
    simp only [Set.mem_ofPred_eq] at hx; nlinarith
  · simp only [ENNReal.toReal_zero]; positivity

theorem sum_exp_prod {n P : ℕ} (f : Fin n → Fin P → ℝ) :
    ∑ U : Fin n → Fin P, Real.exp (∑ k, f k (U k)) = ∏ k, ∑ u, Real.exp (f k u) := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun U _ => Real.exp_sum _ _

theorem exp_opt (τ w P : ℝ) (hw : 0 < w) (hP : 0 < P) :
    Real.exp (-(4 * τ / (w * P ^ 2) * τ)) * Real.exp (w * ((4 * τ / (w * P ^ 2)) ^ 2 * P ^ 2 / 8)) =
      Real.exp (-2 * τ ^ 2 / (w * P ^ 2)) := by
  rw [← Real.exp_add]; congr 1; field_simp; ring

/-- The moment of a signed sum of the rounding errors that a coin picks. -/
theorem moment_round (P M n : ℕ) [NeZero P] (a : Fin n → Fin P) (u' : Fin n → Fin M) (χ : Fin n → Bool) (t s : ℝ)
    (hs : s ^ 2 = 1) :
    (∑ U : Fin n → Fin P, Real.exp (t * (s * ∑ k, if χ k then (roundErr P M (a k) (u' k) (U k) : ℝ) else 0))) /
        (P : ℝ) ^ n ≤ Real.exp ((univ.filter fun k => χ k).card * (t ^ 2 * P ^ 2 / 8)) := by
  have hP : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  simp_rw [mul_sum]
  rw [sum_exp_prod (fun k u => t * (s * if χ k then (roundErr P M (a k) (u' k) u : ℝ) else 0))]
  rw [show (P : ℝ) ^ n = ∏ _k : Fin n, (P : ℝ) by simp, ← prod_div_distrib]
  have hfac : ∀ k, (∑ u : Fin P, Real.exp (t * (s * if χ k then (roundErr P M (a k) (u' k) u : ℝ) else 0))) / P ≤
      if χ k then Real.exp (t ^ 2 * P ^ 2 / 8) else 1 := by
    intro k
    by_cases hk : χ k
    · simp only [hk, if_true]
      have := mgf_round' P M (a k) (u' k) (t * s)
      rw [mul_pow, hs, mul_one] at this
      simpa [mul_assoc] using this
    · simp only [hk, Bool.false_eq_true, if_false, mul_zero, Real.exp_zero, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      rw [div_self hP.ne']
  calc ∏ k, (∑ u : Fin P, Real.exp (t * (s * if χ k then (roundErr P M (a k) (u' k) u : ℝ) else 0))) / P
      ≤ ∏ k, (if χ k then Real.exp (t ^ 2 * P ^ 2 / 8) else 1) :=
        prod_le_prod₀ (fun k _ => by positivity) fun k _ => hfac k
    _ = Real.exp (t ^ 2 * P ^ 2 / 8) ^ (univ.filter fun k => χ k).card := by rw [prod_ite, prod_const_one, mul_one, prod_const]
    _ = _ := by rw [← Real.exp_nat_mul]

theorem roundingTail : RoundingTail := by
  intro P M n _ a u' χ τ hτ
  have hP : (0 : ℝ) < P := by exact_mod_cast NeZero.pos P
  set S : (Fin n → Fin P) → ℝ := fun U => ∑ k, if χ k then (roundErr P M (a k) (u' k) (U k) : ℝ) else 0 with hSdef
  set w := (univ.filter fun k => χ k).card with hw
  rcases Nat.eq_zero_or_pos w with hw0 | hwpos
  · have h0 : (univ.filter fun k => χ k = true) = ∅ := Finset.card_eq_zero.1 hw0
    have hχ : ∀ k, χ k = false := fun k => by
      have := Finset.filter_eq_empty_iff.1 h0 (mem_univ k); simpa using this
    have hS0 : ∀ U, S U = 0 := fun U => by simp [hSdef, hχ]
    have : {U : Fin n → Fin P | τ < |S U|} = ∅ := by
      ext U
      simp only [hS0, abs_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hτ.le
    rw [this]; simp only [measure_empty, ENNReal.toReal_zero]; positivity
  have hw' : (0 : ℝ) < w := by exact_mod_cast hwpos
  have ht : (0 : ℝ) ≤ 4 * τ / (w * (P : ℝ) ^ 2) := by positivity
  have hside : ∀ s : ℝ, s ^ 2 = 1 → ((unif (Fin n → Fin P)).toOuterMeasure {U | τ < s * S U}).toReal ≤
      Real.exp (-2 * τ ^ 2 / (w * (P : ℝ) ^ 2)) := by
    intro s hs
    have h1 := unif_tail (fun U => s * S U) τ _ ht
    have h2 := moment_round P M n a u' χ (4 * τ / (w * (P : ℝ) ^ 2)) s hs
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
    push_cast at h1
    rw [← exp_opt τ w P hw' hP]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hsub : {U : Fin n → Fin P | τ < |S U|} ⊆ {U | τ < 1 * S U} ∪ {U | τ < -1 * S U} := by
    intro U hU
    simp only [Set.mem_ofPred_eq, Set.mem_union, one_mul, neg_one_mul] at hU ⊢
    exact lt_abs.1 hU
  have hne : ∀ A : Set (Fin n → Fin P), (unif (Fin n → Fin P)).toOuterMeasure A ≠ ⊤ := fun A =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (Set.subset_univ A)).trans
      ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le)
  calc ((unif (Fin n → Fin P)).toOuterMeasure {U | τ < |S U|}).toReal
      ≤ ((unif (Fin n → Fin P)).toOuterMeasure ({U | τ < 1 * S U} ∪ {U | τ < -1 * S U})).toReal :=
        ENNReal.toReal_mono (hne _) (measure_mono hsub)
    _ ≤ ((unif (Fin n → Fin P)).toOuterMeasure {U | τ < 1 * S U}).toReal +
        ((unif (Fin n → Fin P)).toOuterMeasure {U | τ < -1 * S U}).toReal := by
        rw [← ENNReal.toReal_add (hne _) (hne _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne _, hne _⟩) (measure_union_le _ _)
    _ ≤ _ := by linarith [hside 1 (by norm_num), hside (-1) (by norm_num)]
end TwoRound
