import MomentMatching.Proof.Steps
/-! # The coupling of scores -/

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Complex
namespace MomentMatching.Proof

theorem cf1 (c : ℝ) : ∫ x, exp (c * x * I) ∂γ1 = exp (-(c ^ 2 : ℝ) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) c
  rw [charFun_apply_real] at h
  rw [h]
  congr 1
  push_cast
  ring

theorem cfPi {S : Type} [Fintype S] (c : S → ℝ) :
    ∫ x, exp ((∑ s, c s * x s : ℝ) * I) ∂(Measure.pi fun _ : S => γ1) =
      exp (-((∑ s, c s ^ 2 : ℝ)) / 2) := by
  have e1 : ∀ x : S → ℝ, exp ((∑ s, c s * x s : ℝ) * I) = ∏ s, exp (c s * x s * I) := by
    intro x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [e1]
  rw [integral_fintype_prod_eq_prod (f := fun s (x : ℝ) => exp ((c s : ℂ) * (x : ℂ) * I))]
  simp_rw [cf1]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

theorem cfG {S : Type} [Fintype S] (c : S → ℝ) :
    ∫ x, exp ((∑ s, c s * x s : ℝ) * I) ∂(Hermite.γ S) = exp (-((∑ s, c s ^ 2 : ℝ)) / 2) := cfPi c

theorem distEqJ {J : Type} [Fintype J] [DecidableEq J] (μ ν : Measure (J → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ ℓ : J → ℝ, ∫ z, exp ((∑ j, ℓ j * z j : ℝ) * I) ∂μ = ∫ z, exp ((∑ j, ℓ j * z j : ℝ) * I) ∂ν) :
    μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hL : ∀ z : J → ℝ, L z = ∑ j, (L fun k => if j = k then 1 else 0) * z j := by
    intro z
    have := LinearMap.pi_apply_eq_sum_univ (L : (J → ℝ) →ₗ[ℝ] ℝ) z
    simpa [mul_comm] using this
  rw [charFunDual_apply, charFunDual_apply]
  have e : ∀ z : J → ℝ, exp ((L z : ℂ) * I) =
      exp (((∑ j, (L fun k => if j = k then 1 else 0) * z j : ℝ) : ℂ) * I) := fun z => by rw [hL z]
  simp_rw [e]
  exact h _

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Complex
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
noncomputable def muOf (a : κ → ι → ℝ) (Y : ι → ℝ) (i : κ) : ℝ := (∑ k, a i k * Y k) / √(Fintype.card κ : ℝ)

noncomputable def qU (a : κ → ι → ℝ) (ℓ : κ → ℝ) : ℝ :=
  ∑ i, ℓ i ^ 2 - (∑ k, (∑ i, ℓ i * a i k) ^ 2) / Fintype.card κ

noncomputable def cX (a : κ → ι → ℝ) (ℓ : κ → ℝ) (j : κ) (k : ι) : ℝ :=
  ℓ j * a j k - (∑ i, ℓ i * a i k) / Fintype.card κ
noncomputable def cXi (a : κ → ι → ℝ) (ℓ : κ → ℝ) (j : κ) : ℝ := ℓ j * √(1 - ∑ k, a j k ^ 2)

theorem sum_mid (a : κ → ι → ℝ) (ℓ : κ → ℝ) (x : κ → ι → ℝ) :
    ∑ i, ℓ i * ∑ k, a i k * (x i k - (∑ j, x j k) / Fintype.card κ) = ∑ j, ∑ k, cX a ℓ j k * x j k := by
  have h1 : ∑ i, ℓ i * ∑ k, a i k * (x i k - (∑ j, x j k) / Fintype.card κ) =
      ∑ i, ∑ k, ℓ i * a i k * x i k - ∑ i, ∑ k, ℓ i * a i k * ((∑ j, x j k) / Fintype.card κ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ i, ∑ k, ℓ i * a i k * ((∑ j, x j k) / Fintype.card κ) =
      ∑ j, ∑ k, (∑ i, ℓ i * a i k) / Fintype.card κ * x j k := by
    rw [Finset.sum_comm (f := fun (i : κ) (k : ι) => ℓ i * a i k * ((∑ j, x j k) / Fintype.card κ))]
    rw [Finset.sum_comm (f := fun (j : κ) (k : ι) => (∑ i, ℓ i * a i k) / Fintype.card κ * x j k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by simp only [cX]; ring

theorem sum_uOf (a : κ → ι → ℝ) (Y : ι → ℝ) (ℓ : κ → ℝ) (x : κ → ι → ℝ) (ξ : κ → ℝ) :
    ∑ i, ℓ i * uOf a Y x ξ i =
      ∑ i, ℓ i * muOf a Y i + (∑ j, ∑ k, cX a ℓ j k * x j k) + ∑ j, cXi a ℓ j * ξ j := by
  rw [← sum_mid]
  simp only [uOf, muOf, cXi, mul_add, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_sq_sub_const {S : Type} [Fintype S] (c : S → ℝ) (β : ℝ) :
    ∑ j, (c j - β) ^ 2 = ∑ j, c j ^ 2 - 2 * β * ∑ j, c j + Fintype.card S * β ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have : ∑ x, 2 * c x * β = 2 * β * ∑ j, c j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [this]

theorem sq_sum_coeffs (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (ℓ : κ → ℝ) [Nonempty κ] :
    (∑ j, ∑ k, cX a ℓ j k ^ 2) + ∑ j, cXi a ℓ j ^ 2 = qU a ℓ := by
  have hh : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have e1 : ∀ j, cXi a ℓ j ^ 2 = ℓ j ^ 2 - ∑ k, (ℓ j * a j k) ^ 2 := by
    intro j
    simp only [cXi, mul_pow, Real.sq_sqrt (by linarith [ha j] : (0 : ℝ) ≤ 1 - ∑ k, a j k ^ 2)]
    rw [mul_sub, mul_one, ← Finset.mul_sum]
  have e2 : ∑ j, ∑ k, cX a ℓ j k ^ 2 =
      ∑ k, (∑ j, (ℓ j * a j k) ^ 2 - (∑ i, ℓ i * a i k) ^ 2 / Fintype.card κ) := by
    rw [Finset.sum_comm (f := fun (j : κ) (k : ι) => cX a ℓ j k ^ 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [cX]
    rw [sum_sq_sub_const]
    field_simp
    ring
  rw [e2, Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun (k : ι) (j : κ) => (ℓ j * a j k) ^ 2), qU, ← Finset.sum_div]
  ring

theorem cfU (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (Y : ι → ℝ) (ℓ : κ → ℝ) :
    ∫ p, exp ((∑ i, ℓ i * uOf a Y p.1 p.2 i : ℝ) * I) ∂cpl ι κ =
      exp ((∑ i, ℓ i * muOf a Y i : ℝ) * I) * exp (-(qU a ℓ : ℝ) / 2) := by
  simp_rw [sum_uOf]
  have e : ∀ p : (κ → ι → ℝ) × (κ → ℝ),
      exp (((∑ i, ℓ i * muOf a Y i + (∑ j, ∑ k, cX a ℓ j k * p.1 j k) + ∑ j, cXi a ℓ j * p.2 j : ℝ)) * I) =
        exp ((∑ i, ℓ i * muOf a Y i : ℝ) * I) *
          (exp ((∑ j, ∑ k, cX a ℓ j k * p.1 j k : ℝ) * I) * exp ((∑ j, cXi a ℓ j * p.2 j : ℝ) * I)) := by
    intro p
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_const_mul, cpl, integral_prod_mul (f := fun x : κ → ι → ℝ => exp ((∑ j, ∑ k, cX a ℓ j k * x j k : ℝ) * I))
    (g := fun ξ : κ → ℝ => exp ((∑ j, cXi a ℓ j * ξ j : ℝ) * I))]
  have hx : ∫ x, exp ((∑ j, ∑ k, cX a ℓ j k * x j k : ℝ) * I) ∂(Measure.pi fun _ : κ => Hermite.γ ι) =
      exp (-((∑ j, ∑ k, cX a ℓ j k ^ 2 : ℝ)) / 2) := by
    have e' : ∀ x : κ → ι → ℝ, exp ((∑ j, ∑ k, cX a ℓ j k * x j k : ℝ) * I) =
        ∏ j, exp ((∑ k, cX a ℓ j k * x j k : ℝ) * I) := by
      intro x
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.sum_mul]
    simp_rw [e']
    rw [integral_fintype_prod_eq_prod (f := fun j (x : ι → ℝ) => exp ((∑ k, cX a ℓ j k * x k : ℝ) * I))]
    simp_rw [cfG]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [hx, cfG, ← Complex.exp_add]
  congr 2
  rw [← sq_sum_coeffs a ha ℓ]
  push_cast
  ring
def aJ (a : κ → ι → ℝ) (J : Finset κ) : J → ι → ℝ := fun i => a i.1
noncomputable def rhoJ (κ : Type) [Fintype κ] (J : Finset κ) : ℝ := ρr (Fintype.card κ) J.card

noncomputable def wJ (a : κ → ι → ℝ) (J : Finset κ) (q : (J → ι → ℝ) × (J → ℝ)) : J → ℝ :=
  uOf (aJ a J) 0 q.1 q.2

noncomputable def decJ (a : κ → ι → ℝ) (J : Finset κ) (Y : ι → ℝ)
    (q : ((J → ι → ℝ) × (J → ℝ)) × (J → ℝ)) : J → ℝ :=
  fun i => muOf a Y i + rhoJ κ J * wJ a J q.1 i + √(1 - rhoJ κ J ^ 2) * q.2 i

theorem rhoJ_sq (J : Finset κ) : rhoJ κ J ^ 2 = J.card / Fintype.card κ := by
  unfold rhoJ ρr
  rw [Real.sq_sqrt (by positivity)]

theorem rhoJ_sq_le (J : Finset κ) : rhoJ κ J ^ 2 ≤ 1 := by
  rw [rhoJ_sq]
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast Finset.card_le_univ J
theorem rhoJ_nonneg (J : Finset κ) : 0 ≤ rhoJ κ J := Real.sqrt_nonneg _
noncomputable def extJ (J : Finset κ) (ℓ : J → ℝ) : κ → ℝ := fun i => if h : i ∈ J then ℓ ⟨i, h⟩ else 0

theorem sum_extJ (J : Finset κ) (ℓ : J → ℝ) (f : κ → ℝ) : ∑ i, extJ J ℓ i * f i = ∑ j : J, ℓ j * f j := by
  rw [← Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => by simp [extJ, hi])]
  rw [← Finset.sum_coe_sort J]
  exact Finset.sum_congr rfl fun j _ => by simp [extJ, j.2]

theorem sum_extJ_sq (J : Finset κ) (ℓ : J → ℝ) : ∑ i, extJ J ℓ i ^ 2 = ∑ j : J, ℓ j ^ 2 := by
  have := sum_extJ J ℓ (extJ J ℓ)
  simp only [← sq] at this
  rw [this]
  exact Finset.sum_congr rfl fun j _ => by simp [extJ, j.2, sq]

theorem qU_extJ (a : κ → ι → ℝ) (J : Finset κ) (ℓ : J → ℝ) :
    qU a (extJ J ℓ) = ∑ j : J, ℓ j ^ 2 - (∑ k, (∑ j : J, ℓ j * a j k) ^ 2) / Fintype.card κ := by
  unfold qU
  rw [sum_extJ_sq]
  congr 3
  exact funext fun k => by rw [sum_extJ J ℓ (fun i => a i k)]

theorem qU_J (a : κ → ι → ℝ) (J : Finset κ) (c : ℝ) (ℓ : J → ℝ) :
    qU (aJ a J) (fun j => c * ℓ j) =
      c ^ 2 * (∑ j : J, ℓ j ^ 2 - (∑ k, (∑ j : J, ℓ j * a j k) ^ 2) / J.card) := by
  unfold qU aJ
  simp only [Fintype.card_coe]
  have e1 : ∀ k, (∑ j : J, c * ℓ j * a j k) = c * ∑ j : J, ℓ j * a j k := fun k => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e1, mul_pow, ← Finset.mul_sum]
  ring

theorem meas_uOf (a : κ → ι → ℝ) (Y : ι → ℝ) (i : κ) :
    Measurable fun p : (κ → ι → ℝ) × (κ → ℝ) => uOf a Y p.1 p.2 i := by
  unfold uOf; fun_prop

theorem dist1 (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (J : Finset κ) (hJ : J.Nonempty) (Y : ι → ℝ) :
    (cpl ι κ).map (fun p => fun i : J => uOf a Y p.1 p.2 i) = ((cpl ι J).prod (Hermite.γ J)).map (decJ a J Y) := by
  have : Nonempty κ := ⟨hJ.choose⟩
  have : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  have hmL : Measurable fun p : (κ → ι → ℝ) × (κ → ℝ) => fun i : J => uOf a Y p.1 p.2 i :=
    Measurable.of_eval fun i => meas_uOf a Y i
  have hmR : Measurable (decJ a J Y) := by
    refine Measurable.of_eval fun i => ?_
    unfold decJ wJ
    have := meas_uOf (aJ a J) 0 i
    fun_prop
  have : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance
  have : IsProbabilityMeasure (cpl ι J) := by unfold cpl; infer_instance
  have := (Measure.isProbabilityMeasure_map_iff (μ := cpl ι κ) hmL.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := (cpl ι J).prod (Hermite.γ J)) hmR.aemeasurable).2 inferInstance
  refine distEqJ _ _ fun ℓ => ?_
  rw [integral_map hmL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hmR.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have eL : ∀ p : (κ → ι → ℝ) × (κ → ℝ), (∑ j : J, ℓ j * uOf a Y p.1 p.2 j) =
      ∑ i, extJ J ℓ i * uOf a Y p.1 p.2 i := fun p => (sum_extJ J ℓ _).symm
  simp_rw [eL]
  rw [cfU a ha Y (extJ J ℓ), sum_extJ]
  have haJ : ∀ i : J, ∑ k, aJ a J i k ^ 2 ≤ 1 := fun i => ha i.1
  have eR : ∀ q : ((J → ι → ℝ) × (J → ℝ)) × (J → ℝ),
      exp ((∑ j : J, ℓ j * decJ a J Y q j : ℝ) * I) =
        exp ((∑ j : J, ℓ j * muOf a Y j : ℝ) * I) *
          (exp ((∑ j : J, (rhoJ κ J * ℓ j) * wJ a J q.1 j : ℝ) * I) *
            exp ((∑ j : J, (√(1 - rhoJ κ J ^ 2) * ℓ j) * q.2 j : ℝ) * I)) := by
    intro q
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have : ∑ j : J, ℓ j * decJ a J Y q j = ∑ j : J, ℓ j * muOf a Y j +
        (∑ j : J, (rhoJ κ J * ℓ j) * wJ a J q.1 j + ∑ j : J, (√(1 - rhoJ κ J ^ 2) * ℓ j) * q.2 j) := by
      simp only [decJ]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    push_cast
    ring
  simp_rw [eR]
  rw [integral_const_mul, integral_prod_mul (f := fun q : (J → ι → ℝ) × (J → ℝ) =>
      exp ((∑ j : J, (rhoJ κ J * ℓ j) * wJ a J q j : ℝ) * I))
    (g := fun z : J → ℝ => exp ((∑ j : J, (√(1 - rhoJ κ J ^ 2) * ℓ j) * z j : ℝ) * I))]
  unfold wJ
  rw [cfU (aJ a J) haJ 0, cfG]
  have hmu0 : ∀ j : J, muOf (aJ a J) 0 j = 0 := fun j => by simp [muOf]
  simp only [hmu0, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have key : qU a (extJ J ℓ) =
      qU (aJ a J) (fun j => rhoJ κ J * ℓ j) + ∑ j : J, (√(1 - rhoJ κ J ^ 2) * ℓ j) ^ 2 := by
    rw [qU_extJ, qU_J]
    have hr : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
    have hs : √(1 - rhoJ κ J ^ 2) ^ 2 = 1 - rhoJ κ J ^ 2 := Real.sq_sqrt (by linarith [rhoJ_sq_le J])
    have hh : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    simp only [mul_pow, hs, ← Finset.mul_sum]
    rw [rhoJ_sq]
    field_simp
    ring
  congr 1
  rw [← Complex.exp_add, key]
  congr 1
  push_cast
  ring

theorem dist2 (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (J : Finset κ) (hJ : J.Nonempty) :
    ((Hermite.γ ι).prod (cpl ι J)).map (fun yq => fun i : J => muOf a yq.1 i + rhoJ κ J * wJ a J yq.2 i) =
      (Hermite.γ J).map (fun g => fun i => rhoJ κ J * g i) := by
  have : Nonempty κ := ⟨hJ.choose⟩
  have : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  have hmL : Measurable fun yq : (ι → ℝ) × ((J → ι → ℝ) × (J → ℝ)) =>
      fun i : J => muOf a yq.1 i + rhoJ κ J * wJ a J yq.2 i := by
    refine Measurable.of_eval fun i => ?_
    unfold muOf wJ
    have := meas_uOf (aJ a J) 0 i
    fun_prop
  have hmR : Measurable fun g : J → ℝ => fun i => rhoJ κ J * g i := by fun_prop
  have : IsProbabilityMeasure (cpl ι J) := by unfold cpl; infer_instance
  have := (Measure.isProbabilityMeasure_map_iff (μ := (Hermite.γ ι).prod (cpl ι J)) hmL.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := Hermite.γ J) hmR.aemeasurable).2 inferInstance
  refine distEqJ _ _ fun ℓ => ?_
  rw [integral_map hmL.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map hmR.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  set b : ι → ℝ := fun k => ∑ j : J, ℓ j * a j k with hb
  have eL : ∀ yq : (ι → ℝ) × ((J → ι → ℝ) × (J → ℝ)),
      exp ((∑ j : J, ℓ j * (muOf a yq.1 j + rhoJ κ J * wJ a J yq.2 j) : ℝ) * I) =
        exp ((∑ k, (b k / √(Fintype.card κ : ℝ)) * yq.1 k : ℝ) * I) *
          exp ((∑ j : J, (rhoJ κ J * ℓ j) * wJ a J yq.2 j : ℝ) * I) := by
    intro yq
    rw [← Complex.exp_add]
    congr 1
    have e1 : ∑ j : J, ℓ j * muOf a yq.1 j = ∑ k, (b k / √(Fintype.card κ : ℝ)) * yq.1 k := by
      simp only [muOf, hb, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j : J, ℓ j * (muOf a yq.1 j + rhoJ κ J * wJ a J yq.2 j) =
        ∑ j : J, ℓ j * muOf a yq.1 j + ∑ j : J, (rhoJ κ J * ℓ j) * wJ a J yq.2 j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e2, e1]
    push_cast
    ring
  simp_rw [eL]
  rw [integral_prod_mul (f := fun y : ι → ℝ => exp ((∑ k, (b k / √(Fintype.card κ : ℝ)) * y k : ℝ) * I))
    (g := fun q : (J → ι → ℝ) × (J → ℝ) => exp ((∑ j : J, (rhoJ κ J * ℓ j) * wJ a J q j : ℝ) * I))]
  unfold wJ
  have haJ : ∀ i : J, ∑ k, aJ a J i k ^ 2 ≤ 1 := fun i => ha i.1
  rw [cfG, cfU (aJ a J) haJ 0]
  have hmu0 : ∀ j : J, muOf (aJ a J) 0 j = 0 := fun j => by simp [muOf]
  simp only [hmu0, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  have eR : ∀ g : J → ℝ, (∑ j : J, ℓ j * (rhoJ κ J * g j)) = ∑ j : J, (rhoJ κ J * ℓ j) * g j :=
    fun g => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [eR]
  have key : ∑ k, (b k / √(Fintype.card κ : ℝ)) ^ 2 + qU (aJ a J) (fun j => rhoJ κ J * ℓ j) =
      ∑ j : J, (rhoJ κ J * ℓ j) ^ 2 := by
    rw [qU_J]
    have hr : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
    have hh : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
    simp only [div_pow, Real.sq_sqrt hh.le, mul_pow, ← Finset.mul_sum, rhoJ_sq, hb]
    field_simp
    rw [← Finset.sum_div]
    field_simp
    ring
  rw [cfG, ← Complex.exp_add, ← key]
  congr 1
  push_cast
  ring

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem expL1 (S : Type) [Fintype S] (t : ℝ) :
    Integrable (fun x : S → ℝ => Real.exp (t * ∑ s, |x s|)) (Hermite.γ S) := by
  have e : (fun x : S → ℝ => Real.exp (t * ∑ s, |x s|)) = fun x => ∏ s, Real.exp (t * |x s|) := by
    funext x; rw [Finset.mul_sum, Real.exp_sum]
  rw [e]
  exact Integrable.fintype_prod (𝕜 := ℝ) (ι := S) (E := ℝ) (f := fun (_ : S) (g : ℝ) => Real.exp (t * |g|))
    (μ := fun _ : S => γ1) (fun _ => Hermite.integrable_exp_abs t)

theorem expCpl (S : Type) [Fintype S] (t : ℝ) :
    Integrable (fun p : (S → ι → ℝ) × (S → ℝ) => Real.exp (t * (∑ j, ∑ k, |p.1 j k| + ∑ j, |p.2 j|)))
      (cpl ι S) := by
  have e : (fun p : (S → ι → ℝ) × (S → ℝ) => Real.exp (t * (∑ j, ∑ k, |p.1 j k| + ∑ j, |p.2 j|))) =
      fun p => (∏ j, Real.exp (t * ∑ k, |p.1 j k|)) * Real.exp (t * ∑ j, |p.2 j|) := by
    funext p; rw [mul_add, Real.exp_add, Finset.mul_sum, Real.exp_sum]
  rw [e, cpl]
  refine Integrable.mul_prod (μ := Measure.pi fun _ : S => Hermite.γ ι)
    (f := fun x : S → ι → ℝ => ∏ j, Real.exp (t * ∑ k, |x j k|)) ?_ (expL1 S t)
  exact Integrable.fintype_prod (𝕜 := ℝ) (ι := S) (E := ι → ℝ)
    (f := fun (_ : S) (x : ι → ℝ) => Real.exp (t * ∑ k, |x k|)) (μ := fun _ : S => Hermite.γ ι) (fun _ => expL1 ι t)

theorem abs_le_one_of_row (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (i : κ) (k : ι) : |a i k| ≤ 1 := by
  have : a i k ^ 2 ≤ 1 := le_trans (Finset.single_le_sum (fun k _ => sq_nonneg (a i k)) (Finset.mem_univ k)) (ha i)
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem abs_uOf_le (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (Y : ι → ℝ)
    (x : κ → ι → ℝ) (ξ : κ → ℝ) (i : κ) :
    |uOf a Y x ξ i| ≤ |muOf a Y i| + (2 * ∑ j, ∑ k, |x j k| + ∑ j, |ξ j|) := by
  have hh : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hmid : |∑ k, a i k * (x i k - (∑ j, x j k) / Fintype.card κ)| ≤ 2 * ∑ j, ∑ k, |x j k| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    have h1 : |a i k| ≤ 1 := abs_le_one_of_row a ha i k
    have h2 : |x i k| ≤ ∑ j, |x j k| :=
      Finset.single_le_sum (f := fun j => |x j k|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 : |(∑ j, x j k) / Fintype.card κ| ≤ ∑ j, |x j k| := by
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Fintype.card κ)]
      rw [div_le_iff₀ (by linarith)]
      have := Finset.abs_sum_le_sum_abs (fun j => x j k) Finset.univ
      nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (x j k))]
    have h4 : |x i k - (∑ j, x j k) / Fintype.card κ| ≤ 2 * ∑ j, |x j k| :=
      (abs_sub _ _).trans (by linarith)
    calc |a i k| * |x i k - (∑ j, x j k) / Fintype.card κ| ≤ 1 * (2 * ∑ j, |x j k|) :=
          mul_le_mul h1 h4 (abs_nonneg _) zero_le_one
      _ = 2 * ∑ j, |x j k| := one_mul _
  have hxi : |√(1 - ∑ k, a i k ^ 2) * ξ i| ≤ ∑ j, |ξ j| := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hs : √(1 - ∑ k, a i k ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith [Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) => sq_nonneg (a i k))]
    have := Finset.single_le_sum (f := fun j => |ξ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    calc √(1 - ∑ k, a i k ^ 2) * |ξ i| ≤ 1 * |ξ i| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      _ ≤ ∑ j, |ξ j| := by simpa using this
  have e : uOf a Y x ξ i = muOf a Y i + ∑ k, a i k * (x i k - (∑ j, x j k) / Fintype.card κ) +
      √(1 - ∑ k, a i k ^ 2) * ξ i := rfl
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hmid)) hxi |>.trans ?_
  linarith

theorem integrable_prod_uOf (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (Y : ι → ℝ)
    (J : Finset κ) (g : κ → ℝ → ℝ) (K k : ℝ) (hk : 0 ≤ k) (hg : ∀ i u, |g i u| ≤ K * Real.exp (k * |u|))
    (hm : ∀ i, Measurable (g i)) :
    Integrable (fun p : (κ → ι → ℝ) × (κ → ℝ) => ∏ i ∈ J, g i (uOf a Y p.1 p.2 i)) (cpl ι κ) := by
  have hK : 0 ≤ K := le_trans (abs_nonneg _) ((hg (Classical.arbitrary κ) 0).trans (by simp))
  set C : ℝ := K ^ J.card * Real.exp (k * ∑ i ∈ J, |muOf a Y i|)
  have hint := (expCpl (ι := ι) κ (k * J.card * 2)).const_mul C
  refine hint.mono' ?_ (ae_of_all _ fun p => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact Finset.measurable_prod _ fun i _ => (hm i).comp (meas_uOf a Y i)
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    set A := ∑ j, ∑ kk, |p.1 j kk| + ∑ j, |p.2 j|
    have hA : 0 ≤ A := by positivity
    have hb : ∀ i ∈ J, |g i (uOf a Y p.1 p.2 i)| ≤ K * Real.exp (k * (|muOf a Y i| + 2 * A)) := by
      intro i _
      refine (hg i _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK)
      refine mul_le_mul_of_nonneg_left ((abs_uOf_le a ha Y p.1 p.2 i).trans ?_) hk
      have : ∑ j, |p.2 j| ≤ 2 * ∑ j, |p.2 j| := by linarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => abs_nonneg (p.2 j))]
      simp only [A]; linarith
    refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) hb).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
    simp only [C]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    ring

theorem abs_decJ_le (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (J : Finset κ) (hJ : J.Nonempty)
    (Y : ι → ℝ) (q : ((J → ι → ℝ) × (J → ℝ)) × (J → ℝ)) (i : J) :
    |decJ a J Y q i| ≤ |muOf a Y i| + 2 * ((∑ j, ∑ k, |q.1.1 j k| + ∑ j, |q.1.2 j|) + ∑ j, |q.2 j|) := by
  have : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  have haJ : ∀ i : J, ∑ k, aJ a J i k ^ 2 ≤ 1 := fun i => ha i.1
  have hw := abs_uOf_le (aJ a J) haJ 0 q.1.1 q.1.2 i
  have hmu0 : muOf (aJ a J) 0 i = 0 := by simp [muOf]
  rw [hmu0, abs_zero, zero_add] at hw
  have hρ0 := rhoJ_nonneg J
  have hρ1 : rhoJ κ J ≤ 1 := by nlinarith [rhoJ_sq_le J]
  have hs0 := Real.sqrt_nonneg (1 - rhoJ κ J ^ 2)
  have hs1 : √(1 - rhoJ κ J ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; nlinarith [rhoJ_nonneg J]
  have hz : |q.2 i| ≤ ∑ j, |q.2 j| := Finset.single_le_sum (f := fun j => |q.2 j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hx0 : 0 ≤ ∑ j, ∑ k, |q.1.1 j k| := by positivity
  have hy0 : 0 ≤ ∑ j, |q.1.2 j| := by positivity
  have hz0 : 0 ≤ ∑ j, |q.2 j| := by positivity
  simp only [decJ]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hρ0, abs_of_nonneg hs0]
  have h1 : rhoJ κ J * |wJ a J q.1 i| ≤ 2 * ∑ j, ∑ k, |q.1.1 j k| + ∑ j, |q.1.2 j| := by
    have : |wJ a J q.1 i| ≤ 2 * ∑ j, ∑ k, |q.1.1 j k| + ∑ j, |q.1.2 j| := hw
    nlinarith [abs_nonneg (wJ a J q.1 i)]
  have h2 : √(1 - rhoJ κ J ^ 2) * |q.2 i| ≤ ∑ j, |q.2 j| := by nlinarith [abs_nonneg (q.2 i)]
  linarith

theorem integrable_prod_dec (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (J : Finset κ) (hJ : J.Nonempty)
    (Y : ι → ℝ) (g : κ → ℝ → ℝ) (K k : ℝ) (hk : 0 ≤ k) (hg : ∀ i u, |g i u| ≤ K * Real.exp (k * |u|))
    (hm : ∀ i, Measurable (g i)) :
    Integrable (fun q : ((J → ι → ℝ) × (J → ℝ)) × (J → ℝ) => ∏ i : J, g i (decJ a J Y q i))
      ((cpl ι J).prod (Hermite.γ J)) := by
  have : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  have hK : 0 ≤ K := le_trans (abs_nonneg _) ((hg hJ.choose 0).trans (by simp))
  set C : ℝ := K ^ J.card * Real.exp (k * ∑ i : J, |muOf a Y i|)
  set t : ℝ := k * J.card * 2
  have hint := ((expCpl (ι := ι) J t).mul_prod (expL1 J t)).const_mul C
  refine hint.mono' ?_ (ae_of_all _ fun q => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    refine Finset.measurable_prod _ fun i _ => (hm i).comp ?_
    unfold decJ wJ
    have := meas_uOf (aJ a J) 0 i
    fun_prop
  · rw [Real.norm_eq_abs, Finset.abs_prod]
    set A := (∑ j, ∑ kk, |q.1.1 j kk| + ∑ j, |q.1.2 j|) + ∑ j, |q.2 j|
    have hb : ∀ i ∈ (Finset.univ : Finset J), |g i (decJ a J Y q i)| ≤ K * Real.exp (k * (|muOf a Y i| + 2 * A)) := by
      intro i _
      exact (hg i _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (abs_decJ_le a ha J hJ Y q i) hk)) hK)
    refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) hb).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.card_univ, Fintype.card_coe]
    simp only [C, t, A]
    rw [mul_assoc]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Complex
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def uAll (a : κ → ι → ℝ) (q : (ι → ℝ) × ((κ → ι → ℝ) × (κ → ℝ))) : κ → ℝ :=
  uOf a q.1 q.2.1 q.2.2

theorem measurable_uAll (a : κ → ι → ℝ) : Measurable (uAll a) := by
  refine Measurable.of_eval fun i => ?_
  unfold uAll uOf; fun_prop

theorem uOf_split (a : κ → ι → ℝ) (Y : ι → ℝ) (x : κ → ι → ℝ) (ξ : κ → ℝ) (i : κ) :
    uOf a Y x ξ i = muOf a Y i + uOf a 0 x ξ i := by
  simp only [uOf, muOf, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, zero_add]
  ring

theorem dist_uAll (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] :
    ((Hermite.γ ι).prod (cpl ι κ)).map (uAll a) = Hermite.γ κ := by
  have hm := measurable_uAll a
  have : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance
  have := (Measure.isProbabilityMeasure_map_iff (μ := (Hermite.γ ι).prod (cpl ι κ)) hm.aemeasurable).2 inferInstance
  refine distEqJ _ _ fun ℓ => ?_
  rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  set b : ι → ℝ := fun k => (∑ i, ℓ i * a i k) / √(Fintype.card κ : ℝ) with hb
  have e : ∀ q : (ι → ℝ) × ((κ → ι → ℝ) × (κ → ℝ)),
      exp ((∑ j, ℓ j * uAll a q j : ℝ) * I) =
        exp ((∑ k, b k * q.1 k : ℝ) * I) * exp ((∑ j, ℓ j * uOf a 0 q.2.1 q.2.2 j : ℝ) * I) := by
    intro q
    rw [← Complex.exp_add]
    congr 1
    have e1 : ∑ j, ℓ j * uAll a q j = ∑ j, ℓ j * muOf a q.1 j + ∑ j, ℓ j * uOf a 0 q.2.1 q.2.2 j := by
      have hs : ∀ j, uAll a q j = muOf a q.1 j + uOf a 0 q.2.1 q.2.2 j := fun j => uOf_split a _ _ _ j
      simp only [hs, mul_add, Finset.sum_add_distrib]
    have e2 : ∑ j, ℓ j * muOf a q.1 j = ∑ k, b k * q.1 k := by
      simp only [muOf, hb, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e2]; push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (f := fun y : ι → ℝ => exp ((∑ k, b k * y k : ℝ) * I))
    (g := fun p : (κ → ι → ℝ) × (κ → ℝ) => exp ((∑ j, ℓ j * uOf a 0 p.1 p.2 j : ℝ) * I))]
  rw [cfG, cfU a ha 0, cfG]
  have hmu0 : ∀ j, muOf a 0 j = 0 := fun j => by simp [muOf]
  simp only [hmu0, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  rw [← Complex.exp_add]
  congr 1
  have hh : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have key : ∑ k, b k ^ 2 + qU a ℓ = ∑ j, ℓ j ^ 2 := by
    simp only [qU, hb, div_pow, Real.sq_sqrt hh.le, ← Finset.sum_div]
    ring
  rw [← key]; push_cast; ring

theorem marg_holds : Marg := by
  intro ι κ _ _ _ _ a g hne ha hg
  have hm := measurable_uAll a
  have : IsProbabilityMeasure (cpl ι κ) := by unfold cpl; infer_instance
  unfold Fg
  rw [← dist_uAll a ha, lintegral_map hg hm]
  rw [lintegral_prod (fun z => g (uAll a z)) (hg.comp hm).aemeasurable]
  rfl

end MomentMatching.Proof
end
