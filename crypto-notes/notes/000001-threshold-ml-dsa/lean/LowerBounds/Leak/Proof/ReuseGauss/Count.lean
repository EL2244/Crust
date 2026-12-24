import LowerBounds.Leak.Proof.ReuseGauss.Pair
/-! Least squares with sub-Gaussian noise, the tail where a Gaussian test clips, and the count of accepted pairs. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Leak.Gauss
open Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal

theorem chernoff {α : Type} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ} (hf : Measurable f) {t L B : ℝ} (ht : 0 ≤ t)
    (h : ∫⁻ x, ENNReal.ofReal (exp (t * f x)) ∂μ ≤ ENNReal.ofReal B) :
    μ {x | L ≤ f x} ≤ ENNReal.ofReal (B * exp (-(t * L))) := by
  have hm : Measurable fun x => ENNReal.ofReal (exp (t * f x)) := (measurable_exp.comp (hf.const_mul t)).ennreal_ofReal
  calc μ {x | L ≤ f x} ≤ μ {x | ENNReal.ofReal (exp (t * L)) ≤ ENNReal.ofReal (exp (t * f x))} :=
        measure_mono fun x hx => ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left hx ht))
    _ ≤ ENNReal.ofReal B / ENNReal.ofReal (exp (t * L)) :=
        (meas_ge_le_lintegral_div hm.aemeasurable (by simp [exp_pos]) ENNReal.ofReal_ne_top).trans
          (ENNReal.div_le_div_right h _)
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (exp_pos _), exp_neg, div_eq_mul_inv]

section Squares
variable {ι κ α : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] [MeasurableSpace α] {Q : ℕ}

/-- One linear form of independent sub-Gaussian noise passes 1/2 with a small chance. -/
theorem sum_tail (ν : Fin Q → Measure α) [∀ j, IsProbabilityMeasure (ν j)] (e : Fin Q → α → ι → ℝ)
    (he : ∀ j, Measurable (e j)) {σ v b : ℝ} (hσ : 0 < σ) (hv : 0 < v) (hb : 0 ≤ b)
    (hm : ∀ j θ, ∫⁻ y, ENNReal.ofReal (exp (θ ⬝ᵥ e j y)) ∂ν j ≤ ENNReal.ofReal (b * exp (σ ^ 2 * (θ ⬝ᵥ θ) / 2)))
    (θ : Fin Q → ι → ℝ) (hθ : ∑ j, θ j ⬝ᵥ θ j ≤ v) :
    Measure.pi ν {y | 1 / 2 ≤ ∑ j, θ j ⬝ᵥ e j (y j)} ≤ ENNReal.ofReal (exp (-1 / (8 * σ ^ 2 * v)) * b ^ Q) := by
  set t := 1 / (2 * σ ^ 2 * v) with ht
  have ht0 : 0 < t := by positivity
  have hF (j : Fin Q) : Measurable fun y => ENNReal.ofReal (exp ((t • θ j) ⬝ᵥ e j y)) :=
    (measurable_exp.comp (measurable_dot measurable_const (he j))).ennreal_ofReal
  refine (chernoff _ (Finset.measurable_sum _ fun j _ =>
    measurable_dot measurable_const ((he j).comp (measurable_pi_apply j))) ht0.le
    (B := b ^ Q * exp (σ ^ 2 * t ^ 2 * v / 2)) ?_).trans (le_of_eq ?_)
  · have h1 (y : Fin Q → α) : ENNReal.ofReal (exp (t * ∑ j, θ j ⬝ᵥ e j (y j))) =
        ∏ j, ENNReal.ofReal (exp ((t • θ j) ⬝ᵥ e j (y j))) := by
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, Finset.mul_sum]
      simp only [smul_dotProduct, smul_eq_mul]
    simp only [Function.comp, h1]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun j (y : Fin Q → α) => ENNReal.ofReal (exp ((t • θ j) ⬝ᵥ e j (y j))))
      (iIndepFun_pi fun j => (hF j).aemeasurable) fun j => (hF j).comp (measurable_pi_apply j)]
    refine (Finset.prod_le_prod' fun j _ =>
      ((measurePreserving_eval ν j).lintegral_comp (hF j)).le.trans (hm j _)).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => by positivity, Finset.prod_mul_distrib, ← exp_sum]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
    have h2 : ∑ j, σ ^ 2 * (t * (t * θ j ⬝ᵥ θ j)) / 2 = σ ^ 2 * t ^ 2 * (∑ j, θ j ⬝ᵥ θ j) / 2 := by
      rw [Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2]
    gcongr
  · rw [mul_assoc, ← exp_add, mul_comm]
    congr 3
    rw [ht]
    field_simp
    ring

theorem dot_transpose' (D : Matrix ι κ ℝ) (g : κ → ℝ) (x : ι → ℝ) : g ⬝ᵥ Dᵀ *ᵥ x = (D *ᵥ g) ⬝ᵥ x := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- Least squares, where the bound on the noise may be short of sub-Gaussian by a factor `b` in each attempt. -/
theorem squares (D : Fin Q → Matrix ι κ ℝ) (ν : Fin Q → Measure α) [∀ j, IsProbabilityMeasure (ν j)]
    (e : Fin Q → α → ι → ℝ) (he : ∀ j, Measurable (e j)) (s : κ → ℤ) {σ v b : ℝ} (hσ : 0 < σ) (hv : 0 < v) (hb : 0 ≤ b)
    (hd : (gram D).det ≠ 0) (hG : ∀ i, (gram D)⁻¹ i i ≤ v)
    (hm : ∀ j θ, ∫⁻ y, ENNReal.ofReal (exp (θ ⬝ᵥ e j y)) ∂ν j ≤ ENNReal.ofReal (b * exp (σ ^ 2 * (θ ⬝ᵥ θ) / 2))) :
    Measure.pi ν {y | estimate D (fun j => e j (y j) + D j *ᵥ fun i => (s i : ℝ)) ≠ s} ≤
      ENNReal.ofReal (2 * Fintype.card κ * exp (-1 / (8 * σ ^ 2 * v)) * b ^ Q) := by
  have hu : IsUnit (gram D).det := isUnit_iff_ne_zero.2 hd
  let θ (i : κ) (j : Fin Q) : ι → ℝ := D j *ᵥ (gram D)⁻¹ i
  have hgram (x : κ → ℝ) : ∑ j, (D j)ᵀ *ᵥ D j *ᵥ x = gram D *ᵥ x := by
    simp only [gram, mulVec_mulVec, Matrix.sum_mulVec]
  have hθ (i : κ) : ∑ j, θ i j ⬝ᵥ θ i j ≤ v := by
    have h1 : ∑ j, θ i j ⬝ᵥ θ i j = (gram D)⁻¹ i ⬝ᵥ gram D *ᵥ (gram D)⁻¹ i := by
      rw [← hgram, dotProduct_sum]
      exact Finset.sum_congr rfl fun j _ => (dot_transpose' _ _ _).symm
    have h2 : (gram D)⁻¹ i ⬝ᵥ gram D *ᵥ (gram D)⁻¹ i = (((gram D)⁻¹ * gram D) *ᵥ (gram D)⁻¹ i) i := by
      rw [← mulVec_mulVec]
      rfl
    rw [h1, h2, nonsing_inv_mul _ hu, one_mulVec]
    exact hG i
  have herr (y : Fin Q → α) (i : κ) :
      ((gram D)⁻¹ *ᵥ ∑ j, (D j)ᵀ *ᵥ (e j (y j) + D j *ᵥ fun i => (s i : ℝ))) i = ∑ j, θ i j ⬝ᵥ e j (y j) + s i := by
    simp only [mulVec_add, Finset.sum_add_distrib]
    rw [hgram, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec, Pi.add_apply]
    congr 1
    show (gram D)⁻¹ i ⬝ᵥ _ = _
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ => dot_transpose' _ _ _
  have cover : {y | estimate D (fun j => e j (y j) + D j *ᵥ fun i => (s i : ℝ)) ≠ s} ⊆
      ⋃ i, {y : Fin Q → α | 1 / 2 ≤ ∑ j, θ i j ⬝ᵥ e j (y j)} ∪ {y | 1 / 2 ≤ ∑ j, (-θ i j) ⬝ᵥ e j (y j)} := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    refine Set.mem_iUnion.2 ⟨i, ?_⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, neg_dotProduct, Finset.sum_neg_distrib] at hn
    refine hi ?_
    simp only [estimate, herr]
    exact round_eq_iff.2 ⟨by linarith [hn.2], by linarith [hn.1]⟩
  refine ((measure_mono cover).trans (measure_iUnion_fintype_le _ _)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (2 * (exp (-1 / (8 * σ ^ 2 * v)) * b ^ Q))) fun i _ => ?_).trans
    (le_of_eq ?_)
  · refine (measure_union_le _ _).trans ((add_le_add (sum_tail ν e he hσ hv hb hm _ (hθ i))
      (sum_tail ν e he hσ hv hb hm (fun j => -θ i j) (by simpa using hθ i))).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  · rw [nsmul_eq_mul, Finset.card_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

end Squares

theorem leastSquares_holds : LeastSquares := by
  intro ι κ _ _ _ Q D ν _ s σ v hσ hv hd hG hm
  simpa using squares D ν (fun _ y => y) (fun _ => measurable_id) s hσ hv zero_le_one hd hG (by simpa using hm)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem measurable_mgf {α : Type} [MeasurableSpace α] (θ : ι → ℝ) {f : α → ι → ℝ} (hf : Measurable f) :
    Measurable fun x => ENNReal.ofReal (exp (θ ⬝ᵥ f x)) :=
  (measurable_exp.comp (measurable_dot measurable_const hf)).ennreal_ofReal

theorem normal_mgf (θ : ι → ℝ) : ∫⁻ y, ENNReal.ofReal (exp (θ ⬝ᵥ y)) ∂normal ι = ENNReal.ofReal (exp (θ ⬝ᵥ θ / 2)) := by
  have h := congrArg (· Set.univ) (once_tilt one_pos (-θ))
  simp only [once, Measure.map_apply (measurable_add_const _) MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, div_one, ENNReal.ofReal_one, one_smul,
    measure_univ] at h
  have h2 (y : ι → ℝ) : ENNReal.ofReal (exp (θ ⬝ᵥ y)) = ENNReal.ofReal (exp (θ ⬝ᵥ θ / 2)) * tilt 1 (-θ) y := by
    rw [tilt, ← ENNReal.ofReal_mul (exp_pos _).le, one_mul, rho, rho, ← exp_sub, ← exp_add, ← sub_eq_add_neg, sq_sub,
      dotProduct_comm y θ]
    congr 2
    ring
  simp only [h2]
  rw [lintegral_const_mul _ (measurable_tilt _ _), h, mul_one]

theorem gaussPair_shift {K : Matrix ι ι ℝ} (hK : Contracts K) (m₁ m₂ : ι → ℝ) :
    gaussPair K m₁ m₂ = (nonces K).map fun y => (y.1 + m₁, y.2 + m₂) := by
  obtain ⟨c, -, h, hm⟩ := nonces_density hK
  have hf : Measurable fun z : (ι → ℝ) × (ι → ℝ) => ENNReal.ofReal (c * dens (cov K) (join z)) :=
    (((measurable_dens _).comp measurable_join).const_mul c).ennreal_ofReal
  rw [h, hm (m₁, m₂)]
  refine ((map_shift volume hf (m₁, m₂)).trans (congrArg _ (funext fun z => ?_))).symm
  rw [← join_sub]
  rfl

theorem mgf_fst {K : Matrix ι ι ℝ} (hK : Contracts K) (m₁ m₂ θ : ι → ℝ) :
    ∫⁻ z, ENNReal.ofReal (exp (θ ⬝ᵥ (z.1 - m₁))) ∂gaussPair K m₁ m₂ = ENNReal.ofReal (exp (θ ⬝ᵥ θ / 2)) := by
  rw [gaussPair_shift hK, lintegral_map (measurable_mgf θ (measurable_fst.sub_const _)) (measurable_shift _ _),
    ← normal_mgf, ← nonces_fst hK, Measure.fst, lintegral_map (measurable_mgf θ measurable_id') measurable_fst]
  simp only [add_sub_cancel_right]

theorem mgf_snd {K : Matrix ι ι ℝ} (hK : Contracts K) (m₁ m₂ θ : ι → ℝ) :
    ∫⁻ z, ENNReal.ofReal (exp (θ ⬝ᵥ (z.2 - m₂))) ∂gaussPair K m₁ m₂ = ENNReal.ofReal (exp (θ ⬝ᵥ θ / 2)) := by
  rw [gaussPair_shift hK, lintegral_map (measurable_mgf θ (measurable_snd.sub_const _)) (measurable_shift _ _),
    ← normal_mgf, ← nonces_snd hK, Measure.snd, lintegral_map (measurable_mgf θ measurable_id') measurable_snd]
  simp only [add_sub_cancel_right]

/-- One test clips with a small chance, for a Gaussian response `f` whose mean `m` has `-⟨u, m⟩ ≤ β²`. -/
theorem clip_tail {α : Type} [MeasurableSpace α] (γ : Measure α) {f : α → ι → ℝ} (hf : Measurable f) {m u : ι → ℝ}
    {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (hL : 3 * β ^ 2 / 2 ≤ log M) (hu : u ⬝ᵥ u ≤ β ^ 2) (hm : -(u ⬝ᵥ m) ≤ β ^ 2)
    (h : ∀ θ, ∫⁻ z, ENNReal.ofReal (exp (θ ⬝ᵥ (f z - m))) ∂γ = ENNReal.ofReal (exp (θ ⬝ᵥ θ / 2))) :
    γ {z | f z ∉ unclipped M u} ≤ ENNReal.ofReal (exp (-(log M - 3 * β ^ 2 / 2) ^ 2 / (2 * β ^ 2))) := by
  set L := log M - 3 * β ^ 2 / 2 with hLdef
  have ht : 0 ≤ L / β ^ 2 := div_nonneg (by linarith) (by positivity)
  have cover : {z | f z ∉ unclipped M u} ⊆ {z | L ≤ (-u) ⬝ᵥ (f z - m)} := by
    intro z hz
    have h1 : M * rho (f z - u) < rho (f z) := not_le.1 hz
    have h2 := log_lt_log (mul_pos hM (rho_pos _)) h1
    rw [log_mul hM.ne' (rho_pos _).ne', rho, rho, log_exp, log_exp, sq_sub] at h2
    show L ≤ _
    rw [neg_dotProduct, dotProduct_sub, dotProduct_comm u (f z)]
    linarith
  refine (measure_mono cover).trans ((chernoff γ (measurable_dot measurable_const (hf.sub_const m)) ht
    (B := exp ((L / β ^ 2) ^ 2 * β ^ 2 / 2)) ?_).trans (le_of_eq ?_))
  · have h1 := h ((L / β ^ 2) • -u)
    simp only [smul_dotProduct, smul_eq_mul] at h1
    rw [h1]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    simp only [dotProduct_smul, smul_eq_mul, neg_dotProduct, dotProduct_neg, neg_neg]
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (L / β ^ 2))]
  · rw [← exp_add]
    congr 2
    field_simp
    ring

/-- Given that both tests accept, the first response is Gaussian about `-K u₂`, up to a factor for the tail. -/
theorem accepted_mgf {K : Matrix ι ι ℝ} (hK : Contracts K) {u₁ u₂ : ι → ℝ} {M β : ℝ} (hM : 0 < M) (hβ : 0 < β)
    (hL : 3 * β ^ 2 / 2 ≤ log M) (hε : tail M β < 1) (h₁ : u₁ ⬝ᵥ u₁ ≤ β ^ 2) (h₂ : u₂ ⬝ᵥ u₂ ≤ β ^ 2) :
    IsProbabilityMeasure (twice (nonces K) (gaussTest M u₁) (gaussTest M u₂) u₁ u₂)[|Set.univ] ∧
      ∀ θ, ∫⁻ z, ENNReal.ofReal (exp (θ ⬝ᵥ (z.1 - -(K *ᵥ u₂))))
        ∂(twice (nonces K) (gaussTest M u₁) (gaussTest M u₂) u₁ u₂)[|Set.univ] ≤
        ENNReal.ofReal ((1 - tail M β)⁻¹ * exp (θ ⬝ᵥ θ / 2)) := by
  obtain ⟨hR, hle⟩ := law_holds ι K u₁ u₂ M M hK hM hM
  set μ := twice (nonces K) (gaussTest M u₁) (gaussTest M u₂) u₁ u₂
  set γ := gaussPair K (-(K *ᵥ u₂)) (-(Kᵀ *ᵥ u₁)) with hγ
  set b := ENNReal.ofReal (exp (u₁ ⬝ᵥ K *ᵥ u₂) / (M * M)) with hb
  set R := unclipped M u₁ ×ˢ unclipped M u₂
  have hRm : MeasurableSet R := (measurableSet_unclipped _ _).prod (measurableSet_unclipped _ _)
  have hb0 : b ≠ 0 := by simp [hb, exp_pos, hM]
  have hb1 : b ≠ ∞ := ENNReal.ofReal_ne_top
  have hx := hK.cross h₁ h₂
  have htail : γ Rᶜ ≤ ENNReal.ofReal (tail M β) := by
    have cover : Rᶜ ⊆ {z | z.1 ∉ unclipped M u₁} ∪ {z | z.2 ∉ unclipped M u₂} := fun z hz => not_and_or.1 hz
    refine (measure_mono cover).trans ((measure_union_le _ _).trans ((add_le_add
      (clip_tail γ measurable_fst hM hβ hL h₁ (by simpa using hx) (mgf_fst hK _ _))
      (clip_tail γ measurable_snd hM hβ hL h₂ (by simpa [dot_transpose] using hx) (mgf_snd hK _ _))).trans (le_of_eq ?_)))
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, tail, two_mul (exp _)]
  have hε0 : 0 ≤ tail M β := by unfold tail; positivity
  have hmass : b * ENNReal.ofReal (1 - tail M β) ≤ μ Set.univ := by
    have e1 : μ R = b * γ R := by
      simpa [Measure.restrict_apply MeasurableSet.univ] using congrArg (· Set.univ) hR
    refine le_trans ?_ (e1.ge.trans (measure_mono (Set.subset_univ _)))
    rw [ENNReal.ofReal_sub _ hε0, ENNReal.ofReal_one, ← compl_compl R, prob_compl_eq_one_sub hRm.compl]
    gcongr
  have hpos : ENNReal.ofReal (1 - tail M β) ≠ 0 := by simpa using hε
  refine ⟨cond_isProbabilityMeasure_of_finite (fun h => ?_) (ne_top_of_le_ne_top ?_ (hle Set.univ)), fun θ => ?_⟩
  · rw [h, nonpos_iff_eq_zero, mul_eq_zero] at hmass
    exact hmass.elim hb0 hpos
  · simpa using hb1
  · rw [ProbabilityTheory.cond, Measure.restrict_univ, lintegral_smul_measure, smul_eq_mul]
    refine (mul_le_mul' (ENNReal.inv_le_inv.2 hmass) (lintegral_mono' hle le_rfl)).trans (le_of_eq ?_)
    rw [lintegral_smul_measure, smul_eq_mul, mgf_fst hK, ENNReal.mul_inv (Or.inl hb0) (Or.inl hb1), mul_comm b⁻¹,
      mul_assoc, ← mul_assoc b⁻¹, ENNReal.inv_mul_cancel hb0 hb1, one_mul,
      ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)), ENNReal.ofReal_inv_of_pos (by linarith)]

theorem count_holds : Count := by
  intro ι κ _ _ _ _ Q K C₁ C₂ s M β v D hK ⟨hM, hβ, hL, hε, hu⟩ hv hd hG
  have ha (j : Fin Q) := accepted_mgf hK hM hβ hL hε (hu j).1 (hu j).2
  have := fun j => (ha j).1
  have h := squares D _ (fun j (z : (ι → ℝ) × (ι → ℝ)) => z.1 - D j *ᵥ fun i => (s i : ℝ))
    (fun j => measurable_fst.sub_const _) s one_pos hv (inv_nonneg.2 (sub_nonneg.2 hε.le)) hd hG fun j θ => by
      simpa only [D, neg_mulVec, ← mulVec_mulVec, one_pow, one_mul] using (ha j).2 θ
  simpa only [accepted, sub_add_cancel, one_pow, mul_one, inv_pow, ← div_eq_mul_inv] using h

theorem contracts_smul {χ : ℝ} (h : |χ| < 1) : Contracts (χ • (1 : Matrix ι ι ℝ)) := by
  intro x hx
  have h1 : χ ^ 2 < 1 := by rwa [← sq_abs, sq_lt_one_iff₀ (abs_nonneg _)]
  simp only [smul_mulVec, one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  nlinarith [sq_pos' hx]

theorem countScalar_holds : CountScalar := by
  intro ι κ _ _ _ _ Q χ C₁ C₂ s M β v h0 h1 ⟨hM, hβ, hL, hε, hu⟩ hv hd hG
  have ha (j : Fin Q) := accepted_mgf (contracts_smul (ι := ι) h1) hM hβ hL hε (hu j).1 (hu j).2
  have := fun j => (ha j).1
  have h := squares C₂ _ (fun j (z : (ι → ℝ) × (ι → ℝ)) => -χ⁻¹ • z.1 - C₂ j *ᵥ fun i => (s i : ℝ))
    (fun j => by fun_prop) s (inv_pos.2 (abs_pos.2 h0)) hv
    (inv_nonneg.2 (sub_nonneg.2 hε.le)) hd hG fun j θ => by
      have h2 := (ha j).2 (-χ⁻¹ • θ)
      convert h2 using 5 with z
      · simp only [smul_mulVec, one_mulVec, smul_dotProduct, dotProduct_sub, dotProduct_smul, dotProduct_neg, smul_eq_mul]
        field_simp
      · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, inv_pow, sq_abs]
        field_simp
  have e : -1 / (8 * |χ|⁻¹ ^ 2 * v) = -χ ^ 2 / (8 * v) := by
    rw [inv_pow, sq_abs]
    field_simp
  simpa only [accepted, sub_add_cancel, e, inv_pow (1 - tail M β), ← div_eq_mul_inv] using h

end LowerBounds.Leak.Gauss
