import Moulin.Model.Reduction
import Moulin.Model.Renyi.Conclusion
/-! # Witnesses for the definitions under the rejection theorem

The log ratio of the test, the variance and the form of a block's nonce, the mass of both processes, and a control: the
conclusion with the factor 1 and the error 0 fails for a test that always passes against a public 1/2, on any source of nonces. No control
runs at the proved constants. -/
open MeasureTheory ProbabilityTheory Matrix Finset Shared.Mldsa
open scoped ENNReal
namespace Moulin.Proof.Renyi
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem sq_add' (x v : ι → ℝ) : sq (x + v) = sq x + 2 * (x ⬝ᵥ v) + sq v := by
  unfold sq dotProduct
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by simp only [Pi.add_apply]; ring

omit [DecidableEq ι] in
/-- What Sst is: the centred density at x + v over the centred density at x. -/
theorem ratio (α : ℝ) (v x : ι → ℝ) : Nd α (x + v) = Real.exp (Sst α v x) * Nd α x := by
  rw [Nd_eq, Nd_eq, mul_left_comm, ← Real.exp_add, sq_add']
  congr 2
  unfold Sst
  by_cases h : α = 0
  · simp [h]
  · field_simp; ring

theorem moment2 {Ω : Type} [Fintype Ω] (L : Law Ω) (i k : ι) :
    ∑ om : ι → Ω, (∏ l, L.w (om l)) * (L.val (om i) * L.val (om k)) = if i = k then 1 else 0 := by
  have mean : ∑ ω, L.w ω * L.val ω = 0 := by
    have := Equiv.sum_comp L.neg (fun ω => L.w ω * L.val ω)
    simp only [L.w_neg, L.val_neg, mul_neg, sum_neg_distrib] at this; linarith
  have e : ∀ om : ι → Ω, (∏ l, L.w (om l)) * (L.val (om i) * L.val (om k)) =
      ∏ l, (L.w (om l) * ((if l = i then L.val (om l) else 1) * (if l = k then L.val (om l) else 1))) := by
    intro om; rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq']; simp
  simp only [e]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ)
    (fun l ω => L.w ω * ((if l = i then L.val ω else 1) * (if l = k then L.val ω else 1)))]
  split_ifs with h
  · subst h
    refine prod_eq_one fun l _ => ?_
    by_cases hl : l = i
    · simp only [hl, if_true]; simpa [pow_two] using L.var
    · simp [hl, L.sum_w]
  · exact prod_eq_zero (mem_univ i) (by simp [h, mean])

/-- Each coordinate of Law.x has second moment ρ², the α that the test passes to Sst. -/
theorem var_x {Ω : Type} [Fintype Ω] (L : Law Ω) (ρ : ℝ) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (a : ι) :
    L.Ex ρ U (fun x => x a ^ 2) = ρ ^ 2 := by
  have row : ∑ i, U a i * U a i = 1 := by
    have hU' : U * Uᵀ = 1 := mul_eq_one_comm.1 hU
    have := Matrix.ext_iff.2 hU' a a
    simpa [mul_apply] using this
  have key : ∀ ε, ∑ om : ι → Ω, (∏ i, L.w (om i)) * (L.x ρ U ε om a) ^ 2 = ρ ^ 2 := by
    intro ε
    have e : ∀ om : ι → Ω, (∏ i, L.w (om i)) * (L.x ρ U ε om a) ^ 2 =
        ρ ^ 2 * ∑ i, ∑ k, U a i * U a k * ((∏ l, L.w (om l)) * (L.val (om i) * L.val (om k))) := by
      intro om
      have hx : L.x ρ U ε om a = ρ * (sgn ε a * ∑ i, U a i * L.val (om i)) := rfl
      rw [hx, mul_pow, mul_pow, pow_two (sgn ε a), sgn_mul_self, one_mul, pow_two (∑ i, _), sum_mul_sum,
        mul_left_comm, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    have f : ∀ i, ∑ om : ι → Ω, ∑ k, U a i * U a k * ((∏ l, L.w (om l)) * (L.val (om i) * L.val (om k))) =
        U a i * U a i := by
      intro i; rw [sum_comm]; simp only [← mul_sum, moment2]; simp
    simp only [e]
    rw [← mul_sum, sum_comm]
    simp only [f, row, mul_one]
  unfold Law.Ex avg
  simp only [key]
  simp
end
/-- At the real distribution and mixing matrix, Law.x is the specification's block times ρ / σ_x. -/
theorem x_is_block (ε : Fin 11264 → Bool) (om : Fin 11264 → Nonce.Om) (a : Fin 11264) :
    Nonce.law.x Nonce.rho Chain.mixer ε om a =
      Nonce.rho / (√11264 * Nonce.σ) * ((Nonce.sg (ε a) * ∑ i, Nonce.Hd a i * Nonce.tv (om i) : ℤ) : ℝ) := by
  have e : Nonce.law.x Nonce.rho Chain.mixer ε om a = Nonce.rho * ((if ε a then 1 else -1) *
      ∑ i, ((√11264 : ℝ)⁻¹ * (Nonce.Hd a i : ℝ)) * ((Nonce.tv (om i) : ℝ) / Nonce.σ)) := rfl
  have s : ((Nonce.sg (ε a) : ℤ) : ℝ) = if ε a then 1 else -1 := by unfold Nonce.sg; split <;> simp
  rw [e, Int.cast_mul, s, Int.cast_sum, mul_sum, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := Nonce.σ_pos
  push_cast
  field_simp
namespace Ad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Ξ : Type} [Fintype Ξ]
variable {Y : Layout ι J} {β : Type} [Fintype β] [DecidableEq β] {A₀ : Type} [MeasurableSpace A₀]
theorem meas_shown (S : Finset ι) (w : ι → ℝ) (s : ℝ) :
    Measurable fun z : ι → ℝ => ((true, mask S (w + s • z)) : Obs ι) := by
  refine measurable_const.prodMk (Measurable.of_eval fun a => ?_)
  unfold mask
  split_ifs
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
  · exact measurable_const

theorem stepM_mass (ρ : ℝ) (A : Acts Y V) (j : J) (a : V) (x : ι → ℝ) (h0 : 0 ≤ A.p j a x) (h1 : A.p j a x ≤ 1) :
    stepM ρ A j a x Set.univ = 1 := by
  unfold stepM
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply (meas_shown _ _ _) MeasurableSet.univ]
  simp only [Set.preimage_univ, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]; simp

theorem law_prob [Countable V] (ρ : ℝ) (A : Acts Y V) (h0 : ∀ j a x, 0 ≤ A.p j a x) (h1 : ∀ j a x, A.p j a x ≤ 1)
    (x : β → ι → ℝ) (μ : Measure A₀) [IsProbabilityMeasure μ] (ch : ∀ t, Hs A₀ ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) :
    ∀ T, IsProbabilityMeasure (Renyi.law μ (fun t => stepK (respond ρ A x) (ch t) (hch t)) T)
  | 0 => ‹IsProbabilityMeasure μ›
  | T + 1 => by
    have := law_prob ρ A h0 h1 x μ ch hch T
    have : IsMarkovKernel (stepK (respond ρ A x) (ch T) (hch T)) := ⟨fun h => ⟨by
      show respond ρ A x (ch T h) Set.univ = 1
      unfold respond
      split
      · simp
      · exact stepM_mass _ _ _ _ _ (h0 _ _ _) (h1 _ _ _)⟩⟩
    exact (inferInstance : IsProbabilityMeasure (Renyi.law μ (fun t => stepK (respond ρ A x) (ch t) (hch t)) T ⊗ₘ
      stepK (respond ρ A x) (ch T) (hch T)))

theorem proc_one [Countable V] (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y V) (h0 : ∀ j a x, 0 ≤ A.p j a x)
    (h1 : ∀ j a x, A.p j a x ≤ 1) (μ : Measure A₀) [IsProbabilityMeasure μ] (ch : ∀ t, Hs A₀ ι t → Move β J V)
    (hch : ∀ t, Measurable (ch t)) (T : ℕ) : proc S ρ A μ ch hch T Set.univ = 1 := by
  unfold proc
  rw [Measure.finset_sum_apply]
  have : ∀ ξ : β → Ξ, (ENNReal.ofReal (∏ B, S.w (ξ B)) •
      Renyi.law μ (fun t => stepK (respond ρ A fun B => S.x (ξ B)) (ch t) (hch t)) T) Set.univ =
      ENNReal.ofReal (∏ B, S.w (ξ B)) := fun ξ => by
    have := law_prob ρ A h0 h1 (fun B => S.x (ξ B)) μ ch hch T
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  simp only [this]
  rw [← ENNReal.ofReal_sum_of_nonneg fun ξ _ => prod_nonneg fun B _ => S.w_nonneg _,
    ← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [S.sum_w]

/-- Under Gate with gb ≤ 1 both processes of ConclM have mass one. -/
theorem both_prob [Countable V] (S : Src Ξ ι) {ρ bb Smax cap gb cb ρ0 : ℝ} (A : Acts Y V)
    (G : Gate ρ bb Smax cap gb cb ρ0 A) (hg : gb ≤ 1) (μ : Measure A₀) [IsProbabilityMeasure μ]
    (ch : ∀ t, Hs A₀ ι t → Move β J V) (hch : ∀ t, Measurable (ch t)) (T : ℕ) :
    proc S ρ A μ ch hch T Set.univ = 1 ∧ proc S ρ A.sim μ ch hch T Set.univ = 1 :=
  ⟨proc_one S ρ A G.nonneg G.le_one μ ch hch T,
    proc_one S ρ A.sim (fun j a _ => (G.g_pos j a).le) (fun j a _ => (G.g_le j a).trans hg) μ ch hch T⟩

/-! Control: the game on stepK is played, and ConclM fails for an unfair test. -/
def ch0 : ∀ t, Hs Unit ι t → Move Unit Unit Unit
  | 0, _ => some ((), (), ())
  | _ + 1, _ => none
theorem hch0 : ∀ t, Measurable (ch0 (ι := ι) t)
  | 0 => measurable_const
  | _ + 1 => measurable_const
def E1 : Set (Hs Unit ι 1) := {h : Hs Unit ι 0 × Obs ι | h.2.1 = true}
theorem hE1 : MeasurableSet (E1 (ι := ι)) :=
  (measurable_fst.comp measurable_snd : Measurable fun h : Hs Unit ι 0 × Obs ι => h.2.1) (measurableSet_singleton true)

theorem proc_pass {Y : Layout ι Unit} (S : Src Ξ ι) (ρ : ℝ) (A : Acts Y Unit) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (hp : ∀ j a x, A.p j a x = c) : proc S ρ A (Measure.dirac ()) ch0 hch0 1 E1 = ENNReal.ofReal c := by
  have one : ∀ x : Unit → ι → ℝ, Renyi.law (A := Unit) (M := fun _ => Obs ι) (Measure.dirac ())
      (fun t => stepK (respond ρ A x) (ch0 t) (hch0 t)) 1 E1 = ENNReal.ofReal c := by
    intro x
    have hk : IsFiniteKernel (stepK (respond ρ A x) (ch0 (ι := ι) 0) (hch0 0)) := stepK_finite _ (fun m => by
      unfold respond; split
      · simp
      · exact (stepM_mass _ _ _ _ _ (hp _ _ _ ▸ h0) (hp _ _ _ ▸ h1)).le) _ _
    have hμ := law_prob ρ A (fun j a y => hp j a y ▸ h0) (fun j a y => hp j a y ▸ h1) x (Measure.dirac ()) ch0 hch0 0
    show (Renyi.law (A := Unit) (M := fun _ => Obs ι) (Measure.dirac ())
      (fun t => stepK (respond ρ A x) (ch0 t) (hch0 t)) 0 ⊗ₘ stepK (respond ρ A x) (ch0 0) (hch0 0)) E1 = _
    rw [Measure.compProd_apply hE1]
    have hs : MeasurableSet {o : Obs ι | o.1 = true} := measurable_fst (measurableSet_singleton true)
    have : ∀ a, stepK (respond ρ A x) (ch0 (ι := ι) 0) (hch0 0) a (Prod.mk a ⁻¹' E1) = ENNReal.ofReal c := fun a => by
      show stepM ρ A () () (x ()) {o | o.1 = true} = _
      unfold stepM
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.map_apply (meas_shown _ _ _) hs,
        Measure.dirac_apply' _ hs]
      simp [hp]
    simp only [this]
    rw [lintegral_const, measure_univ, mul_one]
  unfold proc
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, one, smul_eq_mul]
  rw [← sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun ξ _ => prod_nonneg fun B _ => S.w_nonneg _,
    ← Fintype.piFinset_univ, ← prod_univ_sum]
  simp [S.sum_w]

/-- The conclusion with the factor 1 and the error 0 fails for a test that always passes against a public 1/2. -/
theorem unfair_fails {Y : Layout ι Unit} (S : Src Ξ ι) (ρ : ℝ) :
    ¬ ConclM S ρ (⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ => 1 / 2, fun _ _ _ => 1⟩ : Acts Y Unit) 512 1 1 0 := by
  intro h
  have := h Unit Unit (Measure.dirac ()) ch0 hch0 (fun t hh B j a e => by
    cases t with
    | zero => exact notMem_empty _
    | succ t => exact absurd e (by simp [ch0])) 1 1 (fun _ => (card_le_univ _).trans (by simp)) E1 hE1
  rw [proc_pass S ρ _ 1 zero_le_one le_rfl (fun _ _ _ => rfl),
    proc_pass S ρ _ (1 / 2) (by norm_num) (by norm_num) (fun _ _ _ => rfl)] at this
  simp only [one_pow, mul_one, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, ENNReal.ofReal_zero, mul_zero,
    add_zero] at this
  exact absurd this (not_le.2 (ENNReal.rpow_lt_one (ENNReal.ofReal_lt_one.2 (by norm_num)) (by norm_num)))
end Ad
end Moulin.Proof.Renyi
