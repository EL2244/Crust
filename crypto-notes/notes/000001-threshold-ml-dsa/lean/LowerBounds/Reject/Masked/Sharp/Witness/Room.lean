import LowerBounds.Reject.Masked.Sharp.Statement
import LowerBounds.Reject.Masked.Proof.All
import LowerBounds.Reject.Masked.Witness.ThreeBound
/-! # A witness and a control for the bound with smaller losses -/
noncomputable section
namespace LowerBounds.Reject.Masked.Sharp.Witness
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (discount)
open scoped ENNReal NNReal InnerProductSpace

theorem depth_ge : 1 ≤ depth 1 1 := by
  have ht := Final.tail_pos 1
  have hi : IntegrableOn (fun y : ℝ => y ^ (-(1:ℝ))) (Set.Ioi 1) (gaussianReal 0 1) := by
    refine Measure.integrableOn_of_bounded (M := 1) (measure_ne_top _ _) (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : (1:ℝ) < y := hy
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact rpow_le_one_of_one_le_of_nonpos hy'.le (by norm_num)
  have hle : (∫ y in Set.Ioi (1:ℝ), y ^ (-(1:ℝ)) ∂gaussianReal 0 1) ≤ tail 1 := by
    have : (∫ y in Set.Ioi (1:ℝ), y ^ (-(1:ℝ)) ∂gaussianReal 0 1) ≤ ∫ _y in Set.Ioi (1:ℝ), (1:ℝ) ∂gaussianReal 0 1 :=
      setIntegral_mono_on hi (by simp) measurableSet_Ioi fun y hy =>
        rpow_le_one_of_one_le_of_nonpos (le_of_lt hy) (by norm_num)
    simpa [tail] using this
  have hpos : 0 < ∫ y in Set.Ioi (1:ℝ), y ^ (-(1:ℝ)) ∂gaussianReal 0 1 := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hi]
    · have e : (Function.support fun y : ℝ => y ^ (-(1:ℝ))) ∩ Set.Ioi 1 = Set.Ioi 1 := by
        refine Set.inter_eq_right.2 fun y hy => ?_
        have hy' : (1:ℝ) < y := hy
        exact (rpow_pos_of_pos (by linarith) _).ne'
      rw [e]
      exact pos_iff_ne_zero.2 fun h => by simp [tail, Measure.real, h] at ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy' : (1:ℝ) < y := hy
      exact rpow_nonneg (by linarith) _
  unfold depth
  exact one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos hpos ht) ((div_le_one ht).2 hle) (by norm_num)

variable {T M L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {X : Chain T M L ι} {a : Fin M → ℝ}
  {Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)}

theorem first_inner (hX : X.Ok a) (hΞ : X.Shift Ξ) (h : Fin T) : ⟪X.padded (X.first h), Ξ h⟫_ℝ = 1 := by
  have hl : X.level (X.first h) = 0 := (hX.2.2.2.2 _).2 ⟨h, rfl⟩
  have := Chain.shift_inner hX hΞ (J := X.first h) (u := EuclideanSpace.single h 1)
    (by rw [hl, Chain.flat_zero hX]; trivial) (i := h) (by rw [hX.2.2.2.1]; simp)
  simpa [Pi.single_apply] using this

theorem share_facts (hX : X.Ok a) (hΞ : X.Shift Ξ) (hT : 0 < T) :
    0 < X.share Ξ 0 ∧ X.share Ξ 0 ≤ 1 ∧ 0 < value Ξ := by
  let h0 : Fin T := ⟨0, hT⟩
  have hm : X.padded (X.first h0) ∈ X.fresh 0 := by
    rw [Chain.fresh_zero hX]; exact Submodule.subset_span ⟨h0, rfl⟩
  have hne : (X.fresh 0).starProjection (Ξ h0) ≠ 0 := by
    intro h
    have e := first_inner hX hΞ h0
    rw [← (Submodule.starProjection_eq_self_iff).2 hm, Submodule.inner_starProjection_left_eq_right, h] at e
    simp at e
  have hnum : 0 < ∑ h, ‖(X.fresh 0).starProjection (Ξ h)‖ ^ 2 :=
    sum_pos' (fun _ _ => by positivity) ⟨h0, mem_univ _, by have := norm_pos_iff.2 hne; positivity⟩
  have hle : ∑ h, ‖(X.fresh 0).starProjection (Ξ h)‖ ^ 2 ≤ ∑ h, ‖Ξ h‖ ^ 2 :=
    sum_le_sum fun h _ => pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
  have hden : 0 < ∑ h, ‖Ξ h‖ ^ 2 := lt_of_lt_of_le hnum hle
  exact ⟨div_pos hnum hden, (div_le_one hden).2 hle, div_pos hden (by exact_mod_cast hT)⟩

theorem peak_one : X.Peak Ξ 1 := fun c => by
  have h1 : ‖∑ h, c h • (X.fresh 0).starProjection (Ξ h)‖ ≤ ∑ h, ‖(X.fresh 0).starProjection (Ξ h)‖ * |c h| :=
    (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun h _ => by rw [norm_smul, Real.norm_eq_abs, mul_comm]))
  have h2 := sum_mul_sq_le_sq_mul_sq univ (fun h => ‖(X.fresh 0).starProjection (Ξ h)‖) (fun h => |c h|)
  simp only [sq_abs] at h2
  rw [one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- A test that always passes. -/
def always (T : ℕ) (a : Fin M → ℝ) (ρ : ℝ) : Model T 1 100 M Unit :=
  ⟨Measure.dirac (), fun _ => 1, fun _ => 1, fun _ => ρ, a, fun _ _ _ => 1⟩

theorem always_ok (ρ : ℝ) : (always T a ρ).Ok 1 := by
  refine ⟨by unfold always; infer_instance, fun _ _ => measurable_const, measurable_const, fun _ _ _ => le_rfl,
    fun _ => one_pos, one_pos, fun _ => ⟨?_, fun v => ?_⟩⟩
  · simp [always, Matrix.one_apply]
  · simp [always, Matrix.one_apply]

theorem always_pass (ρ : ℝ) : (always T a ρ).pass = 1 := by
  have : IsProbabilityMeasure (always T a ρ).pieces := by unfold Model.pieces; infer_instance
  have : IsProbabilityMeasure (always T a ρ).hidden := by unfold Model.hidden; infer_instance
  have e : ∀ d E y, (always T a ρ).acc d E y = 1 := fun _ _ _ => rfl
  have e' : (always T a ρ).data = Measure.dirac () := rfl
  simp [Model.pass, e, e']

/-- For every chain, all premises but the key-free proof hold at a test that always passes, and the bound is under 1. -/
theorem room (hX : X.Ok a) (hΞ : X.Shift Ξ) (hT : 0 < T) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (ρ ε s : ℝ), let S := always T a ρ
      let τ : ℝ := 1; let K : ℝ := 1; let κ : ℝ := 1; let ς : ℝ := 1; let α : ℝ := 2; let α' : ℝ := 2; let j : ℝ := 1
      let l : ℝ := 1 / 25; let ω : ℝ := 1 / 10; let x₁ : ℝ := 1 / 20; let x₂ : ℝ := 1 / 20
      let b := T * √(value Ξ * S.base τ)
      let late := 1 - X.share Ξ 0
      let ϱ := (s + 1) / (s - 1) * late
      S.Ok τ ∧ S.pass = 1 ∧ 0 < ε ∧ X.Peak Ξ ς ∧ α.HolderConjugate α' ∧ 1 < s ∧ κ * α / 2 ≤ j ∧
      (∀ r, b ^ 2 * τ * S.weight τ r / (100 : ℕ) ≤ l) ∧ (∀ r, 2 * j * τ * S.weight τ r < (100 : ℕ)) ∧
      2 * α' * l < 1 ∧ ϱ < 1 ∧ 1 / √(1 - α' * l) + 1 / √(1 - 2 * α' * l) - 1 ≤ exp (α' * ω) ∧
      √(1 / tail K) * √(2 * T * ε / lam) ≤ x₁ ∧
      2 * √(ε * exp κ) * exp ((s - 1) * b ^ 2 / 4) *
        √(both K ϱ * ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)) ≤ x₂ ∧
      κ ≤ depth K κ * b * (discount (100 : ℕ) (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) *
        discount (100 : ℕ) (j * τ) (S.weight τ) ^ (late / 2)) ∧
      x₁ + x₂ < 1 ∧ exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂)) < 1 := by
  obtain ⟨h0, h1, hv⟩ := share_facts hX hΞ hT
  have hT' : (0:ℝ) < T := by exact_mod_cast hT
  set ρ := √(4 / (T ^ 2 * value Ξ * 100)) with hρ
  have hρ2 : ρ ^ 2 = 4 / (T ^ 2 * value Ξ * 100) := sq_sqrt (by positivity)
  have hbase : (always T a ρ).base 1 = 4 / (T ^ 2 * value Ξ) := by
    simp only [Model.base, always, Fin.sum_univ_one, hρ2]; push_cast; field_simp
  have hw : ∀ r, (always T a ρ).weight 1 r = 1 := fun r => by
    have e : (always T a ρ).spread r = ρ := rfl
    have e' : (always T a ρ).width r = 1 := rfl
    rw [Model.weight, hbase, e, e', hρ2]; push_cast; field_simp
  have hb : T * √(value Ξ * (always T a ρ).base 1) = 2 := by
    rw [hbase, show value Ξ * (4 / (T ^ 2 * value Ξ)) = (2 / T) ^ 2 by field_simp; ring, sqrt_sq (by positivity)]
    field_simp
  set s := 3 / X.share Ξ 0 with hs
  have hs1 : 1 < s := by rw [hs, lt_div_iff₀ h0]; linarith
  set A := √(1 / tail 1) * √(2 * T / lam) with hA
  set B := 2 * √(exp 1) * exp ((s - 1) * 2 ^ 2 / 4) * √(both 1 ((s + 1) / (s - 1) * (1 - X.share Ξ 0)) *
    ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set δ := 1 / (20 * (A + B + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hAδ : A * δ ≤ 1 / 20 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hBδ : B * δ ≤ 1 / 20 := by
    rw [hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hd : discount ((100 : ℕ) : ℝ) 1 ((always T a ρ).weight 1) = 49 / 50 := by
    simp only [discount, hw, Fin.prod_univ_one, rpow_one]; norm_num
  refine ⟨ρ, δ ^ 2, s, always_ok ρ, always_pass ρ, by positivity, peak_one, Real.HolderConjugate.two_two, hs1, by norm_num,
    fun r => ?_, fun r => ?_, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [hb, hw]; norm_num
  · rw [hw]; norm_num
  · rw [div_mul_eq_mul_div, div_lt_one (by linarith)]
    have : s * X.share Ξ 0 = 3 := by rw [hs]; field_simp
    nlinarith
  · have a1 : (9 / 10 : ℝ) ≤ √(1 - 2 * (1 / 25)) := le_sqrt_of_sq_le (by norm_num)
    have a2 : (91 / 100 : ℝ) ≤ √(1 - 2 * 2 * (1 / 25)) := le_sqrt_of_sq_le (by norm_num)
    have a0 : (95 / 100 : ℝ) ≤ √(1 - 2 * (1 / 25)) := le_sqrt_of_sq_le (by norm_num)
    have b1 := one_div_le_one_div_of_le (by norm_num) a0
    have b2 := one_div_le_one_div_of_le (by norm_num) a2
    have := add_one_le_exp (2 * (1 / 10) : ℝ)
    norm_num at b1 b2 this ⊢
    linarith
  · have : √(2 * T * δ ^ 2 / lam) = √(2 * T / lam) * δ := by
      rw [show 2 * T * δ ^ 2 / lam = 2 * T / lam * δ ^ 2 by ring, sqrt_mul (by positivity), sqrt_sq hδ0.le]
    rw [this, ← mul_assoc]; exact hAδ
  · have : √(δ ^ 2 * exp 1) = √(exp 1) * δ := by rw [mul_comm, sqrt_mul (by positivity), sqrt_sq hδ0.le]
    rw [this, hb]
    refine le_trans (le_of_eq ?_) hBδ
    rw [hB]; ring
  · simp only [mul_one, hd, hb]
    rw [← rpow_add (by norm_num), show (1 - (1 - X.share Ξ 0)) / 2 + (1 - X.share Ξ 0) / 2 = (1 / 2 : ℝ) by ring]
    have : (49 / 50 : ℝ) ^ (1:ℝ) ≤ (49 / 50 : ℝ) ^ (1 / 2 : ℝ) :=
      rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [rpow_one] at this
    nlinarith [depth_ge]
  · rw [div_lt_one (by norm_num), show -(1:ℝ) + 1 / 10 = -(9 / 10) by norm_num, exp_neg]
    have := add_one_le_exp (9 / 10 : ℝ)
    rw [inv_lt_comm₀ (exp_pos _) (by norm_num)]
    norm_num at this ⊢; linarith

/-- One signer, two levels. -/
def X2 : Chain 1 1 1 (Fin 2) := ⟨fun _ => {0}, fun _ _ => 1, fun _ _ => 0, id, fun _ => 0, fun _ => 1⟩

theorem X2_ok : X2.Ok fun _ => 1 := by
  refine ⟨fun J => ?_, fun i j _ => Subsingleton.elim i j, fun _ _ _ _ _ _ => rfl, fun h => ?_, fun J => ?_⟩
  · simp [X2, dotProduct]
  · rw [Subsingleton.elim h 0]; rfl
  · simp [X2, eq_comm]

theorem X2_gap : X2.Gap 1 := fun c => by
  simp [norm_smul, mul_pow]

/-- The premises of `Sharp.LowerBound` leave only idle cases: no pass, no later level, or a bound of 1 or more. -/
def Void : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (τ ε K κ lam ς α α' s j l ω x₁ x₂ : ℝ),
    S.Ok τ → X.Ok S.key → (∀ J, 0 < X.pad J) → X.Shift Ξ → 0 < ε → KeyFree S X.miss X.lack ε →
    0 < K → 0 < κ → 0 < lam → X.Gap lam → X.Peak Ξ ς → ς ≤ 1 → α.HolderConjugate α' → 1 < s →
    let b := T * √(value Ξ * S.base τ)
    let late := 1 - X.share Ξ 0
    let ϱ := (s + 1) / (s - 1) * late
    1 ≤ j → κ * α / 2 ≤ j → (∀ r, b ^ 2 * τ * S.weight τ r / n ≤ l) → (∀ r, 2 * j * τ * S.weight τ r < n) →
    2 * α' * l < 1 → ϱ < 1 → 1 / √(1 - α' * l) + 1 / √(1 - 2 * α' * l) - 1 ≤ exp (α' * ω) →
    √(1 / tail K) * √(2 * T * ε / lam) ≤ x₁ →
    2 * √(ε * exp κ) * exp ((s - 1) * b ^ 2 / 4) *
      √(both K ϱ * ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)) ≤ x₂ →
    κ ≤ depth K κ * b * (discount n (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) * discount n (j * τ) (S.weight τ) ^ (late / 2)) →
    x₁ + x₂ < 1 → S.pass = 0 ∨ late = 0 ∨ 1 ≤ exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂))

/-- The claim `Sharp.LowerBound` without the key-free proof. -/
def NoKey : Prop :=
  ∀ (T R n M L : ℕ) (D ι : Type) [MeasurableSpace D] [Fintype ι] [DecidableEq ι] (S : Model T R n M D) (X : Chain T M L ι)
    (Ξ : Fin T → EuclideanSpace ℝ (Fin M ⊕ ι)) (τ ε K κ lam ς α α' s j l ω x₁ x₂ : ℝ),
    S.Ok τ → X.Ok S.key → (∀ J, 0 < X.pad J) → X.Shift Ξ → 0 < ε →
    0 < K → 0 < κ → 0 < lam → X.Gap lam → X.Peak Ξ ς → ς ≤ 1 → α.HolderConjugate α' → 1 < s →
    let b := T * √(value Ξ * S.base τ)
    let late := 1 - X.share Ξ 0
    let ϱ := (s + 1) / (s - 1) * late
    1 ≤ j → κ * α / 2 ≤ j → (∀ r, b ^ 2 * τ * S.weight τ r / n ≤ l) → (∀ r, 2 * j * τ * S.weight τ r < n) →
    2 * α' * l < 1 → ϱ < 1 → 1 / √(1 - α' * l) + 1 / √(1 - 2 * α' * l) - 1 ≤ exp (α' * ω) →
    √(1 / tail K) * √(2 * T * ε / lam) ≤ x₁ →
    2 * √(ε * exp κ) * exp ((s - 1) * b ^ 2 / 4) *
      √(both K ϱ * ∑ r with r ≠ 0 ∧ X.share Ξ r ≠ 0, ∑ J with X.level J ≤ r, (1 + 1 / X.pad J)) ≤ x₂ →
    κ ≤ depth K κ * b * (discount n (j * τ * ς) (S.weight τ) ^ ((1 - late) / 2) * discount n (j * τ) (S.weight τ) ^ (late / 2)) →
    x₁ + x₂ < 1 → S.pass ≤ ENNReal.ofReal (exp (-κ + ω) / ((1 - x₁) * (1 - x₁ - x₂)))

/-- **Control: the proof must be key-free.** Without this premise the claim is false. -/
theorem control_shown : ¬ NoKey := fun h => by
  obtain ⟨Ξ, hΞ, -⟩ := shiftExists_holds 1 1 1 (Fin 2) X2 _ X2_ok (Or.inl fun _ => one_pos)
  obtain ⟨ρ, ε, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    room X2_ok hΞ one_pos one_pos
  have := h 1 1 100 1 1 Unit (Fin 2) (always 1 (fun _ => 1) ρ) X2 Ξ 1 ε 1 1 1 1 2 2 s 1 (1 / 25) (1 / 10) (1 / 20) (1 / 20)
    h1 X2_ok (fun _ => one_pos) hΞ h3 one_pos one_pos one_pos X2_gap h4 le_rfl h5 h6 le_rfl h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  rw [h2] at this
  exact absurd (this.trans_lt (ENNReal.ofReal_lt_one.2 h17)) (lt_irrefl _)

open LowerBounds.Reject.Masked.Witness LowerBounds.Reject.Masked.Witness.Three in
/-- **Witness.** Some case meets all premises with a positive chance of a pass, a later level of positive share and a bound
under 1. The proof takes 2 of 3. -/
theorem witness_three : ¬ Void := fun h => by
  have hX : (three unit 1).Ok fun _ => 1 := ok zero_le_one unit_self fun J => by simp [unit]
  have hΞ : (three unit 1).Shift (threeShift unit 1 0) := shift zero_le_one unit_self unit_ne (by norm_num) (by norm_num)
  have hg : (three unit 1).Gap 1 := fun c => by
    rw [norm_comb]; simp only [norm_first, one_mul, ← sum_mul]; linarith
  obtain ⟨ρ, ε, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ :=
    room hX hΞ two_pos one_pos
  obtain ⟨acc, k1, hk, hp⟩ := witness_cut 2 1 100 3 Unit (Fin 3) (always 2 (fun _ => 1) ρ) (three unit 1).miss
    (three unit 1).lack ![![1, 0, 1], ![0, 1, 0]] 1 ε h1 (fun J => (hX.1 J).1)
    ⟨by ext k; fin_cases k <;> simp [always, Fin.sum_univ_two], fun J i hi => by
      fin_cases J <;> fin_cases i <;> simp [three, unit] at hi ⊢⟩ h3
  rcases h 2 1 100 3 1 Unit (Fin 3) { always 2 (fun _ => 1) ρ with acc := acc } (three unit 1) _ 1 ε 1 1 1 1 2 2 s 1 (1 / 25)
    (1 / 10) (1 / 20) (1 / 20) k1 hX (fun _ => one_pos) hΞ h3 hk one_pos one_pos one_pos hg h4 le_rfl h5 h6 le_rfl h7 h8 h9
    h10 h11 h12 h13 h14 h15 h16 with h | h | h
  · exact hp.ne' h
  · rw [share_small] at h; norm_num at h
  · exact absurd h17 (not_lt.2 h)

end LowerBounds.Reject.Masked.Sharp.Witness
