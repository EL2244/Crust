import Mathlib
import SmoothingPositiveForm
set_option linter.unusedSectionVars false

namespace HintReleaseLaws
open MeasureTheory ENNReal
section abs
variable {Hd S G E Z : Type} [MeasurableSpace Hd] [Countable Hd] [MeasurableSingletonClass Hd]
  [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [AddCommGroup G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]
  [AddCommGroup E] [MeasurableSpace E] [Countable E] [MeasurableSingletonClass E]
  [AddCommGroup Z] [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z] {N t : ℕ}
noncomputable abbrev iid {α : Type} [MeasurableSpace α] (N : ℕ) (μ : Measure α) : Measure (Fin N → α) := Measure.pi fun _ => μ

theorem sw {α β : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (f : α → β → ℝ≥0∞) :
    ∫⁻ a, ∫⁻ b, f a b ∂ν ∂μ = ∫⁻ b, ∫⁻ a, f a b ∂μ ∂ν := lintegral_lintegral_swap Measurable.of_discrete.aemeasurable
theorem le1 {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ≥0∞) (h : ∀ a, f a ≤ 1) :
    ∫⁻ a, f a ∂μ ≤ 1 := (lintegral_mono h).trans (by simp)
theorem addc {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f g : α → ℝ≥0∞) (σ : ℝ≥0∞)
    (h : ∀ a, f a ≤ g a + σ) : ∫⁻ a, f a ∂μ ≤ ∫⁻ a, g a ∂μ + σ :=
  (lintegral_mono h).trans (by rw [lintegral_add_right _ measurable_const]; simp)

theorem iid_le {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (κ σ : ℝ≥0∞) (h : ∀ a, μ {a} ≤ κ * ν {a}) (hσ : κ^N ≤ 1 + σ)
    (F : (Fin N → α) → ℝ≥0∞) (hF : ∀ a, F a ≤ 1) : ∫⁻ a, F a ∂iid N μ ≤ ∫⁻ a, F a ∂iid N ν + σ := by
  have : ∫⁻ a, F a ∂iid N μ ≤ (1 + σ) * ∫⁻ a, F a ∂iid N ν := by
    rw [lintegral_countable', lintegral_countable', ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun a => ?_
    rw [mul_left_comm, Measure.pi_singleton, Measure.pi_singleton]
    gcongr
    refine (Finset.prod_le_prod fun i _ => h (a i)).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; gcongr
  refine this.trans ?_
  rw [add_mul, one_mul]; gcongr; exact mul_le_of_le_one_right' (le1 _ _ hF)

theorem iid_map {α β γ : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (g : α × β → γ) (F : (Fin N → γ) → ℝ≥0∞) :
    ∫⁻ a, F a ∂iid N ((μ.prod ν).map g) = ∫⁻ a, ∫⁻ b, F (fun c => g (a c, b c)) ∂iid N ν ∂iid N μ := by
  have m := (measurePreserving_pi (fun _ : Fin N => μ.prod ν) (fun _ => (μ.prod ν).map g) (f := fun _ => g)
    fun _ => ⟨.of_discrete, rfl⟩).comp (measurePreserving_arrowProdEquivProdArrow α β (Fin N) (fun _ => μ) fun _ => ν).symm
  rw [← m.lintegral_comp .of_discrete, lintegral_prod _ Measurable.of_discrete.aemeasurable]; rfl

/-- (e, y + M e) and (x + w, z) have pointwise ratio ≤ κ; e ~ χ₂, y ~ υ, x ~ χ₁, (w,z) ~ ν -/
def Split (χ₁ χ₂ : Measure E) (υ : Measure Z) (M : E →+ Z) (ν : Measure (E × Z)) (κ : ℝ≥0∞) : Prop := ∀ a,
  ((χ₂.prod υ).map fun p => (p.1, p.2 + M p.1)) {a} ≤ κ * ((χ₁.prod ν).map fun p => (p.1 + p.2.1, p.2.2)) {a} ∧
  ((χ₁.prod ν).map fun p => (p.1 + p.2.1, p.2.2)) {a} ≤ κ * ((χ₂.prod υ).map fun p => (p.1, p.2 + M p.1)) {a}
def Cl (σ a b : ℝ≥0∞) : Prop := a ≤ b + σ ∧ b ≤ a + σ
theorem Cl.int {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {f g : α → ℝ≥0∞} {σ : ℝ≥0∞}
    (h : ∀ a, Cl σ (f a) (g a)) : Cl σ (∫⁻ a, f a ∂μ) (∫⁻ a, g a ∂μ) := ⟨addc _ _ _ _ fun a => (h a).1, addc _ _ _ _ fun a => (h a).2⟩
theorem Cl.trans {σ τ a b c : ℝ≥0∞} (h : Cl σ a b) (k : Cl τ b c) : Cl (σ + τ) a c :=
  ⟨h.1.trans (by rw [add_comm σ, ← add_assoc]; gcongr; exact k.1), k.2.trans (by rw [← add_assoc]; gcongr; exact h.2)⟩

variable (η : Measure Hd) (sec : Measure S) (un : Measure G) (χ₁ χ₂ : Measure E) (υ : Measure Z)
  [IsProbabilityMeasure η] [IsProbabilityMeasure sec] [IsProbabilityMeasure un] [IsProbabilityMeasure χ₁]
  [IsProbabilityMeasure χ₂] [IsProbabilityMeasure υ]
theorem cmp (M : E →+ Z) (ν : Measure (E × Z)) [IsProbabilityMeasure ν] (κ σ : ℝ≥0∞) (h : Split χ₁ χ₂ υ M ν κ) (hσ : κ^N ≤ 1 + σ)
    (F : (Fin N → E) → (Fin N → Z) → ℝ≥0∞) (hF : ∀ a b, F a b ≤ 1) :
    Cl σ (∫⁻ e, ∫⁻ y, F e (fun c => y c + M (e c)) ∂iid N υ ∂iid N χ₂)
      (∫⁻ x, ∫⁻ p, F (fun c => x c + (p c).1) (fun c => (p c).2) ∂iid N ν ∂iid N χ₁) := by
  have a := iid_le _ _ κ σ (fun a => (h a).1) hσ (fun p => F (fun c => (p c).1) fun c => (p c).2) fun _ => hF _ _
  have b := iid_le _ _ κ σ (fun a => (h a).2) hσ (fun p => F (fun c => (p c).1) fun c => (p c).2) fun _ => hF _ _
  rw [iid_map, iid_map] at a b
  exact ⟨a, b⟩

variable (ip : S → Hd → Fin N → G) (f : Fin (t+1) → Hd → Fin N → G) (π : E →+ G) (M : Fin (t+1) → E →+ Z)
  (T : Hd → (Fin (t+1) → Fin N → G) → (Fin N → Z) → ℝ≥0∞)
/-- coins of one row of x: secret, a uniform row, noise -/
abbrev Row (S G E : Type) (N : ℕ) := S × (Fin N → G) × (Fin N → E)
noncomputable abbrev row : Measure (Row S G E N) := sec.prod ((iid N un).prod (iid N χ₂))
def val (j : ℕ) (k : Fin (t+1)) (h : Hd) (r : Row S G E N) : Fin N → G :=
  if (k:ℕ) < j then r.2.1 else fun c => ip r.1 h c + f k h c + π (r.2.2 c)
/-- hybrid j: rows k < j uniform, rows k ≥ j planted; the test also reads z = y + Σ M_k e_k (ONE y) -/
noncomputable def hyb (j : ℕ) : ℝ≥0∞ :=
  ∫⁻ h, ∫⁻ r, ∫⁻ y, T h (fun k => val ip f π j k h (r k)) (fun c => y c + ∑ k, M k ((r k).2.2 c))
    ∂iid N υ ∂iid (t+1) (row sec un χ₂) ∂η
/-- the reduction for row k on input (h, b) -/
noncomputable def red (k : Fin (t+1)) (ν : Measure (E × Z)) (h : Hd) (b : Fin N → G) : ℝ≥0∞ :=
  ∫⁻ o, ∫⁻ p, T h (k.insertNth (fun c => b c + (f k h c + π (p c).1)) fun i => val ip f π k (k.succAbove i) h (o i))
    (fun c => (p c).2 + ∑ i, M (k.succAbove i) ((o i).2.2 c)) ∂iid N ν ∂iid t (row sec un χ₂)
/-- advantage ≤ a of the test D between N LWE samples of noise χ₁ and uniform -/
def LWE (D : Hd → (Fin N → G) → ℝ≥0∞) (a : ℝ≥0∞) : Prop :=
  Cl a (∫⁻ h, ∫⁻ s, ∫⁻ x, D h (fun c => ip s h c + π (x c)) ∂iid N χ₁ ∂sec ∂η) (∫⁻ h, ∫⁻ b, D h b ∂iid N un ∂η)

theorem hyb_eq (j : ℕ) (k : Fin (t+1)) : hyb η sec un χ₂ υ ip f π M T j =
    ∫⁻ h, ∫⁻ o, ∫⁻ s, ∫⁻ b, ∫⁻ e, ∫⁻ y, T h (k.insertNth (val ip f π j k h (s, b, e)) fun i => val ip f π j (k.succAbove i) h (o i))
      (fun c => (y c + M k (e c)) + ∑ i, M (k.succAbove i) ((o i).2.2 c)) ∂iid N υ ∂iid N χ₂ ∂iid N un ∂sec ∂iid t (row sec un χ₂) ∂η := by
  unfold hyb; congr 1; ext h
  rw [← (measurePreserving_piFinSuccAbove (fun _ => row sec un χ₂) k).symm.lintegral_comp .of_discrete,
    lintegral_prod_symm _ Measurable.of_discrete.aemeasurable]
  congr 1; ext o
  rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]
  congr 1; ext s
  rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]
  congr 1; ext b; congr 1; ext e; congr 1; ext y
  congr 1
  · rw [Fin.eq_insertNth_iff]; constructor
    · simp [Fin.insertNthEquiv]
    · ext i; simp [Fin.removeNth, Fin.insertNthEquiv]
  · ext c; simp [Fin.sum_univ_succAbove _ k, add_assoc, Fin.insertNthEquiv]

theorem hop [un.IsAddRightInvariant] (hT : ∀ h X z, T h X z ≤ 1) (k : Fin (t+1)) (ν : Measure (E × Z)) [IsProbabilityMeasure ν] (κ σ a : ℝ≥0∞)
    (sp : Split χ₁ χ₂ υ (M k) ν κ) (hσ : κ^N ≤ 1 + σ) (lwe : LWE η sec un χ₁ ip π (red sec un χ₂ ip f π M T k ν) a) :
    Cl (σ + a + σ) (hyb η sec un χ₂ υ ip f π M T k) (hyb η sec un χ₂ υ ip f π M T (k + 1)) := by
  refine ((?_ : Cl σ _ _).trans lwe).trans ?_
  · rw [hyb_eq _ _ _ _ _ _ _ _ _ _ _ k]
    refine Cl.int _ fun h => ?_
    rw [sw]
    refine Cl.int _ fun s => ?_
    unfold red; rw [sw (iid N χ₁)]
    refine Cl.int _ fun o => ?_
    have := cmp χ₁ χ₂ υ (M k) ν κ σ sp hσ (fun e z => T h (k.insertNth (fun c => ip s h c + f k h c + π (e c))
      fun i => val ip f π k (k.succAbove i) h (o i)) fun c => z c + ∑ i, M (k.succAbove i) ((o i).2.2 c)) fun _ _ => hT _ _ _
    simp only [val.eq_1 ip f π k k, lt_self_iff_false, ite_false, lintegral_const, measure_univ, mul_one]
    convert this using 8; rw [map_add]; abel
  · rw [hyb_eq _ _ _ _ _ _ _ _ _ _ _ k]
    refine Cl.int _ fun h => ?_
    unfold red; rw [sw]
    refine Cl.int _ fun o => ?_
    have v : ∀ i, val ip f π (k + 1) (k.succAbove i) h (o i) = val ip f π k (k.succAbove i) h (o i) := fun i => by
      have : ((k.succAbove i : Fin (t+1)) : ℕ) ≠ k := fun c => Fin.succAbove_ne k i (Fin.ext c)
      unfold val; congr 1; exact propext (by omega)
    simp only [val.eq_1 ip f π (k + 1) k, Nat.lt_succ_self, ite_true, lintegral_const, measure_univ, mul_one, v]
    have sh : ∀ p : Fin N → E × Z, _ := fun p => lintegral_add_right_eq_self (μ := iid N un) (fun b => T h (k.insertNth b
      fun i => val ip f π k (k.succAbove i) h (o i)) fun c => (p c).2 + ∑ i, M (k.succAbove i) ((o i).2.2 c)) fun c => f k h c + π (p c).1
    simp only [Pi.add_def] at sh
    rw [sw, (lintegral_congr sh :), sw]
    refine Cl.int _ fun b => ?_
    have := cmp χ₁ χ₂ υ (M k) ν κ σ sp hσ (fun _ z => T h (k.insertNth b
      fun i => val ip f π k (k.succAbove i) h (o i)) fun c => z c + ∑ i, M (k.succAbove i) ((o i).2.2 c)) fun _ _ => hT _ _ _
    simp only [lintegral_const, measure_univ, mul_one] at this
    exact this.symm

theorem hybrid [un.IsAddRightInvariant] (hT : ∀ h X z, T h X z ≤ 1) (ν : Fin (t+1) → Measure (E × Z)) [∀ k, IsProbabilityMeasure (ν k)]
    (κ σ a : ℝ≥0∞) (sp : ∀ k, Split χ₁ χ₂ υ (M k) (ν k) κ) (hσ : κ^N ≤ 1 + σ)
    (lwe : ∀ k, LWE η sec un χ₁ ip π (red sec un χ₂ ip f π M T k (ν k)) a) :
    Cl ((t + 1 : ℕ) * (σ + a + σ)) (hyb η sec un χ₂ υ ip f π M T 0) (hyb η sec un χ₂ υ ip f π M T (t + 1)) := by
  have : ∀ j ≤ t + 1, Cl (j * (σ + a + σ)) (hyb η sec un χ₂ υ ip f π M T 0) (hyb η sec un χ₂ υ ip f π M T j) := by
    intro j hj
    induction j with
    | zero => simp [Cl]
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (ih (by omega)).trans (hop η sec un χ₁ χ₂ υ ip f π M T hT ⟨j, hj⟩ _ κ σ a (sp _) hσ (lwe _))
  exact this _ le_rfl
end abs

section gauss
open GaussianConvolution IntegerGaussian Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
/-- μ (a probability measure) has mass proportional to exp(-π xᵀQx): D_(Z^ι, √Q⁻¹) -/
def DG {ι : Type} [Fintype ι] (Q : Matrix ι ι ℝ) (μ : Measure (ι → ℤ)) : Prop := ∃ C, ∀ x, μ {x} * C = .ofReal (gs Q (re x))
/-- spherical form of width s -/
noncomputable abbrev sph (ι : Type) [DecidableEq ι] (s : ℝ) : Matrix ι ι ℝ := (1 / s^2) • 1
theorem tot {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (C : ℝ≥0∞) (g : α → ℝ≥0∞) (h : ∀ x, μ {x} * C = g x) : ∑' x, g x = C := by
  have := lintegral_countable' (μ := μ) fun _ => C
  simp only [lintegral_const, measure_univ, one_mul, mul_comm C, h] at this; exact this.symm
theorem gpos (Q : Matrix ι ι ℝ) (v) : ENNReal.ofReal (gs Q v) ≠ 0 := (ofReal_pos.2 (Real.exp_pos _)).ne'
theorem g0 (Q : Matrix ι ι ℝ) (v) : 0 ≤ gs Q v := (Real.exp_pos _).le
theorem fin_of {a C : ℝ≥0∞} {Q : Matrix ι ι ℝ} {v} (h : a * C = .ofReal (gs Q v)) : C ≠ 0 ∧ C ≠ ⊤ := by
  have a0 : a ≠ 0 := by rintro rfl; exact gpos Q v (by simpa using h.symm)
  refine ⟨by rintro rfl; exact gpos Q v (by simpa using h.symm), by rintro rfl; rw [mul_top a0] at h; exact ofReal_ne_top h.symm⟩
theorem mkDG (Q : Matrix ι ι ℝ) (h : ∑' x : ι → ℤ, ENNReal.ofReal (gs Q (re x)) ≠ ⊤) :
    ∃ μ, IsProbabilityMeasure μ ∧ DG Q μ := by
  have z : ∑' x : ι → ℤ, ENNReal.ofReal (gs Q (re x)) ≠ 0 := fun c => gpos Q _ (ENNReal.tsum_eq_zero.1 c 0)
  refine ⟨(PMF.normalize _ z h).toMeasure, inferInstance, ∑' x : ι → ℤ, ENNReal.ofReal (gs Q (re x)), fun x => ?_⟩
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.normalize_apply, mul_assoc, ENNReal.inv_mul_cancel z h, mul_one]
/-- non-vacuity: the spherical laws exist above smoothing -/
theorem exists_sph (s : ℝ) (hs : 0 < s) (h : eps (1 / s^2) < 1) : ∃ μ, IsProbabilityMeasure μ ∧ DG (sph (Fin n) s) μ := by
  obtain ⟨_, -, k⟩ := smoothN _ _ le_rfl h n (sph (Fin n) s) (fun i j => by simp [one_apply, eq_comm]) (fun v hv => by
    have b : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => hv (dotProduct_self_eq_zero.1 h.symm)
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]; positivity) fun i => by simp
  have := (k 0).1
  simp only [sub_zero] at this
  exact mkDG _ (by rw [← ofReal_tsum_of_nonneg (fun _ => g0 _ _) this]; exact ofReal_ne_top)
theorem sets {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α] (μ ν : Measure α) (κ : ℝ≥0∞)
    (h : ∀ a, μ {a} ≤ κ * ν {a}) (A : Set α) : μ A ≤ κ * ν A := by
  rw [← lintegral_indicator_one .of_discrete, ← lintegral_indicator_one .of_discrete, lintegral_countable', lintegral_countable',
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun a => by rw [mul_left_comm]; gcongr; exact h a
noncomputable def kap (ε : ℝ) (n : ℕ) : ℝ≥0∞ := .ofReal (((1 + ε) / (1 - ε))^n)

/-- **lawC**: D_√Σ and e' + B x have ratio ≤ ((1+ε)/(1-ε))^n on every set -/
theorem lawC (s ε : ℝ) (hs : 0 < s) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1) (Sg : Matrix ι ι ℝ) (B : Matrix ι (Fin n) ℤ)
    (Br : Matrix ι (Fin n) ℝ) (hB : Br = B.map Int.cast) (pd : Sg.PosDef) (ge : (Sg - (2 * s^2) • (Br * Brᵀ)).PosSemidef)
    (μ : Measure (ι → ℤ)) [IsProbabilityMeasure μ] (hμ : DG Sg⁻¹ μ) (χ : Measure (Fin n → ℤ)) [IsProbabilityMeasure χ] (hχ : DG (sph _ s) χ) :
    ∃ ν, IsProbabilityMeasure ν ∧ DG (Sg - s^2 • (Br * Brᵀ))⁻¹ ν ∧ ∀ A,
      μ A ≤ kap ε n * ((χ.prod ν).map fun p => p.2 + B *ᵥ p.1) A ∧ ((χ.prod ν).map fun p => p.2 + B *ᵥ p.1) A ≤ kap ε n * μ A := by
  obtain ⟨κ, k0, h⟩ := convN s ε hs hε h1 Sg B Br hB pd ge
  replace h := h 0
  have ms := mass s _ B 0 fun e => (h e).1
  generalize (Sg - s^2 • (Br * Brᵀ))⁻¹ = A' at *
  obtain ⟨C, hC⟩ := hμ
  obtain ⟨C1, hC1⟩ := hχ
  have p : 0 < 1 - ε := by linarith
  have ε0 : 0 ≤ ε := (tsum_nonneg fun n => by positivity : 0 ≤ eps _).trans hε
  simp only [sub_zero] at h ms
  set l := ENNReal.ofReal ((1 - ε)^n * κ)
  set u := ENNReal.ofReal ((1 + ε)^n * κ)
  have lo : ∀ e, l * .ofReal (gs Sg⁻¹ (re e)) ≤ .ofReal (cv s A' B 0 e) := fun e => by
    rw [← ofReal_mul (by positivity)]; exact ofReal_le_ofReal (h e).2.1
  have hi : ∀ e, .ofReal (cv s A' B 0 e) ≤ u * .ofReal (gs Sg⁻¹ (re e)) := fun e => by
    rw [← ofReal_mul (by positivity)]; exact ofReal_le_ofReal (h e).2.2
  have LO := ENNReal.tsum_le_tsum lo
  have HI := ENNReal.tsum_le_tsum hi
  rw [ENNReal.tsum_mul_left, tot μ C _ hC, ms, tot χ C1 _ hC1] at LO HI
  obtain ⟨c0, ct⟩ := fin_of (hC 0)
  obtain ⟨ν, pν, C', hC'⟩ := mkDG A' fun c => by
    rw [c, mul_top (fin_of (hC1 0)).1] at HI; exact mul_ne_top ofReal_ne_top ct (top_le_iff.1 HI)
  rw [tot ν C' _ hC'] at LO HI
  refine ⟨ν, pν, ⟨C', hC'⟩, ?_⟩
  set J := (χ.prod ν).map fun p => p.2 + B *ᵥ p.1 with hJ
  have j : ∀ e, J {e} * (C1 * C') = .ofReal (cv s A' B 0 e) := fun e => by
    rw [hJ, Measure.map_apply .of_discrete .of_discrete, Measure.prod_apply .of_discrete, lintegral_countable', cv]
    simp only [sub_zero]
    rw [ofReal_tsum_of_nonneg (fun x => mul_nonneg (g0 _ _) (g0 _ _)) (h e).1, ← ENNReal.tsum_mul_right]
    congr 1; ext x
    rw [ofReal_mul (p := gs _ _) (Real.exp_pos _).le, ← hC1, ← hC',
      show Prod.mk x ⁻¹' ((fun p : (Fin n → ℤ) × (ι → ℤ) => p.2 + B *ᵥ p.1) ⁻¹' {e}) = {e - B *ᵥ x} by ext y; simp [eq_sub_iff_add_eq]]
    ring
  have ul : u = l * kap ε n := by
    rw [kap, ← ofReal_mul (by positivity)]; refine congrArg ENNReal.ofReal ?_; rw [div_pow]; field_simp
  have l0 : l * C ≠ 0 := mul_ne_zero (ofReal_pos.2 (by positivity)).ne' c0
  have lt : l * C ≠ ⊤ := mul_ne_top ofReal_ne_top ct
  refine fun A => ⟨sets _ _ _ (fun e => (ENNReal.mul_le_mul_iff_right l0 lt).1 ?_) A, sets _ _ _ (fun e => (ENNReal.mul_le_mul_iff_right l0 lt).1 ?_) A⟩
  · calc _ = l * (μ {e} * C) := by ring
      _ ≤ J {e} * (C1 * C') := by rw [hC, j]; exact lo e
      _ ≤ J {e} * (u * C) := by gcongr
      _ = _ := by rw [ul]; ring
  · calc _ ≤ C1 * C' * J {e} := by gcongr
      _ ≤ u * (μ {e} * C) := by rw [mul_comm, hC, j]; exact hi e
      _ = _ := by rw [ul]; ring

def hom (M : Matrix ι (Fin n) ℤ) : (Fin n → ℤ) →+ (ι → ℤ) := (M.mulVecLin).toAddMonoidHom
/-- covariance of the reduction's coins -/
noncomputable def cov (s s2 : ℝ) (M : Matrix ι (Fin n) ℤ) : Matrix (ι ⊕ Fin n) (ι ⊕ Fin n) ℝ :=
  diagonal (Sum.elim (fun _ => s2^2) fun _ => (2 * s)^2) -
    s^2 • (fromRows (-M.map (Int.cast : ℤ → ℝ)) 1 * (fromRows (-M.map (Int.cast : ℤ → ℝ)) 1)ᵀ)
def ψ (M : Matrix ι (Fin n) ℤ) (v : ι ⊕ Fin n → ℤ) : (Fin n → ℤ) × (ι → ℤ) := (v ∘ .inr, v ∘ .inl + M *ᵥ (v ∘ .inr))

theorem splitG (s s2 β ε : ℝ) (hs : 0 < s) (h2 : 0 < s2) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1) (M : Matrix ι (Fin n) ℤ)
    (hM : ∀ b : ι → ℝ, ((M.map Int.cast)ᵀ *ᵥ b) ⬝ᵥ ((M.map Int.cast)ᵀ *ᵥ b) ≤ β^2 * (b ⬝ᵥ b)) (h : 4 * s^2 * β^2 ≤ s2^2)
    (χ₁ χ₂ : Measure (Fin n → ℤ)) (υ : Measure (ι → ℤ)) [IsProbabilityMeasure χ₁] [IsProbabilityMeasure χ₂] [IsProbabilityMeasure υ]
    (d1 : DG (sph _ s) χ₁) (d2 : DG (sph _ (2 * s)) χ₂) (d3 : DG (sph _ s2) υ) :
    ∃ ν, IsProbabilityMeasure ν ∧ DG (cov s s2 M)⁻¹ ν ∧ Split χ₁ χ₂ υ (hom M) (ν.map (ψ M)) (kap ε n) := by
  obtain ⟨pd, ge, -⟩ := hint_reduction_ring s s2 β hs h2 (M.map Int.cast) hM h
  obtain ⟨C2, c2⟩ := d2
  obtain ⟨C3, c3⟩ := d3
  obtain ⟨ν, pν, dν, k⟩ := lawC s ε hs hε h1 _ (fromRows (-M) 1) _
    (by ext (i | i) j <;> simp [one_apply]) pd ge ((χ₂.prod υ).map fun p => Sum.elim p.2 p.1) ⟨C2 * C3, fun v => by
      rw [Measure.map_apply .of_discrete .of_discrete,
        show (fun p : (Fin n → ℤ) × (ι → ℤ) => Sum.elim p.2 p.1) ⁻¹' {v} = {v ∘ .inr} ×ˢ {v ∘ .inl} by
          ext ⟨a, b⟩; simp [funext_iff, and_comm],
        Measure.prod_prod, mul_mul_mul_comm, c2, c3, ← ofReal_mul (p := gs _ _) (Real.exp_pos _).le,
        inv_eq_right_inv (B := diagonal (Sum.elim (fun _ => 1 / s2^2) fun _ => 1 / (2 * s)^2)) (by
          rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> field_simp)]
      simp only [gs, ← Real.exp_add, smul_mulVec, one_mulVec, dotProduct, mulVec_diagonal, Fintype.sum_sum_type, re,
        Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Function.comp]
      congr 2; ring⟩ χ₁ d1
  refine ⟨ν, pν, dν, fun a => ?_⟩
  have e1 : ((χ₂.prod υ).map fun p => (p.1, p.2 + hom M p.1)) = ((χ₂.prod υ).map fun p => Sum.elim p.2 p.1).map (ψ M) := by
    rw [Measure.map_map .of_discrete .of_discrete]; rfl
  have e2 : ((χ₁.prod (ν.map (ψ M))).map fun p => (p.1 + p.2.1, p.2.2)) =
      ((χ₁.prod ν).map fun p => p.2 + fromRows (-M) 1 *ᵥ p.1).map (ψ M) := by
    conv_lhs => rw [← Measure.map_id (μ := χ₁), Measure.map_prod_map _ _ measurable_id .of_discrete]
    rw [Measure.map_map .of_discrete .of_discrete, Measure.map_map .of_discrete .of_discrete]
    congr 1; funext ⟨x, v⟩
    have a : (v + fromRows (-M) 1 *ᵥ x) ∘ Sum.inr = x + v ∘ Sum.inr := by ext; simp [add_comm]
    have b : (v + fromRows (-M) 1 *ᵥ x) ∘ Sum.inl = v ∘ Sum.inl - M *ᵥ x := by ext; simp [neg_mulVec, sub_eq_add_neg]
    simp only [ψ, Function.comp_apply, Prod.map, id, a, b, mulVec_add]
    congr 1; abel
  rw [e1, e2, Measure.map_apply (f := ψ M) .of_discrete .of_discrete, Measure.map_apply (f := ψ M) .of_discrete .of_discrete]
  exact k _

variable {Hd S G : Type} [MeasurableSpace Hd] [Countable Hd] [MeasurableSingletonClass Hd]
  [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
  [AddCommGroup G] [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G] {N t : ℕ}
/-- **Hint reduction, hint form.** n = d, ι = u·d coordinates, M k = column k of ρ, t+1 rows, N columns. -/
theorem hint_reduction (s s2 β ε : ℝ) (hs : 0 < s) (h2 : 0 < s2) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1) (M : Fin (t+1) → Matrix ι (Fin n) ℤ)
    (hM : ∀ k (b : ι → ℝ), (((M k).map Int.cast)ᵀ *ᵥ b) ⬝ᵥ (((M k).map Int.cast)ᵀ *ᵥ b) ≤ β^2 * (b ⬝ᵥ b)) (h : 4 * s^2 * β^2 ≤ s2^2)
    (χ₁ χ₂ : Measure (Fin n → ℤ)) (υ : Measure (ι → ℤ)) [IsProbabilityMeasure χ₁] [IsProbabilityMeasure χ₂] [IsProbabilityMeasure υ]
    (d1 : DG (sph _ s) χ₁) (d2 : DG (sph _ (2 * s)) χ₂) (d3 : DG (sph _ s2) υ) :
    ∃ ν : Fin (t+1) → Measure (ι ⊕ Fin n → ℤ), (∀ k, IsProbabilityMeasure (ν k) ∧ DG (cov s s2 (M k))⁻¹ (ν k)) ∧
      ∀ (η : Measure Hd) (sec : Measure S) (un : Measure G) [IsProbabilityMeasure η] [IsProbabilityMeasure sec]
        [IsProbabilityMeasure un] [un.IsAddRightInvariant] (ip : S → Hd → Fin N → G) (f : Fin (t+1) → Hd → Fin N → G)
        (π : (Fin n → ℤ) →+ G) (T : Hd → (Fin (t+1) → Fin N → G) → (Fin N → ι → ℤ) → ℝ≥0∞) (a : ℝ≥0∞), (∀ h X z, T h X z ≤ 1) →
        (∀ k, LWE η sec un χ₁ ip π (red sec un χ₂ ip f π (fun k => hom (M k)) T k ((ν k).map (ψ (M k)))) a) →
        Cl ((t + 1 : ℕ) * (a + 2 * .ofReal (((1 + ε) / (1 - ε))^(n * N) - 1)))
          (hyb η sec un χ₂ υ ip f π (fun k => hom (M k)) T 0) (hyb η sec un χ₂ υ ip f π (fun k => hom (M k)) T (t + 1)) := by
  choose ν pν dν sp using fun k => splitG s s2 β ε hs h2 hε h1 (M k) (hM k) h χ₁ χ₂ υ d1 d2 d3
  refine ⟨ν, fun k => ⟨pν k, dν k⟩, fun η sec un _ _ _ _ ip f π T a hT lwe => ?_⟩
  have ε0 : 0 ≤ ε := (tsum_nonneg fun n => by positivity : 0 ≤ eps _).trans hε
  have p : 0 < 1 - ε := by linarith
  have := hybrid η sec un χ₁ χ₂ υ ip f π _ T hT _ _ (.ofReal (((1 + ε) / (1 - ε))^(n * N) - 1)) a sp (by
    rw [kap, ← ofReal_pow (by positivity), ← pow_mul, ← ofReal_one]
    exact le_trans (le_of_eq (by congr 1; ring)) ofReal_add_le) lwe
  convert this using 2; ring
end gauss

section phys
open GaussianConvolution IntegerGaussian Matrix
variable {ι A R : Type} [Fintype ι] [DecidableEq ι] {n m u N t : ℕ} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
  [CommRing R] [MeasurableSpace R] [Countable R] [MeasurableSingletonClass R]
  (α : Measure A) (un : Measure R) (χ₂ : Measure (Fin n → ℤ)) (υ : Measure (ι → ℤ))
  (f : Fin (t+1) → A → Fin N → R) (g : A → Fin u → Fin N → R) (ρ : Fin u → Fin (t+1) → R)
  (π : (Fin n → ℤ) →+ R) (π' : (ι → ℤ) →+ (Fin u → R)) (M : Fin (t+1) → Matrix ι (Fin n) ℤ)
  (T : A → (Fin N → Fin m → R) → (Fin u → Fin N → R) → (Fin (t+1) → Fin N → R) → (Fin u → Fin m → R) → (Fin N → ι → ℤ) → ℝ≥0∞)
/-- om and x planted independently. a = everything else (messages, rest of om's noise, other rows; enters om's rows by g);
H header, uniform; the test reads a, H, sentinel rows, rows of x, secret and noise of om' = om + ρ x. -/
noncomputable def real : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ H, ∫⁻ s, ∫⁻ r, ∫⁻ y, T a H (fun j c => s j ⬝ᵥ H c + g a j c + π' (y c) j)
    (fun k c => (r k).1 ⬝ᵥ H c + f k a c + π ((r k).2.2 c)) (fun j => s j + ∑ k, ρ j k • (r k).1)
    (fun c => y c + ∑ k, M k *ᵥ (r k).2.2 c)
    ∂iid N υ ∂iid (t+1) (row (iid m un) un χ₂) ∂iid u (iid m un) ∂iid N (iid m un) ∂α
/-- sentinel rows solved from om' and the rows X -/
def solve (a : A) (H : Fin N → Fin m → R) (s' : Fin u → Fin m → R) (X : Fin (t+1) → Fin N → R) (z : Fin N → ι → ℤ) : Fin u → Fin N → R :=
  fun j c => s' j ⬝ᵥ H c + (g a j c + ∑ k, ρ j k * f k a c) + π' (z c) j - ∑ k, ρ j k * X k c
/-- only om' planted (fresh uniform secret, noise y + Σ ρ e with ghost e), rows of x uniform -/
noncomputable def ideal : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ H, ∫⁻ s', ∫⁻ r, ∫⁻ y, T a H (solve f g ρ π' a H s' (fun k => (r k).2.1) fun c => y c + ∑ k, M k *ᵥ (r k).2.2 c)
    (fun k => (r k).2.1) s' (fun c => y c + ∑ k, M k *ᵥ (r k).2.2 c)
    ∂iid N υ ∂iid (t+1) (row (iid m un) un χ₂) ∂iid u (iid m un) ∂iid N (iid m un) ∂α
abbrev HD (A R : Type) (N m u : ℕ) := A × (Fin N → Fin m → R) × (Fin u → Fin m → R)
def T' (h : HD A R N m u) (X : Fin (t+1) → Fin N → R) (z : Fin N → ι → ℤ) : ℝ≥0∞ :=
  T h.1 h.2.1 (solve f g ρ π' h.1 h.2.1 h.2.2 X z) X h.2.2 z
/-- the k-th MLWE distinguisher on (H, b): samples a, s', the other rows and the coins ν -/
noncomputable def dist (k : Fin (t+1)) (ν : Measure (ι ⊕ Fin n → ℤ)) (H : Fin N → Fin m → R) (b : Fin N → R) : ℝ≥0∞ :=
  ∫⁻ a, ∫⁻ s', red (iid m un) un χ₂ (fun s (h : HD A R N m u) c => s ⬝ᵥ h.2.1 c) (fun k h => f k h.1) π (fun k => hom (M k))
    (T' f g ρ π' T) k (ν.map (ψ (M k))) (a, H, s') b ∂iid u (iid m un) ∂α

/-- **Hint reduction, rows,** for one key of N columns over any finite ring R (un uniform), rank m, noise in Z^n (n = d), t+1 rows. -/
theorem hint_reduction_rows [IsProbabilityMeasure α] [IsProbabilityMeasure un] [un.IsAddRightInvariant]
    (s s2 β ε : ℝ) (hs : 0 < s) (h2 : 0 < s2) (hε : eps (2 / s^2) ≤ ε) (h1 : ε < 1)
    (hM : ∀ k (b : ι → ℝ), (((M k).map Int.cast)ᵀ *ᵥ b) ⬝ᵥ (((M k).map Int.cast)ᵀ *ᵥ b) ≤ β^2 * (b ⬝ᵥ b)) (h : 4 * s^2 * β^2 ≤ s2^2)
    (χ₁ : Measure (Fin n → ℤ)) [IsProbabilityMeasure χ₁] [IsProbabilityMeasure χ₂] [IsProbabilityMeasure υ]
    (d1 : DG (sph _ s) χ₁) (d2 : DG (sph _ (2 * s)) χ₂) (d3 : DG (sph _ s2) υ)
    (lift : ∀ k e j, π' (M k *ᵥ e) j = ρ j k * π e) (hT : ∀ a H P X s z, T a H P X s z ≤ 1) :
    ∃ ν : Fin (t+1) → Measure (ι ⊕ Fin n → ℤ), (∀ k, IsProbabilityMeasure (ν k) ∧ DG (cov s s2 (M k))⁻¹ (ν k)) ∧ ∀ adv,
      (∀ k, LWE (iid N (iid m un)) (iid m un) un χ₁ (fun s H c => s ⬝ᵥ H c) π (dist α un χ₂ f g ρ π π' M T k (ν k)) adv) →
      Cl ((t + 1 : ℕ) * (adv + 2 * .ofReal (((1 + ε) / (1 - ε))^(n * N) - 1)))
        (real α un χ₂ υ f g ρ π π' M T) (ideal α un χ₂ υ f g ρ π' M T) := by
  obtain ⟨ν, hν, k⟩ := hint_reduction (Hd := HD A R N m u) (S := Fin m → R) (G := R) (N := N) s s2 β ε hs h2 hε h1 M hM h χ₁ χ₂ υ d1 d2 d3
  refine ⟨ν, hν, fun adv lwe => ?_⟩
  have pr : ∀ F : HD A R N m u → ℝ≥0∞, ∫⁻ h, F h ∂α.prod ((iid N (iid m un)).prod (iid u (iid m un))) =
      ∫⁻ a, ∫⁻ H, ∫⁻ s', F (a, H, s') ∂iid u (iid m un) ∂iid N (iid m un) ∂α := fun F => by
    rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]; congr 1; ext a
    rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]
  have := k (α.prod ((iid N (iid m un)).prod (iid u (iid m un)))) (iid m un) un (fun s h c => s ⬝ᵥ h.2.1 c) (fun k h => f k h.1) π
    (T' f g ρ π' T) adv (fun _ _ _ => hT _ _ _ _ _ _) fun k => by
      have := lwe k
      unfold LWE dist at *
      convert this using 1 <;> rw [pr, sw α] <;> refine lintegral_congr fun H => ?_
      · simp only [sw (iid u (iid m un)) (iid m un), sw (iid u (iid m un)) (iid N χ₁), sw α (iid m un), sw α (iid N χ₁)]
      · simp only [sw (iid u (iid m un)) (iid N un), sw α (iid N un)]
  convert this using 1
  · rw [hyb, pr, real]
    refine lintegral_congr fun a => lintegral_congr fun H => ?_
    rw [sw, sw (iid u (iid m un))]
    refine lintegral_congr fun r => ?_
    symm
    rw [← lintegral_add_right_eq_self _ fun j => ∑ k, ρ j k • (r k).1]
    refine lintegral_congr fun s => lintegral_congr fun y => ?_
    simp only [T', val, Nat.not_lt_zero, ite_false]
    congr 1; ext j c
    simp only [solve, hom, Pi.add_apply, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, map_add, map_sum, Finset.sum_apply,
      LinearMap.toAddMonoidHom_coe, mulVecLin_apply, lift, mul_add, Finset.sum_add_distrib]
    ring
  · rw [hyb, pr, ideal]
    simp only [T', val, Fin.is_lt, ite_true]; rfl
end phys
end HintReleaseLaws
#print axioms HintReleaseLaws.hint_reduction_rows
#print axioms HintReleaseLaws.hint_reduction
#print axioms HintReleaseLaws.lawC
#print axioms HintReleaseLaws.hybrid
#print axioms HintReleaseLaws.exists_sph
