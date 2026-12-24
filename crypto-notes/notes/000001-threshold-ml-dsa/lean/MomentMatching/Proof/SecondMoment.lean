import MomentMatching.Proof.Cosets
/-! # First and second moments on the coset -/

set_option linter.unusedSectionVars false
open scoped ENNReal BigOperators Classical Matrix
open MeasureTheory ProbabilityTheory Matrix
namespace MomentMatching.Proof
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
noncomputable def CtOf (a : κ → ι → ℝ) : ℝ := ∏ i, (tOf a i * √(2 * Real.pi))⁻¹
noncomputable def vτ (a : κ → ι → ℝ) (τ : (κ → ι → ℝ) × (κ → ℝ)) : κ → ℝ := fun i => τ.2 i - cOf a τ.1 i

theorem measurable_vτ (a : κ → ι → ℝ) : Measurable (vτ a) := by
  refine Measurable.of_eval fun i => ?_
  unfold vτ cOf; fun_prop

theorem cosetF {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {ϖ ε : ℝ}
    (co : ι → ℝ) (W : G) (a : κ → ι → ℝ) (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k)
    (hϖ : 0 < ϖ) (hϖ1 : ϖ < 1) (hε : 0 ≤ ε) (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε)
    (hκ : 1 ≤ Fintype.card κ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1 - ϖ ^ 2)
    {g : (κ → ℝ) → ℝ≥0∞} (hgm : Measurable g) :
    ENNReal.ofReal ((1 - ε) / Fintype.card G) * (ENNReal.ofReal (I0 σ (Fintype.card κ)) * ∫⁻ Y, Fg a g Y ∂Hermite.γ ι) ≤
      (∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ (Fintype.card κ) co fun k => z k) *
        Fg a g (Yof σ (Fintype.card κ) co z) else 0) ∧
    (∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ (Fintype.card κ) co fun k => z k) *
        Fg a g (Yof σ (Fintype.card κ) co z) else 0) ≤
      ENNReal.ofReal ((1 + ε) / Fintype.card G) * (ENNReal.ofReal (I0 σ (Fintype.card κ)) * ∫⁻ Y, Fg a g Y ∂Hermite.γ ι) := by
  have hh0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hκ
  have hh1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
  have ha' : ∀ i, ∑ k, a i k ^ 2 < 1 := fun i => by have := ha i; nlinarith
  have hb : 1 + ∑ i, (∑ j, rOf a i j ^ 2) / tOf a i ^ 2 ≤ 2 * (Fintype.card κ : ℝ) / ϖ ^ 2 := by
    have h1 := sum_rt_le hϖ hϖ1 ha
    have hϖ2 : 0 < ϖ ^ 2 := by positivity
    have : 1 + (1 - ϖ ^ 2) / ϖ ^ 2 = 1 / ϖ ^ 2 := by field_simp; ring
    calc _ ≤ 1 + (1 - ϖ ^ 2) / ϖ ^ 2 := by linarith
      _ = 1 / ϖ ^ 2 := this
      _ ≤ 2 * (Fintype.card κ : ℝ) / ϖ ^ 2 := by gcongr; linarith
  have hcm : Measurable fun τ : (κ → ι → ℝ) × (κ → ℝ) => g τ.2 * ENNReal.ofReal (CtOf a) :=
    (hgm.comp measurable_snd).mul_const _
  have hc := cosetQ (μ := muT ι κ) co (rOf a) (tOf a) W hA hσ hh0 hϖ hε hg (tOf_pos ha') hb _ _ hcm
    (measurable_vτ a)
  have hmix : ∀ Z : ι → ℝ, ∫⁻ τ, g τ.2 * ENNReal.ofReal (CtOf a) *
      ENNReal.ofReal (ashape (uQ σ (Fintype.card κ) (rOf a) (tOf a))
        (βQ σ (Fintype.card κ) co (rOf a) (tOf a) (vτ a τ)) Z) ∂muT ι κ =
      ENNReal.ofReal (rhoY σ (Fintype.card κ) co Z) * Fg a g (YR σ (Fintype.card κ) co Z) :=
    fun Z => (rho_Fg σ _ co a ha' hgm Z).symm
  simp only [hmix] at hc
  rw [lint_Y hσ hh0 co (measurable_Fg a hgm)] at hc
  exact hc

theorem phi_sum (t : κ → ℝ) (w w' : κ → ℝ) :
    Gauss.phi (Sum.elim t t) (fun j => Sum.elim w w' j) =
      Gauss.phi t w * Gauss.phi t w' := by
  unfold Gauss.phi
  rw [Fintype.prod_sum_type]
  rfl

theorem rho_Fg2 (σ : ι → ℝ) (hh : ℝ) (co : ι → ℝ) (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 < 1)
    {g : (κ → ℝ) → ℝ≥0∞} (hg : Measurable g) (Z : ι → ℝ) :
    ENNReal.ofReal (rhoY σ hh co Z) * Fg a g (YR σ hh co Z) ^ 2 =
      ∫⁻ ττ, g ττ.1.2 * g ττ.2.2 * ENNReal.ofReal (CtOf a * CtOf a) *
        ENNReal.ofReal (ashape (uQ σ hh (Sum.elim (rOf a) (rOf a)) (Sum.elim (tOf a) (tOf a)))
          (βQ σ hh co (Sum.elim (rOf a) (rOf a)) (Sum.elim (tOf a) (tOf a))
            (Sum.elim (vτ a ττ.1) (vτ a ττ.2))) Z) ∂((muT ι κ).prod (muT ι κ)) := by
  have hAm := measurable_Aτ a hg (YR σ hh co Z)
  rw [sq, Fg_eq_A a ha hg, ← lintegral_prod_mul hAm.aemeasurable hAm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ττ => ?_
  have ht2 : ∀ j, 0 < Sum.elim (tOf a) (tOf a) j := fun j => by
    rcases j with j | j <;> exact tOf_pos ha j
  have hsh := rho_phi_shape σ hh co (Sum.elim (rOf a) (rOf a)) ht2 (Sum.elim (vτ a ττ.1) (vτ a ττ.2)) Z
  have e1 : (fun j => Sum.elim (vτ a ττ.1) (vτ a ττ.2) j - ∑ k, Sum.elim (rOf a) (rOf a) j k * YR σ hh co Z k) =
      fun j => Sum.elim (fun i => (ττ.1.2 i - cOf a ττ.1.1 i) - ∑ k, rOf a i k * YR σ hh co Z k)
        (fun i => (ττ.2.2 i - cOf a ττ.2.1 i) - ∑ k, rOf a i k * YR σ hh co Z k) j := by
    funext j; rcases j with j | j <;> rfl
  rw [e1, phi_sum] at hsh
  have hC2 : ∏ j, (Sum.elim (tOf a) (tOf a) j * √(2 * Real.pi))⁻¹ = CtOf a * CtOf a := by
    unfold CtOf; rw [Fintype.prod_sum_type]; rfl
  rw [hC2] at hsh
  unfold Aτ
  have hC : 0 ≤ CtOf a := Finset.prod_nonneg fun i _ => by have := tOf_pos ha i; positivity
  have hr : 0 ≤ rhoY σ hh co Z := (Real.exp_pos _).le
  have hp : ∀ w, 0 ≤ Gauss.phi (tOf a) w := fun w => Finset.prod_nonneg fun i _ => by
    unfold Gauss.phi1 Gauss.rho; have := tOf_pos ha i; positivity
  calc ENNReal.ofReal (rhoY σ hh co Z) * ((g ττ.1.2 * ENNReal.ofReal (Gauss.phi (tOf a) fun i =>
        (ττ.1.2 i - cOf a ττ.1.1 i) - ∑ j, rOf a i j * YR σ hh co Z j)) *
      (g ττ.2.2 * ENNReal.ofReal (Gauss.phi (tOf a) fun i =>
        (ττ.2.2 i - cOf a ττ.2.1 i) - ∑ j, rOf a i j * YR σ hh co Z j)))
      = g ττ.1.2 * g ττ.2.2 * ENNReal.ofReal (rhoY σ hh co Z * (Gauss.phi (tOf a) (fun i =>
        (ττ.1.2 i - cOf a ττ.1.1 i) - ∑ j, rOf a i j * YR σ hh co Z j) * Gauss.phi (tOf a) fun i =>
        (ττ.2.2 i - cOf a ττ.2.1 i) - ∑ j, rOf a i j * YR σ hh co Z j)) := by
        rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_mul (hp _)]; ring
    _ = _ := by
        rw [hsh, ENNReal.ofReal_mul (mul_nonneg hC hC)]; ring

end
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
instance instSFiniteMuT2 : SFinite ((muT ι κ).prod (muT ι κ)) := Measure.prod.instSFinite

theorem cosetF2 {G : Type} [AddCommGroup G] [Fintype G] {Ab : (ι → ℤ) →+ G} {σ : ι → ℝ} {ϖ ε : ℝ}
    (co : ι → ℝ) (W : G) (a : κ → ι → ℝ) (hA : Function.Surjective Ab) (hσ : ∀ k, 0 < σ k)
    (hϖ : 0 < ϖ) (hϖ1 : ϖ < 1) (hε : 0 ≤ ε) (hg : Theta.Good Ab (fun k => ϖ / √2 * σ k) ε)
    (hκ : 1 ≤ Fintype.card κ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1 - ϖ ^ 2)
    {g : (κ → ℝ) → ℝ≥0∞} (hgm : Measurable g) :
    (∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ (Fintype.card κ) co fun k => z k) *
        Fg a g (Yof σ (Fintype.card κ) co z) ^ 2 else 0) ≤
      ENNReal.ofReal ((1 + ε) / Fintype.card G) *
        (ENNReal.ofReal (I0 σ (Fintype.card κ)) * ∫⁻ Y, Fg a g Y ^ 2 ∂Hermite.γ ι) := by
  have hh0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hκ
  have hh1 : (1 : ℝ) ≤ Fintype.card κ := by exact_mod_cast hκ
  have ha' : ∀ i, ∑ k, a i k ^ 2 < 1 := fun i => by have := ha i; nlinarith
  have ht2 : ∀ j, 0 < Sum.elim (tOf a) (tOf a) j := fun j => by
    rcases j with j | j <;> exact tOf_pos ha' j
  have hb : 1 + ∑ j, (∑ k, Sum.elim (rOf a) (rOf a) j k ^ 2) / Sum.elim (tOf a) (tOf a) j ^ 2 ≤
      2 * (Fintype.card κ : ℝ) / ϖ ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 := sum_rt_le hϖ hϖ1 ha
    have hϖ2 : 0 < ϖ ^ 2 := by positivity
    have e : ∑ j, (∑ k, Sum.elim (rOf a) (rOf a) (Sum.inl j) k ^ 2) / Sum.elim (tOf a) (tOf a) (Sum.inl j) ^ 2 +
        ∑ j, (∑ k, Sum.elim (rOf a) (rOf a) (Sum.inr j) k ^ 2) / Sum.elim (tOf a) (tOf a) (Sum.inr j) ^ 2 =
        2 * ∑ i, (∑ k, rOf a i k ^ 2) / tOf a i ^ 2 := by simp only [Sum.elim_inl, Sum.elim_inr]; ring
    rw [e]
    have : 1 + 2 * ((1 - ϖ ^ 2) / ϖ ^ 2) ≤ 2 / ϖ ^ 2 := by
      have e : 1 + 2 * ((1 - ϖ ^ 2) / ϖ ^ 2) = (2 - ϖ ^ 2) / ϖ ^ 2 := by field_simp; ring
      rw [e]; gcongr; linarith
    calc _ ≤ 1 + 2 * ((1 - ϖ ^ 2) / ϖ ^ 2) := by linarith
      _ ≤ 2 / ϖ ^ 2 := this
      _ ≤ 2 * (Fintype.card κ : ℝ) / ϖ ^ 2 := by gcongr; linarith
  have hcm : Measurable fun ττ : ((κ → ι → ℝ) × (κ → ℝ)) × ((κ → ι → ℝ) × (κ → ℝ)) =>
      g ττ.1.2 * g ττ.2.2 * ENNReal.ofReal (CtOf a * CtOf a) :=
    ((hgm.comp (measurable_snd.comp measurable_fst)).mul (hgm.comp (measurable_snd.comp measurable_snd))).mul_const _
  have hvm : Measurable fun ττ : ((κ → ι → ℝ) × (κ → ℝ)) × ((κ → ι → ℝ) × (κ → ℝ)) =>
      Sum.elim (vτ a ττ.1) (vτ a ττ.2) := by
    refine Measurable.of_eval fun j => ?_
    rcases j with j | j
    · exact (measurable_pi_apply j).comp ((measurable_vτ a).comp measurable_fst)
    · exact (measurable_pi_apply j).comp ((measurable_vτ a).comp measurable_snd)
  have hc := (cosetQ (μ := (muT ι κ).prod (muT ι κ)) co (Sum.elim (rOf a) (rOf a)) (Sum.elim (tOf a) (tOf a)) W hA hσ
    hh0 hϖ hε hg ht2 hb _ _ hcm hvm).2
  have hmix : ∀ Z : ι → ℝ, ∫⁻ ττ, g ττ.1.2 * g ττ.2.2 * ENNReal.ofReal (CtOf a * CtOf a) *
      ENNReal.ofReal (ashape (uQ σ (Fintype.card κ) (Sum.elim (rOf a) (rOf a)) (Sum.elim (tOf a) (tOf a)))
        (βQ σ (Fintype.card κ) co (Sum.elim (rOf a) (rOf a)) (Sum.elim (tOf a) (tOf a))
          (Sum.elim (vτ a ττ.1) (vτ a ττ.2))) Z) ∂((muT ι κ).prod (muT ι κ)) =
      ENNReal.ofReal (rhoY σ (Fintype.card κ) co Z) * Fg a g (YR σ (Fintype.card κ) co Z) ^ 2 :=
    fun Z => (rho_Fg2 σ _ co a ha' hgm Z).symm
  simp only [hmix] at hc
  rw [lint_Y hσ hh0 co ((measurable_Fg a hgm).pow_const 2)] at hc
  exact hc

theorem ratio_le {x y a b I E : ℝ≥0∞} (ha : a ≠ 0) (hI0 : I ≠ 0) (hIt : I ≠ ⊤) (hat : a ≠ ⊤)
    (hx : x ≤ b * (I * E)) (hy : a * I ≤ y) : x * y⁻¹ ≤ b * a⁻¹ * E := by
  calc x * y⁻¹ ≤ b * (I * E) * (a * I)⁻¹ := by gcongr
    _ = b * a⁻¹ * E * (I * I⁻¹) := by
        rw [ENNReal.mul_inv (Or.inl ha) (Or.inl hat)]; ring
    _ = b * a⁻¹ * E := by rw [ENNReal.mul_inv_cancel hI0 hIt, mul_one]

theorem ratio_ge {x y a b I E : ℝ≥0∞} (hb : b ≠ 0) (hbt : b ≠ ⊤) (hI0 : I ≠ 0) (hIt : I ≠ ⊤)
    (hx : a * (I * E) ≤ x) (hy : y ≤ b * I) : a * b⁻¹ * E ≤ x * y⁻¹ := by
  calc a * b⁻¹ * E = a * (I * E) * (b * I)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl hb) (Or.inl hbt)]
        calc a * b⁻¹ * E = a * b⁻¹ * E * (I * I⁻¹) := by rw [ENNReal.mul_inv_cancel hI0 hIt, mul_one]
          _ = _ := by ring
    _ ≤ x * y⁻¹ := by gcongr

theorem e1_ratio {ε : ℝ} {n : ℕ} (hn : 0 < n) (hε1 : ε < 1) (hε0 : 0 ≤ ε) :
    ENNReal.ofReal ((1 + ε) / n) * (ENNReal.ofReal ((1 - ε) / n))⁻¹ = ENNReal.ofReal (e1r ε) ∧
      ENNReal.ofReal ((1 - ε) / n) * (ENNReal.ofReal ((1 + ε) / n))⁻¹ = ENNReal.ofReal (1 / e1r ε) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : 0 < (1 - ε) / n := div_pos (by linarith) hn'
  have h2 : 0 < (1 + ε) / n := div_pos (by linarith) hn'
  constructor
  · rw [← ENNReal.ofReal_inv_of_pos h1, ← ENNReal.ofReal_mul h2.le]
    congr 1; unfold e1r; field_simp
  · rw [← ENNReal.ofReal_inv_of_pos h2, ← ENNReal.ofReal_mul h1.le]
    congr 1; unfold e1r; field_simp

end

theorem second_holds : Second := by
  intro ι G κ _ _ _ _ _ _ Ab σ ϖ ε co W a g hA hσ hϖ hϖ1 hε0 hε1 hg hκ2 ha hgm
  simp only
  have hκ : 1 ≤ Fintype.card κ := by omega
  have hh0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast (by omega : 0 < Fintype.card κ)
  have hε : ε < 1 := by linarith
  have hG : 0 < Fintype.card G := Fintype.card_pos
  have hG' : (0 : ℝ) < Fintype.card G := by exact_mod_cast hG
  set A := ENNReal.ofReal ((1 - ε) / Fintype.card G) with hAd
  set Bc := ENNReal.ofReal ((1 + ε) / Fintype.card G) with hBd
  set I := ENNReal.ofReal (I0 σ (Fintype.card κ)) with hId
  have hA0 : A ≠ 0 := by rw [hAd]; exact (ENNReal.ofReal_pos.2 (div_pos (by linarith) hG')).ne'
  have hB0 : Bc ≠ 0 := by rw [hBd]; exact (ENNReal.ofReal_pos.2 (div_pos (by linarith) hG')).ne'
  have hI0 : I ≠ 0 := by rw [hId]; exact (ENNReal.ofReal_pos.2 (I0_pos hσ hh0)).ne'
  have hIt : I ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr := e1_ratio hG hε hε0
  have h1 := cosetF (g := fun _ => 1) co W a hA hσ hϖ hϖ1 hε0 hg hκ ha measurable_const
  simp only [Fg_one, mul_one, lintegral_const, measure_univ] at h1
  set S1 := ∑' z : ι → ℤ, if Ab z = W then ENNReal.ofReal (rhoY σ (Fintype.card κ) co fun k => z k) else 0
  have hq1 := distQ_sum (hh := (Fintype.card κ : ℝ)) hA hσ hh0 co W (fun Z => Fg a g (Yof σ (Fintype.card κ) co Z))
  have hq2 := distQ_sum (hh := (Fintype.card κ : ℝ)) hA hσ hh0 co W
    (fun Z => Fg a g (Yof σ (Fintype.card κ) co Z) ^ 2)
  have hF := cosetF co W a hA hσ hϖ hϖ1 hε0 hg hκ ha hgm
  have hF2 := cosetF2 co W a hA hσ hϖ hϖ1 hε0 hg hκ ha hgm
  refine ⟨?_, ?_, ?_⟩
  · rw [hq1, ← hr.2]
    exact ratio_ge hB0 ENNReal.ofReal_ne_top hI0 hIt hF.1 h1.2
  · rw [hq1, ← hr.1]
    exact ratio_le hA0 hI0 hIt ENNReal.ofReal_ne_top hF.2 h1.1
  · rw [hq2, ← hr.1]
    exact ratio_le hA0 hI0 hIt ENNReal.ofReal_ne_top hF2 h1.1

end MomentMatching.Proof
