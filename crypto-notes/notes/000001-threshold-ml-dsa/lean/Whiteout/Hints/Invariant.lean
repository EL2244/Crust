import Whiteout.Hints.Machine
/-! # The invariant of the machine -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
variable {X A Z Rec : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace A] [MeasurableSpace Z]
  [MeasurableSpace Rec] [MeasurableSingletonClass Rec]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable {J : Type} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]

lemma finish_step {Y B : Type} [MeasurableSpace Y] [MeasurableSpace B] (next : Kernel Y X)
    [IsMarkovKernel next] (θ : Measure Y) [IsProbabilityMeasure θ] (η₀ : Kernel Y B)
    [IsMarkovKernel η₀] (η : Kernel X B) [IsMarkovKernel η] {Θ : Measure (Y × B)} {e : ℝ≥0∞}
    (hΘ : Within e Θ (θ ⊗ₘ η₀)) (keep : ∀ᵐ y ∂θ, ∀ᵐ x' ∂(next y), η x' = η₀ y) :
    Within e ((next ∥ₖ Kernel.id) ∘ₘ Θ) ((next ∘ₘ θ) ⊗ₘ η) := by
  rw [← unread_item θ η₀ η next keep]
  exact hΘ.comp_same _

noncomputable abbrev unitK (X : Type) [MeasurableSpace X] : Kernel X Unit :=
  Kernel.const X (Measure.dirac ())

variable (L : Layout ι κ X Z Rec G J) (c : Call ι κ' X A Z Rec G J) (s : E ι)

def Call.Local (e : ℝ≥0∞) (x : X) : Prop :=
  ∃ ρ : Measure X, IsProbabilityMeasure ρ ∧ (∀ᵐ x' ∂ρ, ∀ i, i ≠ c.slot x → L.Same i x x') ∧
    Within 1 (c.realOps L s (c.op x) ∘ₘ
        ((L.slotLaw s (c.slot x) x).prod (unitK X x)).map (Prod.mk x))
      (ρ ⊗ₘ (L.slotLaw s (c.slot x) ×ₖ unitK X)) ∧
    Within e (c.simOps L (c.op x) ∘ₘ
        ((L.slotLaw s (c.slot x) x).prod (post L.P L.hP s x)).map (Prod.mk x))
      (ρ ⊗ₘ (L.slotLaw s (c.slot x) ×ₖ post L.P L.hP s))

lemma lintegral_small {W U : Type} [MeasurableSpace W] [MeasurableSpace U] (x : X) (m : Measure W)
    (γ : Measure U) [SFinite γ] {f : X × (W × U) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂((m.prod γ).map (Prod.mk x)) = ∫⁻ a, ∫⁻ v, f (x, (a, v)) ∂γ ∂m := by
  have h : Measurable fun p : W × U => f (x, p) := hf.comp measurable_prodMk_left
  rw [lintegral_map hf measurable_prodMk_left, lintegral_prod _ h.aemeasurable]

lemma lintegral_bridge {P : Matrix ι ι ℝ} {Γ : Matrix κ' κ' ℝ} (C : Matrix κ' ι ℝ) (hP : P.PosDef)
    (hΓ : Γ.PosDef) (hD : (P - Dl C Γ).PosSemidef) {F : E κ' × E ι → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ V, ∫⁻ u, F (u, V - aMap C Γ u) ∂(Br P C Γ V) ∂(N (mv P s) P) =
      ∫⁻ u, ∫⁻ V, F (u, V) ∂(N (mv (P - Dl C Γ) s) (P - Dl C Γ)) ∂(N (mv C s) Γ) := by
  have hm : Measurable (fun p : E ι × E κ' => (p.2, p.1 - aMap C Γ p.2)) := by
    unfold aMap; fun_prop
  have B := congrArg (fun μ => ∫⁻ p, F p ∂μ) (bridge C hP hΓ hD s)
  rw [lintegral_map hF hm, lintegral_prod _ hF.aemeasurable] at B
  exact (Measure.lintegral_compProd (μ := N (mv P s) P) (κ := Br P C Γ) (hF.comp hm)).symm.trans B

lemma ae_fst_eq {Y : Type} [MeasurableSpace Y] (μ : Measure Y) {g : Y → X} (hg : Measurable g)
    {Y₀ : Type} [MeasurableSpace Y₀] {μ₀ : Measure Y₀} {φ : Y₀ → Y} (hφ : Measurable φ)
    (e : μ = μ₀.map φ) {x : X} (h : ∀ᵐ y ∂μ₀, g (φ y) = x) : ∀ᵐ y ∂μ, g y = x := by
  have hs : MeasurableSet {y | g y = x} := hg (measurableSet_singleton x)
  rw [e]; exact (ae_map_iff hφ.aemeasurable hs).2 h

lemma Call.local_hint {x : X} (hop : c.op x = 0) (good : c.hint.Good L.P L.P x)
    (same : ∀ u, ∀ᵐ x' ∂(c.hint.K (x, u)), ∀ i, L.Same i x x') : c.Local L s 1 x := by
  obtain ⟨g1, g2, g3, g4⟩ := good
  let θ : Measure (X × E κ') := (N (mv (c.hint.C x) s) (c.hint.Γ x)).map (Prod.mk x)
  have : IsProbabilityMeasure θ :=
    (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 inferInstance
  have hθ : ∀ {p : X × E κ' → Prop}, (∀ u, p (x, u)) → ∀ᵐ y ∂θ, p y := fun {p} hp => by
    filter_upwards [ae_fst_eq θ measurable_fst measurable_prodMk_left rfl
      (Filter.Eventually.of_forall fun _ => rfl)] with y hy
    obtain ⟨y1, y2⟩ := y
    obtain rfl : y1 = x := hy
    exact hp y2
  refine ⟨c.hint.K ∘ₘ θ, inferInstance, ?_, ?_, ?_⟩
  · refine Measure.ae_comp_of_ae_ae (L.measurableSet_same x _) (hθ fun u => ?_)
    filter_upwards [same u] with x' h i _ using h i
  · rw [hop]
    change Within 1 (c.hintReal s ∘ₘ _) _
    rw [Call.hintReal, ← Measure.comp_assoc, inner_comp _ measurable_gHintReal]
    refine finish_step c.hint.K θ
      (Kernel.const _ ((L.slotLaw s (c.slot x) x).prod (unitK X x))) _ (Within.of_eq ?_)
      (hθ fun u => ?_)
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have h1 : Measurable fun q : Sm κ X Z Unit × E κ' => f (gHintReal q) :=
        hf.comp measurable_gHintReal
      have h2 := h1.lintegral_kernel_prod_right' (κ := (gaussK (fun h => mv (c.hint.C h) s) c.hint.Γ
        (measurable_mv c.hint.hC measurable_const) c.hint.hΓ).comap
          (Prod.fst : Sm κ X Z Unit → X) measurable_fst)
      have h3 := hf.lintegral_kernel_prod_right'
        (κ := Kernel.const (X × E κ') ((L.slotLaw s (c.slot x) x).prod (unitK X x)))
      rw [lintegral_map hf measurable_gHintReal, Measure.lintegral_compProd h1,
        lintegral_map h2 measurable_prodMk_left, Measure.lintegral_compProd hf,
        lintegral_map h3 measurable_prodMk_left]
      have h4 : Measurable (Function.uncurry fun (b : (E κ × Z) × Unit) (u : E κ') =>
          f ((x, u), b)) := hf.comp (by fun_prop)
      exact lintegral_lintegral_swap (μ := (L.slotLaw s (c.slot x) x).prod (unitK X x))
        (ν := N (mv (c.hint.C x) s) (c.hint.Γ x)) h4.aemeasurable
    · filter_upwards [same u] with x' h
      rw [Kernel.prod_apply, L.slotLaw_same s (h _)]; rfl
  · rw [hop]
    change Within 1 (c.hintSim L ∘ₘ _) _
    rw [Call.hintSim, ← Measure.comp_assoc, inner_comp _ c.measurable_gHintSim]
    refine finish_step c.hint.K θ
      (Kernel.const _ ((L.slotLaw s (c.slot x) x).prod
        (N (mv (L.P x - Dl (c.hint.C x) (c.hint.Γ x)) s) (L.P x - Dl (c.hint.C x) (c.hint.Γ x)))))
      _ (Within.of_eq ?_) (hθ fun u => ?_)
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have h1 : Measurable fun q : Sm κ X Z (E ι) × E κ' => f (c.gHintSim q) :=
        hf.comp c.measurable_gHintSim
      have h2 := h1.lintegral_kernel_prod_right' (κ := (c.hint.draw L.P L.hP).comap
        (fun p : Sm κ X Z (E ι) => (p.1, p.2.2)) (by fun_prop))
      have h3 := hf.lintegral_kernel_prod_right'
        (κ := Kernel.const (X × E κ') ((L.slotLaw s (c.slot x) x).prod
        (N (mv (L.P x - Dl (c.hint.C x) (c.hint.Γ x)) s) (L.P x - Dl (c.hint.C x) (c.hint.Γ x)))))
      rw [lintegral_map hf c.measurable_gHintSim, Measure.lintegral_compProd h1,
        lintegral_small x _ _ h2, Measure.lintegral_compProd hf,
        lintegral_map h3 measurable_prodMk_left]
      have h4 : ∀ a, Measurable fun p : E κ' × E ι => f ((x, p.1), (a, p.2)) := fun a =>
        hf.comp (by fun_prop)
      refine (lintegral_congr fun a => lintegral_bridge s (c.hint.C x) g1 g2 g3 (h4 a)).trans ?_
      have h5 : Measurable fun q : ((E κ × Z) × E κ') × E ι => f ((x, q.1.2), (q.1.1, q.2)) :=
        hf.comp (by fun_prop)
      have h5' : Measurable (Function.uncurry fun (a : E κ × Z) (u : E κ') => ∫⁻ V, f ((x, u), (a, V))
          ∂(N (mv (L.P x - Dl (c.hint.C x) (c.hint.Γ x)) s)
            (L.P x - Dl (c.hint.C x) (c.hint.Γ x)))) := h5.lintegral_prod_right'
      dsimp only
      rw [lintegral_lintegral_swap h5'.aemeasurable]
      congr 1 with u
      have h6 : Measurable fun b : (E κ × Z) × E ι => f ((x, u), b) := hf.comp (by fun_prop)
      exact (lintegral_prod _ h6.aemeasurable).symm
    · filter_upwards [same u, g4 u] with x' h e
      rw [Kernel.prod_apply, L.slotLaw_same s (h _), post_apply, e]; rfl

lemma Call.small_reveal {U : Type} [MeasurableSpace U] (η : Kernel X U) [IsMarkovKernel η] {x : X}
    (keep : ∀ z, ∀ᵐ x' ∂(c.afterReveal (x, z)), ¬ L.live (c.slot x) x' ∧ η x' = η x) :
    Within 1 (c.reveal L U ∘ₘ ((L.slotLaw s (c.slot x) x).prod (η x)).map (Prod.mk x))
      ((c.afterReveal ∘ₘ (L.slotLaw s (c.slot x) x).map (fun a => (x, a.2))) ⊗ₘ
        (L.slotLaw s (c.slot x) ×ₖ η)) := by
  have hφ : Measurable fun a : E κ × Z => (x, a.2) := by fun_prop
  have : IsProbabilityMeasure ((L.slotLaw s (c.slot x) x).map (fun a => (x, a.2))) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  rw [Call.reveal, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
  refine finish_step c.afterReveal _ (Kernel.const _ ((Measure.dirac L.dflt).prod (η x))) _
    (Within.of_eq ?_) ?_
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hg : Measurable fun p : Sm κ X Z U => ((p.1, p.2.1.2), (L.dflt, p.2.2)) := by fun_prop
    have h1 : Measurable fun p : Sm κ X Z U => f ((p.1, p.2.1.2), (L.dflt, p.2.2)) := hf.comp hg
    have h3 := hf.lintegral_kernel_prod_right'
      (κ := Kernel.const (X × Z) ((Measure.dirac L.dflt).prod (η x)))
    rw [lintegral_map hf hg, lintegral_small x _ _ h1, Measure.lintegral_compProd hf,
      lintegral_map h3 hφ]
    congr 1 with a
    have h4 : Measurable fun b : (E κ × Z) × U => f ((x, a.2), b) := hf.comp (by fun_prop)
    rw [Kernel.const_apply, Measure.dirac_prod, lintegral_map h4 measurable_prodMk_left]
  · filter_upwards [ae_fst_eq _ measurable_fst hφ rfl
      (Filter.Eventually.of_forall fun _ => rfl)] with y hy
    obtain ⟨y1, z⟩ := y
    obtain rfl : y1 = x := hy
    filter_upwards [keep z] with x' h
    rw [Kernel.prod_apply, L.slotLaw_dead s h.1, h.2]; rfl

lemma Call.local_reveal {x : X} (hop : c.op x = 2)
    (h : ∀ z, ∀ᵐ x' ∂(c.afterReveal (x, z)),
      ¬ L.live (c.slot x) x' ∧ L.P x' = L.P x ∧ ∀ i, i ≠ c.slot x → L.Same i x x') :
    c.Local L s 1 x := by
  have hφ : Measurable fun a : E κ × Z => (x, a.2) := by fun_prop
  have : IsProbabilityMeasure ((L.slotLaw s (c.slot x) x).map (fun a => (x, a.2))) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).2 inferInstance
  refine ⟨c.afterReveal ∘ₘ (L.slotLaw s (c.slot x) x).map (fun a => (x, a.2)), inferInstance,
    ?_, ?_, ?_⟩
  · refine Measure.ae_comp_of_ae_ae (L.measurableSet_same x _) ?_
    filter_upwards [ae_fst_eq _ measurable_fst hφ rfl
      (Filter.Eventually.of_forall fun _ => rfl)] with y hy
    obtain ⟨y1, z⟩ := y
    obtain rfl : y1 = x := hy
    filter_upwards [h z] with x' h' using h'.2.2
  · rw [hop]
    exact c.small_reveal L s (unitK X) fun z => (h z).mono fun _ h' => ⟨h'.1, rfl⟩
  · rw [hop]
    exact c.small_reveal L s (post L.P L.hP s) fun z => (h z).mono fun _ h' =>
      ⟨h'.1, by rw [post_apply, post_apply, h'.2.1]⟩

lemma Call.local_withdraw {k : ℝ} (hk : 0 ≤ k) {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) (hhi : hi ≠ ⊤) {x : X}
    (hop : c.op x = 3) (hlive : L.live (c.slot x) x)
    (can : (L.item.lift G).CanWithdraw (fun p => L.π (p.1.1, p.2)) (fun _ => L.P x) k lo hi
      (c.rc L x))
    (h : ∀ᵐ x' ∂(c.afterWithdraw x), ¬ L.live (c.slot x) x' ∧
      L.P x' = L.P x + Dl (L.item.C (c.rc L x).1) (L.item.Γ (c.rc L x).1) ∧
      ∀ i, i ≠ c.slot x → L.Same i x x') : c.Local L s (hi / lo) x := by
  have hd : ∀ {p : X → Prop}, p x → ∀ᵐ y ∂(Measure.dirac x), p y := fun hp => by
    rw [ae_dirac_eq]; exact hp
  refine ⟨c.afterWithdraw ∘ₘ Measure.dirac x, inferInstance, ?_, ?_, ?_⟩
  · exact Measure.ae_comp_of_ae_ae (L.measurableSet_same x _) (hd (h.mono fun _ h' => h'.2.2))
  · rw [hop]
    change Within 1 (c.withdrawReal L ∘ₘ _) _
    rw [Call.withdrawReal, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
    refine finish_step c.afterWithdraw _
      (Kernel.const _ ((Measure.dirac L.dflt).prod (Measure.dirac ()))) _ (Within.of_eq ?_)
      (hd (h.mono fun x' h' => ?_))
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have hg : Measurable fun p : Sm κ X Z Unit => (p.1, (L.dflt, p.2.2)) := by fun_prop
      have h1 : Measurable fun p : Sm κ X Z Unit => f (p.1, (L.dflt, p.2.2)) := hf.comp hg
      have h4 : Measurable fun b : (E κ × Z) × Unit => f (x, b) := hf.comp (by fun_prop)
      rw [lintegral_map hf hg, lintegral_small x _ _ h1, Measure.lintegral_compProd hf,
        lintegral_dirac, Kernel.const_apply, Kernel.const_apply, Measure.dirac_prod_dirac,
        lintegral_dirac' _ h4]
      simp
    · rw [Kernel.prod_apply, L.slotLaw_dead s h'.1]; rfl
  · rw [hop]
    change Within _ (c.withdrawSim L ∘ₘ _) _
    rw [Call.withdrawSim, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
    set r := c.rc L x with hr
    set P'' := L.P x + Dl (L.item.C r.1) (L.item.Γ r.1)
    refine finish_step c.afterWithdraw _
      (Kernel.const _ ((Measure.dirac L.dflt).prod (N (mv P'' s) P''))) _ ?_
      (hd (h.mono fun x' h' => ?_))
    swap
    · rw [Kernel.prod_apply, L.slotLaw_dead s h'.1, post_apply, h'.2.1]; rfl
    have W := (L.item.lift G).withdraw s (π := fun p => L.π (p.1.1, p.2))
      (L.hπ.comp (by fun_prop)) measurable_snd (MeasM.const (L.P x)) hk hlo hhi (Measure.dirac r)
      (by rw [ae_dirac_eq]; exact can)
    have hψ : Measurable fun q : (Rec × G) × E ι => ((x, (L.dflt, q.2)) : Sm κ X Z (E ι)) := by
      fun_prop
    have hφ : Measurable fun y : ((Rec × G) × (E κ × Z)) × E ι => (y.1.1, y.2 +
        aMap ((L.item.lift G).C y.1.1) ((L.item.lift G).Γ y.1.1) y.1.2.1) :=
      Measurable.prodMk (by fun_prop) (measurable_snd.add (measurable_aMap
        ((L.item.lift G).hC.comp (by fun_prop)) ((L.item.lift G).hΓ.comp (by fun_prop))
        (by fun_prop)))
    have W' := W.map hψ
    convert W' using 1
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have h1 : Measurable fun p => f (c.gWithdrawSim L p) := hf.comp (c.measurable_gWithdrawSim L)
      have h2 : Measurable fun q : (Rec × G) × E ι => f (x, (L.dflt, q.2)) := hf.comp hψ
      have h3 : Measurable fun y : ((Rec × G) × (E κ × Z)) × E ι => f (x, (L.dflt, y.2 +
        aMap ((L.item.lift G).C y.1.1) ((L.item.lift G).Γ y.1.1) y.1.2.1)) := h2.comp hφ
      rw [lintegral_map hf (c.measurable_gWithdrawSim L), lintegral_small x _ _ h1,
        lintegral_map hf hψ, lintegral_map h2 hφ, Measure.lintegral_compProd h3,
        Measure.lintegral_compProd h3.lintegral_kernel_prod_right', lintegral_dirac,
        L.slotLaw_live s hlive]
      rfl
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have h2 : Measurable fun q : (Rec × G) × E ι => f (x, (L.dflt, q.2)) := hf.comp hψ
      have h4 : Measurable fun b : (E κ × Z) × E ι => f (x, b) := hf.comp (by fun_prop)
      rw [lintegral_map hf hψ, Measure.lintegral_compProd h2, Measure.lintegral_compProd hf,
        lintegral_dirac, lintegral_dirac, Kernel.const_apply, Measure.dirac_prod,
        lintegral_map h4 measurable_prodMk_left]
      rfl

lemma Call.condOm_sel (x : X) (a : A) (om : G) :
    (c.sel L).st.condOm s (c.sel L).π (c.sel L).hπ ((x, a), om) =
      L.item.condOm s L.π L.hπ (c.mkRec (x, a), om) := by
  refine normW_congr _ _ _ _ ?_ fun _ => rfl
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Step.lintegral_joint _ _ _ hf, Step.lintegral_joint _ _ _ hf]; rfl

noncomputable def Call.afterShown (y : (X × A) × G) : Matrix ι ι ℝ :=
  L.P y.1.1 - Dl ((c.sel L).st.C y.1) ((c.sel L).st.Γ y.1)

lemma Call.measM_afterShown : MeasM (c.afterShown L) :=
  (L.hP.comp (by fun_prop)).sub ((measM_Dl (c.sel L).st.hC (c.sel L).st.hΓ).comp measurable_fst)

lemma Call.local_open {e : ℝ≥0∞} {x : X} (hop : c.op x = 1)
    (pos : mass ((c.sel L).tryReal s) (c.sel L).wReal x ≠ 0)
    (step : Within e
      (((Measure.dirac x ⊗ₘ post L.P L.hP s) ⊗ₘ (c.sel L).openSim L.P L.hP).map (c.sel L).dec)
      ((Measure.dirac x ⊗ₘ (c.sel L).openReal s) ⊗ₘ
        post ((c.sel L).after L.P) ((c.sel L).measM_after L.hP) s))
    (h : ∀ a om, ∀ᵐ x' ∂(c.afterOpen ((x, a), om)), L.live (c.slot x) x' ∧
      L.record (c.slot x) x' = (c.mkRec (x, a), om) ∧
      L.P x' = L.P x - Dl (L.item.C (c.mkRec (x, a))) (L.item.Γ (c.mkRec (x, a))) ∧
      ∀ i, i ≠ c.slot x → L.Same i x x') : c.Local L s e x := by
  set σ := c.sel L with hσ
  let θ : Measure ((X × A) × G) := (Measure.dirac x ⊗ₘ σ.openReal s).map σ.shown
  have : IsProbabilityMeasure θ := (Measure.isProbabilityMeasure_map_iff σ.measurable_shown.aemeasurable).2 inferInstance
  have hθ : ∀ {p : (X × A) × G → Prop}, (∀ a om, p ((x, a), om)) → ∀ᵐ y ∂θ, p y := fun {p} hp => by
    have h0 : ∀ᵐ y ∂(Measure.dirac x ⊗ₘ σ.openReal s), (σ.shown y).1.1 = x := by
      have hs : MeasurableSet {y : X × (A × (E κ × Z)) | (σ.shown y).1.1 = x} :=
        measurable_fst (measurableSet_singleton x)
      rw [Measure.ae_compProd_iff hs, ae_dirac_eq, Filter.eventually_pure]
      exact Filter.Eventually.of_forall fun _ => rfl
    filter_upwards [ae_fst_eq θ (g := fun y => y.1.1) (by fun_prop) σ.measurable_shown rfl h0]
      with y hy
    obtain ⟨⟨y1, a⟩, om⟩ := y
    obtain rfl : y1 = x := hy
    exact hp a om
  have fac := σ.open_factor s (Measure.dirac x) (by rw [ae_dirac_eq]; exact pos)
  have hφ : Measurable fun y : X × (A × (E κ × Z)) => (σ.shown y, y.2.2) :=
    σ.measurable_shown.prodMk (by fun_prop)
  have facI : ∀ {g : ((X × A) × G) × (E κ × Z) → ℝ≥0∞}, Measurable g →
      ∫⁻ y, g (σ.shown (x, y), y.2) ∂(σ.openReal s x) =
        ∫⁻ y, ∫⁻ w, g (y, w) ∂(σ.st.condOm s σ.π σ.hπ y) ∂θ := fun {g} hg => by
    have e1 := congrArg (fun μ => ∫⁻ q, g q ∂μ) fac
    have h1 : Measurable fun y : X × (A × (E κ × Z)) => g (σ.shown y, y.2.2) := hg.comp hφ
    rw [lintegral_map hg hφ, Measure.lintegral_compProd h1, lintegral_dirac,
      Measure.lintegral_compProd hg] at e1
    exact e1
  refine ⟨c.afterOpen ∘ₘ θ, inferInstance, ?_, ?_, ?_⟩
  · exact Measure.ae_comp_of_ae_ae (L.measurableSet_same x _)
      (hθ fun a om => (h a om).mono fun _ h' => h'.2.2.2)
  · rw [hop]
    change Within 1 (c.openReal L s ∘ₘ _) _
    rw [Call.openReal, ← Measure.comp_assoc, inner_comp _ (c.measurable_gOpenReal L)]
    refine finish_step c.afterOpen θ (σ.st.condOm s σ.π σ.hπ ×ₖ unitK _) _ (Within.of_eq ?_)
      (hθ fun a om => (h a om).mono fun x' h' => ?_)
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have h1 : Measurable fun q => f (c.gOpenReal L q) := hf.comp (c.measurable_gOpenReal L)
      have h2 := h1.lintegral_kernel_prod_right'
        (κ := (σ.openReal s).comap (Prod.fst : Sm κ X Z Unit → X) measurable_fst)
      have h3 : Measurable fun q : ((X × A) × G) × (E κ × Z) => f (q.1, (q.2, ())) :=
        hf.comp (by fun_prop)
      rw [lintegral_map hf (c.measurable_gOpenReal L), Measure.lintegral_compProd h1,
        lintegral_map h2 measurable_prodMk_left, Measure.lintegral_compProd hf]
      refine (lintegral_congr (g := fun _ => ∫⁻ y, ∫⁻ w, f (y, (w, ()))
        ∂(σ.st.condOm s σ.π σ.hπ y) ∂θ) fun _ => facI h3).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
      congr 1 with y
      have h4 : Measurable fun b : (E κ × Z) × Unit => f (y, b) := hf.comp (by fun_prop)
      rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_dirac,
        lintegral_map h4 (by fun_prop)]
    · rw [Kernel.prod_apply, Kernel.prod_apply, L.slotLaw_live s h'.1, h'.2.1, c.condOm_sel]; rfl
  · rw [hop]
    change Within _ (c.openSim L ∘ₘ _) _
    rw [Call.openSim, ← Measure.comp_assoc, inner_comp _ (c.measurable_gOpenSim L)]
    refine finish_step c.afterOpen θ
      (σ.st.condOm s σ.π σ.hπ ×ₖ post (c.afterShown L) (c.measM_afterShown L) s) _ ?_
      (hθ fun a om => (h a om).mono fun x' h' => ?_)
    swap
    · rw [Kernel.prod_apply, Kernel.prod_apply, L.slotLaw_live s h'.1, h'.2.1, c.condOm_sel,
        post_apply, post_apply, h'.2.2.1]; rfl
    have hψ : Measurable fun q : (X × (A × (E κ × Z))) × E ι => (σ.shown q.1, (q.1.2.2, q.2)) :=
      (σ.measurable_shown.comp measurable_fst).prodMk (by fun_prop)
    convert step.map hψ using 1
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have h1 : Measurable fun q => f (c.gOpenSim L q) := hf.comp (c.measurable_gOpenSim L)
      have h2 := h1.lintegral_kernel_prod_right' (κ := (σ.openSim L.P L.hP).comap
        (fun p : Sm κ X Z (E ι) => (p.1, p.2.2)) (by fun_prop))
      have h3 : Measurable fun q : (X × (A × (E κ × Z))) × E ι =>
          f (σ.shown q.1, (q.1.2.2, q.2)) := hf.comp hψ
      have h4 : Measurable fun y => f (σ.shown (σ.dec y).1, ((σ.dec y).1.2.2, (σ.dec y).2)) :=
        h3.comp σ.measurable_dec
      rw [lintegral_map hf (c.measurable_gOpenSim L), Measure.lintegral_compProd h1,
        lintegral_small x _ _ h2, lintegral_map hf hψ, lintegral_map h3 σ.measurable_dec,
        Measure.lintegral_compProd h4, Measure.lintegral_compProd h4.lintegral_kernel_prod_right',
        lintegral_dirac]
      refine (lintegral_congr (g := fun _ => ∫⁻ V, ∫⁻ y,
        f (σ.shown (σ.dec ((x, V), y)).1, ((σ.dec ((x, V), y)).1.2.2, (σ.dec ((x, V), y)).2))
          ∂(σ.openSim L.P L.hP (x, V)) ∂(post L.P L.hP s x)) fun _ => rfl).trans ?_
      rw [lintegral_const, measure_univ, mul_one]
    · refine Measure.ext_of_lintegral _ fun f hf => ?_
      have h3 : Measurable fun q : (X × (A × (E κ × Z))) × E ι =>
          f (σ.shown q.1, (q.1.2.2, q.2)) := hf.comp hψ
      have h5 : Measurable fun q : (((X × A) × G) × (E κ × Z)) × E ι =>
          f (q.1.1, (q.1.2, q.2)) := hf.comp (by fun_prop)
      have h6 := h5.lintegral_kernel_prod_right'
        (κ := (post (c.afterShown L) (c.measM_afterShown L) s).comap
          (Prod.fst : ((X × A) × G) × (E κ × Z) → _) measurable_fst)
      rw [lintegral_map hf hψ, Measure.lintegral_compProd h3,
        Measure.lintegral_compProd h3.lintegral_kernel_prod_right', lintegral_dirac,
        Measure.lintegral_compProd hf]
      refine Eq.trans ?_ (facI h6).symm
      congr 1 with y
      have h7 : Measurable fun b : (E κ × Z) × E ι => f (y, b) := hf.comp (by fun_prop)
      rw [Kernel.prod_apply, lintegral_prod _ h7.aemeasurable]
      rfl

lemma Call.Local.mono {e e' : ℝ≥0∞} {x : X} (h : c.Local L s e x) (he : e ≤ e') :
    c.Local L s e' x :=
  let ⟨ρ, h1, h2, h3, h4⟩ := h
  ⟨ρ, h1, h2, h3, h4.mono he⟩

lemma Call.local_of_req {k : ℝ} (hk : 0 ≤ k) {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) (hlh : lo ≤ hi)
    (hhi : hi ≠ ⊤) {x : X} (req : c.Req L k lo hi x) : c.Local L s (hi / lo) x := by
  have h1 : 1 ≤ hi / lo := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hlo) (Or.inr hhi), one_mul]; exact hlh
  obtain ⟨r0, r1, r2, r3⟩ := req
  have hd : ∀ {p : X → Prop}, p x → ∀ᵐ y ∂(Measure.dirac x), p y := fun hp => by
    rw [ae_dirac_eq]; exact hp
  rcases (by omega : c.op x = 0 ∨ c.op x = 1 ∨ c.op x = 2 ∨ c.op x = 3) with h | h | h | h
  · exact (c.local_hint L s h (r0 h).1 (r0 h).2).mono L c s h1
  · rcases (r1 h).1 with can | can
    · exact c.local_open L s h ((c.sel L).mass_real_ne_zero s hk hlo can)
        ((c.sel L).open_step s L.hP hk hlo hlh hhi _ (hd can)) (r1 h).2
    · refine c.local_open L s h ?_
        ((Within.of_eq ((c.sel L).open_step_exact s L.hP _ (hd can))).mono h1) (r1 h).2
      rw [(c.sel L).mass_real_one s fun a => (can.2 a).1]; exact one_ne_zero
  · exact (c.local_reveal L s h (r2 h).2).mono L c s h1
  · exact c.local_withdraw L s hk hlo hhi h (r3 h).1 (r3 h).2.1 (r3 h).2.2

noncomputable def initReal (ν : Measure X) : Measure (X × ((J → E κ × Z) × Unit)) :=
  ν.map fun x => (x, (fun _ => L.dflt, ()))

noncomputable def initSim (ν : Measure X) (γ : Measure (E ι)) :
    Measure (X × ((J → E κ × Z) × E ι)) :=
  (ν.prod γ).map fun p => (p.1, (fun _ => L.dflt, p.2))

lemma piK_dead {x : X} (h : ∀ j, ¬ L.live j x) :
    piK (L.slotLaw s) x = Measure.dirac fun _ => L.dflt := by
  rw [piK_apply]
  refine Measure.pi_eq fun t ht => ?_
  simp only [L.slotLaw_dead s (h _)]
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi ht)]
  by_cases hm : ∀ j, L.dflt ∈ t j
  · rw [Set.indicator_of_mem (by simpa using hm)]
    simp [Measure.dirac_apply' _ (ht _), hm]
  · rw [Set.indicator_of_notMem (by simpa using hm)]
    push Not at hm
    obtain ⟨j, hj⟩ := hm
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Measure.dirac_apply' _ (ht _), hj])).symm

lemma init_eq {U : Type} [MeasurableSpace U] (η : Kernel X U) [IsMarkovKernel η] (ν : Measure X)
    [IsProbabilityMeasure ν] (γ : Measure U) [IsProbabilityMeasure γ]
    (h0 : ∀ᵐ x ∂ν, (∀ j, ¬ L.live j x) ∧ η x = γ) :
    (ν.prod γ).map (fun p => (p.1, ((fun _ => L.dflt : J → E κ × Z), p.2))) =
      ν ⊗ₘ fibre (L.slotLaw s) η := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun p : X × U => (p.1, ((fun _ => L.dflt : J → E κ × Z), p.2)) := by fun_prop
  have h1 : Measurable fun p : X × U => f (p.1, ((fun _ => L.dflt : J → E κ × Z), p.2)) := hf.comp hg
  rw [lintegral_map hf hg, lintegral_prod _ h1.aemeasurable, Measure.lintegral_compProd hf]
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with x hx
  have h2 : Measurable fun b : (J → E κ × Z) × U => f (x, b) := hf.comp measurable_prodMk_left
  rw [fibre, Kernel.prod_apply, piK_dead L s hx.1, hx.2, Measure.dirac_prod,
    lintegral_map h2 measurable_prodMk_left]

noncomputable def Call.viewK : Kernel X X :=
  (c.real L s ∘ₖ (Kernel.id ×ₖ fibre (L.slotLaw s) (unitK X))).fst
instance : IsMarkovKernel (c.viewK L s) := by unfold Call.viewK; infer_instance

lemma Call.big_of_local {e : ℝ≥0∞} {x : X} (h : c.Local L s e x) :
    Within 1 (c.real L s ∘ₘ (fibre (L.slotLaw s) (unitK X) x).map (Prod.mk x))
        (c.viewK L s x ⊗ₘ fibre (L.slotLaw s) (unitK X)) ∧
      Within e (c.sim L ∘ₘ (fibre (L.slotLaw s) (post L.P L.hP s) x).map (Prod.mk x))
        (c.viewK L s x ⊗ₘ fibre (L.slotLaw s) (post L.P L.hP s)) := by
  obtain ⟨ρ, hρ, fr, h1, h2⟩ := h
  have fr' : ∀ᵐ x' ∂ρ, ∀ i, i ≠ c.slot x → L.slotLaw s i x' = L.slotLaw s i x :=
    fr.mono fun _ hx i hi => L.slotLaw_same s (hx i hi)
  have b1 := frame_rule c.slot c.hslot (select c.op c.hop (c.realOps L s)) (L.slotLaw s) (unitK X) x
    ρ fr' (by rw [select_comp]; exact h1)
  have b2 := frame_rule c.slot c.hslot (select c.op c.hop (c.simOps L)) (L.slotLaw s)
    (post L.P L.hP s) x ρ fr' (by rw [select_comp]; exact h2)
  have e : c.viewK L s x = ρ := by
    have := congrArg Measure.fst b1.eq_of_one
    rw [Measure.fst_compProd] at this
    rw [← this, Call.viewK, Kernel.fst_apply, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod]
    rfl
  rw [e]
  exact ⟨b1, b2⟩

theorem machine_within (c : ℕ → Call ι κ' X A Z Rec G J) (s : E ι) {k : ℝ} (hk : 0 ≤ k) {lo hi : ℝ≥0∞}
    (hlo : lo ≠ 0) (hlh : lo ≤ hi) (hhi : hi ≠ ⊤) {P₀ : Matrix ι ι ℝ} (ν : Measure X)
    [IsProbabilityMeasure ν] (h0 : ∀ᵐ x ∂ν, (∀ j, ¬ L.live j x) ∧ L.P x = P₀)
    (req : ∀ n, ∀ᵐ x ∂(run (fun n => (c n).real L s) (initReal L ν) n).fst, (c n).Req L k lo hi x)
    (n : ℕ) :
    Within ((hi / lo) ^ n)
      (run (fun n => (c n).sim L) (initSim L ν (N (mv P₀ s) P₀)) n).fst
      (run (fun n => (c n).real L s) (initReal L ν) n).fst := by
  have i1 : initReal L ν = ν ⊗ₘ fibre (L.slotLaw s) (unitK X) := by
    rw [← init_eq L s (unitK X) ν (Measure.dirac ()) (h0.mono fun _ h => ⟨h.1, rfl⟩),
      Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have i2 : initSim L ν (N (mv P₀ s) P₀) = ν ⊗ₘ fibre (L.slotLaw s) (post L.P L.hP s) :=
    init_eq L s _ ν _ (h0.mono fun _ h => ⟨h.1, by rw [post_apply, h.2]⟩)
  have real : ∀ n, run (fun n => (c n).real L s) (initReal L ν) n =
      run (fun n => (c n).viewK L s) ν n ⊗ₘ fibre (L.slotLaw s) (unitK X) := by
    intro n
    induction n with
    | zero => exact i1
    | succ n ih =>
      have rq := req n
      rw [ih, Measure.fst_compProd] at rq
      rw [run, run, ih, comp_compProd_eq_bind, comp_compProd_eq_bind']
      refine Measure.bind_congr_right ?_
      filter_upwards [rq] with x hx
      rw [Kernel.comp_apply, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply,
        Measure.dirac_prod, ← Measure.compProd_eq_comp_prod]
      exact ((c n).big_of_local L s ((c n).local_of_req L s hk hlo hlh hhi hx)).1.eq_of_one
  have sim := run_within (fun n => (c n).viewK L s) (fun n => (c n).sim L)
    (fibre (L.slotLaw s) (post L.P L.hP s)) (hi / lo) ν (fun n => by
      have rq := req n
      rw [real n, Measure.fst_compProd] at rq
      filter_upwards [rq] with x hx
      exact ((c n).big_of_local L s ((c n).local_of_req L s hk hlo hlh hhi hx)).2) n
  have := sim.map measurable_fst
  rw [i2, real n, Measure.fst_compProd]
  rw [← Measure.fst, ← Measure.fst, Measure.fst_compProd] at this
  exact this

end AdaptiveHints.Proof
