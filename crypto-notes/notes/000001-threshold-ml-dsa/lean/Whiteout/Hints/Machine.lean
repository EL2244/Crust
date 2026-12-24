import Whiteout.Statement.Simulator.Machine
/-! # The real hint machine and its requirements -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
variable {X A Z Rec : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace Rec]
  [MeasurableSingletonClass Rec]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable {J : Type} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable (L : Layout ι κ X Z Rec G J) (c : Call ι κ' X A Z Rec G J)

lemma inner_comp {S Y₀ Y : Type} [MeasurableSpace S] [MeasurableSpace Y₀] [MeasurableSpace Y]
    (D : Kernel S Y₀) [IsMarkovKernel D] {g : S × Y₀ → Y} (hg : Measurable g) (μ : Measure S)
    [SFinite μ] : inner D g ∘ₘ μ = (μ ⊗ₘ D).map g := by
  rw [inner, Measure.compProd_eq_comp_prod, Measure.map_comp _ _ hg]
def gHintReal (q : Sm κ X Z Unit × E κ') : (X × E κ') × ((E κ × Z) × Unit) := ((q.1.1, q.2), q.1.2)

lemma measurable_gHintReal : Measurable (gHintReal : Sm κ X Z Unit × E κ' → _) := by
  unfold gHintReal; fun_prop

noncomputable def Call.hintReal (s : E ι) : Kernel (Sm κ X Z Unit) (Sm κ X Z Unit) :=
  (c.hint.K ∥ₖ Kernel.id) ∘ₖ inner
    ((gaussK (fun h => mv (c.hint.C h) s) c.hint.Γ (measurable_mv c.hint.hC measurable_const)
      c.hint.hΓ).comap Prod.fst measurable_fst) gHintReal

noncomputable def Call.gOpenReal (q : Sm κ X Z Unit × (A × (E κ × Z))) :
    ((X × A) × G) × ((E κ × Z) × Unit) := ((c.sel L).shown (q.1.1, q.2), (q.2.2, ()))

lemma Call.measurable_gOpenReal : Measurable (c.gOpenReal L) :=
  Measurable.prodMk ((c.sel L).measurable_shown.comp (by fun_prop)) (by fun_prop)

noncomputable def Call.openReal (s : E ι) : Kernel (Sm κ X Z Unit) (Sm κ X Z Unit) :=
  (c.afterOpen ∥ₖ Kernel.id) ∘ₖ inner (((c.sel L).openReal s).comap Prod.fst measurable_fst)
    (c.gOpenReal L)

noncomputable def Call.withdrawReal : Kernel (Sm κ X Z Unit) (Sm κ X Z Unit) :=
  (c.afterWithdraw ∥ₖ Kernel.id) ∘ₖ Kernel.deterministic
    (fun p : Sm κ X Z Unit => (p.1, (L.dflt, p.2.2))) (by fun_prop)

instance (s : E ι) : IsMarkovKernel (c.hintReal (κ := κ) s) := by
  have := inner_markov ((gaussK (fun h => mv (c.hint.C h) s) c.hint.Γ
    (measurable_mv c.hint.hC measurable_const) c.hint.hΓ).comap
      (Prod.fst : Sm κ X Z Unit → X) measurable_fst) measurable_gHintReal
  unfold Call.hintReal; infer_instance

instance (s : E ι) : IsMarkovKernel (c.openReal L s) := by
  have := inner_markov (((c.sel L).openReal s).comap (Prod.fst : Sm κ X Z Unit → X) measurable_fst)
    (c.measurable_gOpenReal L)
  unfold Call.openReal; infer_instance
instance : IsMarkovKernel (c.withdrawReal L) := by unfold Call.withdrawReal; infer_instance

lemma select_comp {B Y : Type} [MeasurableSpace B] [MeasurableSpace Y] (op : X → Fin 4)
    (hop : Measurable op) (T : Fin 4 → Kernel (X × B) Y) (x : X) (μ : Measure B) :
    select op hop T ∘ₘ μ.map (Prod.mk x) = T (op x) ∘ₘ μ.map (Prod.mk x) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map hf.lintegral_kernel measurable_prodMk_left,
    lintegral_map hf.lintegral_kernel measurable_prodMk_left]
  rfl

noncomputable def Call.realOps (s : E ι) : Fin 4 → Kernel (Sm κ X Z Unit) (Sm κ X Z Unit) :=
  ![c.hintReal s, c.openReal L s, c.reveal L Unit, c.withdrawReal L]

instance (s : E ι) (i : Fin 4) : IsMarkovKernel (c.realOps L s i) := by
  fin_cases i <;> simp only [Call.realOps] <;> first | infer_instance | (simp; infer_instance)

noncomputable def Call.real (s : E ι) :
    Kernel (X × ((J → E κ × Z) × Unit)) (X × ((J → E κ × Z) × Unit)) :=
  liftSlot c.slot c.hslot (select c.op c.hop (c.realOps L s))
instance (s : E ι) : IsMarkovKernel (c.real L s) := by unfold Call.real; infer_instance
def Layout.Same (i : J) (x x' : X) : Prop := (L.live i x' ↔ L.live i x) ∧ L.record i x' = L.record i x

def Call.CanOpenC (x : X) : Prop :=
  (L.P x).PosDef ∧ ∀ a, (∀ om, c.acc.w ((x, a), om) = 1) ∧
    (L.item.Γ (c.mkRec (x, a))).PosDef ∧
    (L.P x - Dl (L.item.C (c.mkRec (x, a))) (L.item.Γ (c.mkRec (x, a)))).PosSemidef

def Call.Req (k : ℝ) (lo hi : ℝ≥0∞) (x : X) : Prop :=
  (c.op x = 0 → c.hint.Good L.P L.P x ∧ ∀ u, ∀ᵐ x' ∂(c.hint.K (x, u)), ∀ i, L.Same i x x') ∧
  (c.op x = 1 → ((c.sel L).CanOpen L.P k lo hi x ∨ c.CanOpenC L x) ∧
    ∀ a om, ∀ᵐ x' ∂(c.afterOpen ((x, a), om)), L.live (c.slot x) x' ∧
      L.record (c.slot x) x' = (c.mkRec (x, a), om) ∧
      L.P x' = L.P x - Dl (L.item.C (c.mkRec (x, a))) (L.item.Γ (c.mkRec (x, a))) ∧
      ∀ i, i ≠ c.slot x → L.Same i x x') ∧
  (c.op x = 2 → L.live (c.slot x) x ∧ ∀ z, ∀ᵐ x' ∂(c.afterReveal (x, z)),
      ¬ L.live (c.slot x) x' ∧ L.P x' = L.P x ∧ ∀ i, i ≠ c.slot x → L.Same i x x') ∧
  (c.op x = 3 → L.live (c.slot x) x ∧
    (L.item.lift G).CanWithdraw (fun p => L.π (p.1.1, p.2)) (fun _ => L.P x) k lo hi (c.rc L x) ∧
    ∀ᵐ x' ∂(c.afterWithdraw x), ¬ L.live (c.slot x) x' ∧
      L.P x' = L.P x + Dl (L.item.C (c.rc L x).1) (L.item.Γ (c.rc L x).1) ∧
      ∀ i, i ≠ c.slot x → L.Same i x x')

noncomputable def Layout.slotLaw (s : E ι) (j : J) : Kernel X (E κ × Z) :=
  Kernel.piecewise (L.hlive j) ((L.item.condOm s L.π L.hπ).comap (L.record j) (L.hrecord j))
    (Kernel.const X (Measure.dirac L.dflt))

instance (s : E ι) (j : J) : IsMarkovKernel (L.slotLaw s j) := by
  unfold Layout.slotLaw; infer_instance

lemma Layout.slotLaw_live (s : E ι) {j : J} {x : X} (h : L.live j x) :
    L.slotLaw s j x = L.item.condOm s L.π L.hπ (L.record j x) := by
  rw [Layout.slotLaw, Kernel.piecewise_apply, if_pos (by exact h)]; rfl

lemma Layout.slotLaw_dead (s : E ι) {j : J} {x : X} (h : ¬ L.live j x) :
    L.slotLaw s j x = Measure.dirac L.dflt := by
  rw [Layout.slotLaw, Kernel.piecewise_apply, if_neg (by exact h)]; rfl

lemma Layout.slotLaw_same (s : E ι) {j : J} {x x' : X} (h : L.Same j x x') :
    L.slotLaw s j x' = L.slotLaw s j x := by
  by_cases hl : L.live j x
  · rw [L.slotLaw_live s hl, L.slotLaw_live s (h.1.2 hl), h.2]
  · rw [L.slotLaw_dead s hl, L.slotLaw_dead s (fun e => hl (h.1.1 e))]

lemma Layout.measurableSet_same (x : X) (j : J) :
    MeasurableSet {x' | ∀ i, i ≠ j → L.Same i x x'} := by
  have : {x' | ∀ i, i ≠ j → L.Same i x x'} = ⋂ i, ⋂ _ : i ≠ j,
      ({x' | L.live i x' ↔ L.live i x} ∩ L.record i ⁻¹' {L.record i x}) := by
    ext x'; simp [Layout.Same]
  rw [this]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.inter ?_
    (L.hrecord i (measurableSet_singleton _))
  by_cases hl : L.live i x
  · simpa [hl] using L.hlive i
  · have : {x' | L.live i x' ↔ L.live i x} = {x' | L.live i x'}ᶜ := by ext x'; simp [hl]
    rw [this]; exact (L.hlive i).compl

end AdaptiveHints.Proof
