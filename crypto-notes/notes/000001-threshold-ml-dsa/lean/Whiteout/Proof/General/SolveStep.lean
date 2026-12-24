import Whiteout.Proof.General.FreshPoint
import Whiteout.Statement.Simulator.Capped
/-! # One call of the simulator, spelled out -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Solve
open AdaptiveHints.Proof

lemma lintegral_par_inner {S Y₀ A B X : Type} [MeasurableSpace S] [MeasurableSpace Y₀]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] (K : Kernel A X) [IsMarkovKernel K]
    (D : Kernel S Y₀) [IsMarkovKernel D] {g : S × Y₀ → A × B} (hg : Measurable g) (p : S)
    {f : X × B → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(((K ∥ₖ Kernel.id) ∘ₖ inner D g) p) =
      ∫⁻ y, ∫⁻ x', f (x', (g (p, y)).2) ∂(K (g (p, y)).1) ∂(D p) := by
  have h1 : Measurable fun r : A × B => ∫⁻ q, f q ∂((K ∥ₖ (Kernel.id : Kernel B B)) r) :=
    hf.lintegral_kernel
  rw [Kernel.lintegral_comp _ _ _ hf, AdaptiveHints.Proof.inner, Kernel.lintegral_map _ hg _ h1,
    Kernel.lintegral_id_prod (f := fun a => ∫⁻ q, f q ∂((K ∥ₖ (Kernel.id : Kernel B B)) (g a)))
      (h1.comp hg)]
  refine lintegral_congr fun y => ?_
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac,
    lintegral_map hf (by fun_prop)]

lemma lintegral_par_det {S A B X : Type} [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X] (K : Kernel A X) [IsMarkovKernel K]
    {g : S → A × B} (hg : Measurable g) (p : S) {f : X × B → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(((K ∥ₖ Kernel.id) ∘ₖ Kernel.deterministic g hg) p) =
      ∫⁻ x', f (x', (g p).2) ∂(K (g p).1) := by
  rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, Kernel.parallelComp_apply,
    Kernel.id_apply, Measure.prod_dirac, lintegral_map hf (by fun_prop)]

variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w)

lemma lintegral_K (x : X4 τ) (v : τ.Ct → E τ.κ × τ.Z) (V : E τ.κ) {f : X4 τ × Hid τ → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q, f q ∂(K 𝒜 H (x, (v, V))) =
      ∫⁻ q, f (q.1, (Function.update v (x.1.slot P 𝒜) q.2.1, q.2.2))
        ∂((call 𝒜 L).simOps (layout H) (x.1.op P 𝒜) (x, (v (x.1.slot P 𝒜), V))) := by
  rw [K, Call.sim, lintegral_liftSlot _ _ _ _ _ _ hf]
  rfl

lemma measurable_wb (v : τ.Ct → E τ.κ × τ.Z) (j : τ.Ct) :
    Measurable fun q : X4 τ × ((E τ.κ × τ.Z) × E τ.κ) =>
      ((q.1, (Function.update v j q.2.1, q.2.2)) : X4 τ × Hid τ) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk
    (measurable_update_at (j := fun _ => j) measurable_const measurable_const (by fun_prop))
    (by fun_prop))

lemma K_plain (x : X4 τ) (hid : Hid τ) (h : x.1.op P 𝒜 = 0) :
    K 𝒜 H (x, hid) = (plainX P 𝒜 x).toMeasure.map fun x' => (x', hid) := by
  obtain ⟨v, V⟩ := hid
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_K 𝒜 H x v V hf, h, lintegral_map hf (by fun_prop)]
  change ∫⁻ q, _ ∂((call 𝒜 L).hintSim (layout H) _) = _
  rw [Call.hintSim, lintegral_par_inner _ _ (call 𝒜 L).measurable_gHintSim _
    (f := fun q => f (q.1, (Function.update v (x.1.slot P 𝒜) q.2.1, q.2.2)))
    (hf.comp (measurable_wb v _))]
  have : ∀ u : E (Fin 0), aMap (0 : Matrix (Fin 0) τ.κ ℝ) (1 : Matrix (Fin 0) (Fin 0) ℝ) u = 0 := by
    intro u; ext i; simp [aMap]
  simp only [Call.gHintSim, call, this, sub_zero, Function.update_eq_self, Kernel.comap_apply]
  rw [lintegral_const, measure_univ, mul_one]
  rfl

def Good (y y' : Y4 τ) : Prop :=
  y'.b.view.1 = y.b.view.1 ∧ ∀ tab, FreshPoint.Inv (y, tab) → FreshPoint.Inv (y', tab)

lemma good_openY (y : Y4 τ) (a : Aux τ) (om : τ.G) : Good y (openY 𝒜 L y a om) := by
  unfold openY
  split
  · exact ⟨rfl, fun tab I => FreshPoint.inv_afterOpen P I _ _ _ _ _⟩
  · exact ⟨rfl, fun _ I => I⟩

lemma afterOpen_eq (y : Y4 τ) (tab : Tab τ) (a : Aux τ) (om : τ.G) :
    (call 𝒜 L).afterOpen (((y, tab), a), om) = Measure.dirac (openY 𝒜 L y a om, tab) := by
  simp only [call, Kernel.deterministic_apply, openY]
  congr 1
  split <;> rename_i h <;> simp only [h]

lemma openSim_tab (y : Y4 τ) (tab tab' : Tab τ) (V : E τ.κ) :
    ((call 𝒜 L).sel (layout H)).openSim (layout H).P (layout H).hP ((y, tab), V) =
      ((call 𝒜 L).sel (layout H)).openSim (layout H).P (layout H).hP ((y, tab'), V) := by
  unfold Sel.openSim
  refine normW_congr _ _ _ _ ?_ fun _ => rfl
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Sel.lintegral_trySim _ _ _ _ _ hf, Sel.lintegral_trySim _ _ _ _ _ hf]
  rfl

lemma K_nonplain (y : Y4 τ) (hid : Hid τ) (h : y.op P 𝒜 ≠ 0) :
    ∃ (m : Measure (Aux τ × (E τ.κ × τ.Z))) (F : Aux τ × (E τ.κ × τ.Z) → Y4 τ × Hid τ),
      IsProbabilityMeasure m ∧ Measurable F ∧
      (∀ tab, K 𝒜 H ((y, tab), hid) = m.map fun q => (((F q).1, tab), (F q).2)) ∧
      ∀ q, Good y (F q).1 := by
  obtain ⟨v, V⟩ := hid
  have hcase : y.op P 𝒜 = 1 ∨ y.op P 𝒜 = 2 ∨ y.op P 𝒜 = 3 := by
    revert h; generalize y.op P 𝒜 = k; intro h; fin_cases k <;> simp_all
  rcases hcase with h | h | h
  · let r : Aux τ → Rec τ := fun a =>
      (y.chal P L.fit (y.slot P 𝒜) a.1 a.2, y.b.view.1.1, y.slot P 𝒜)
    let F : Aux τ × (E τ.κ × τ.Z) → Y4 τ × Hid τ := fun q =>
      (openY 𝒜 L y q.1 (P.Abar q.2.2 - P.cGO (r q.1)),
        (Function.update v (y.slot P 𝒜) q.2,
          V - aMap ((P.CzO (r q.1).1).map (Int.cast : ℤ → ℝ)) (L.Γ (y.slot P 𝒜)) q.2.1))
    have hF : Measurable F := by
      refine Measurable.prodMk ?_ (Measurable.prodMk
        (measurable_update_at (j := fun _ => y.slot P 𝒜) measurable_const measurable_const
          measurable_snd) (measurable_const.sub (measurable_aMap ?_ (MeasM.const _) (by fun_prop))))
      · exact (measurable_of_countable fun p : Aux τ × τ.Z =>
          openY 𝒜 L y p.1 (P.Abar p.2 - P.cGO (r p.1))).comp
          (measurable_fst.prodMk measurable_snd.snd)
      · intro i j
        exact (measurable_of_countable fun a : Aux τ =>
          ((P.CzO (r a).1).map (Int.cast : ℤ → ℝ)) i j).comp measurable_fst
    refine ⟨((call 𝒜 L).sel (layout H)).openSim (layout H).P (layout H).hP ((y, fun _ => none), V), F,
      inferInstance, hF, fun tab => ?_, fun q => good_openY 𝒜 y _ _⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_K 𝒜 H (y, tab) v V hf, lintegral_map hf (by fun_prop)]
    dsimp only
    rw [h]
    change ∫⁻ q, _ ∂((call 𝒜 L).openSim (layout H) _) = _
    rw [Call.openSim, lintegral_par_inner _ _ ((call 𝒜 L).measurable_gOpenSim (layout H)) _
      (f := fun q : X4 τ × ((E τ.κ × τ.Z) × E τ.κ) =>
        f (q.1, (Function.update v (y.slot P 𝒜) q.2.1, q.2.2)))
      (hf.comp (measurable_wb v _)), Kernel.comap_apply, openSim_tab 𝒜 H y tab fun _ => none]
    refine lintegral_congr fun q => ?_
    have e : ((call 𝒜 L).gOpenSim (layout H) (((y, tab), (v (y.slot P 𝒜), V)), q)).1 =
        (((y, tab), q.1), P.Abar q.2.2 - P.cGO (r q.1)) := rfl
    rw [e, afterOpen_eq, lintegral_dirac]
    rfl
  · refine ⟨Measure.dirac ((none, fun _ => Classical.arbitrary _), (0, 0)), fun _ =>
      (y.afterReveal P 𝒜 (v (y.slot P 𝒜)).2, (Function.update v (y.slot P 𝒜) (0, 0), V)),
      inferInstance, measurable_const, fun tab => ?_,
      fun _ => ⟨FreshPoint.pub_afterReveal P 𝒜 _ _, fun tab I => FreshPoint.inv_afterReveal P 𝒜 I _⟩⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_K 𝒜 H (y, tab) v V hf, lintegral_map hf measurable_const]
    dsimp only
    rw [h]
    change ∫⁻ q, _ ∂((call 𝒜 L).reveal (layout H) (E τ.κ) _) = _
    rw [Call.reveal, lintegral_par_det _ _ _
      (f := fun q : X4 τ × ((E τ.κ × τ.Z) × E τ.κ) =>
        f (q.1, (Function.update v (y.slot P 𝒜) q.2.1, q.2.2)))
      (hf.comp (measurable_wb v _))]
    simp only [call, Kernel.deterministic_apply, lintegral_dirac, lintegral_const, measure_univ,
      mul_one]
    rfl
  · refine ⟨Measure.dirac ((none, fun _ => Classical.arbitrary _), (0, 0)), fun _ =>
      (y.afterWithdraw P 𝒜, (Function.update v (y.slot P 𝒜) (0, 0),
        V + aMap ((P.CzO (y.rcd (y.slot P 𝒜)).1).map (Int.cast : ℤ → ℝ)) (L.Γ (y.slot P 𝒜)) (v (y.slot P 𝒜)).1)),
      inferInstance, measurable_const, fun tab => ?_,
      fun _ => ⟨FreshPoint.pub_afterWithdraw P 𝒜 _, fun tab I => FreshPoint.inv_afterWithdraw P 𝒜 I⟩⟩
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_K 𝒜 H (y, tab) v V hf, lintegral_map hf measurable_const]
    dsimp only
    rw [h]
    change ∫⁻ q, _ ∂((call 𝒜 L).withdrawSim (layout H) _) = _
    rw [Call.withdrawSim, lintegral_par_det _ _ _
      (f := fun q : X4 τ × ((E τ.κ × τ.Z) × E τ.κ) =>
        f (q.1, (Function.update v (y.slot P 𝒜) q.2.1, q.2.2)))
      (hf.comp (measurable_wb v _))]
    simp only [call, Kernel.deterministic_apply, lintegral_dirac, lintegral_const, measure_univ,
      mul_one]
    rfl

end Whiteout.General.Solve
