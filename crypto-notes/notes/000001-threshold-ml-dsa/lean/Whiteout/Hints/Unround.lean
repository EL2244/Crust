import Whiteout.Hints.Machine
/-! # The real machine against its continuous form -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

section
variable {X U W W' J S S' H Y Y' : Type} [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSpace W'] [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace S]
  [MeasurableSpace S'] [MeasurableSpace H] [MeasurableSpace Y] [MeasurableSpace Y']

lemma comp_lump (T : Kernel S S) (T' : Kernel S' S') {φ : S → S'} (hφ : Measurable φ)
    (h : ∀ p, (T p).map φ = T' (φ p)) (μ : Measure S) : (T ∘ₘ μ).map φ = T' ∘ₘ μ.map φ := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun p => f (φ p) := hf.comp hφ
  rw [lintegral_map hf hφ, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map hf.lintegral_kernel hφ]
  congr 1 with p
  rw [← h p, lintegral_map hf hφ]

lemma run_lump (T : ℕ → Kernel S S) (T' : ℕ → Kernel S' S') {φ : S → S'} (hφ : Measurable φ)
    (h : ∀ n p, (T n p).map φ = T' n (φ p)) (μ : Measure S) (n : ℕ) :
    (run T μ n).map φ = run T' (μ.map φ) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run, run, comp_lump _ _ hφ (h n), ih]

lemma run_within_same (T T' : ℕ → Kernel S S) (e : ℝ≥0∞) (μ : Measure S)
    (h : ∀ n, ∀ᵐ p ∂(run T' μ n), Within e (T n p) (T' n p)) (n : ℕ) :
    Within (e ^ n) (run T μ n) (run T' μ n) := by
  induction n with
  | zero => exact pow_zero e ▸ Within.refl _
  | succ n ih => rw [pow_succ]; exact Within.comp _ _ ih (h n)

lemma measurable_back (w : J → W) (j : J) :
    Measurable fun q : X × (W × U) => (q.1, (Function.update w j q.2.1, q.2.2)) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk
    (measurable_update_at (w := fun _ => w) (j := fun _ => j) measurable_const measurable_const
      (by fun_prop)) (by fun_prop))

lemma liftSlot_apply (slot : X → J) (hslot : Measurable slot)
    (T : Kernel (X × (W × U)) (X × (W × U))) [IsMarkovKernel T] (x : X) (w : J → W) (v : U) :
    liftSlot slot hslot T (x, (w, v)) = (T (x, (w (slot x), v))).map
      fun q => (q.1, (Function.update w (slot x) q.2.1, q.2.2)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_liftSlot slot hslot T x w v hf, lintegral_map hf (measurable_back w _)]
def mapSmall (g : W → W') (p : X × (W × U)) : X × (W' × U) := (p.1, (g p.2.1, p.2.2))

def mapSlots (g : W → W') (p : X × ((J → W) × U)) : X × ((J → W') × U) :=
  (p.1, (fun j => g (p.2.1 j), p.2.2))

lemma measurable_mapSmall {g : W → W'} (hg : Measurable g) :
    Measurable (mapSmall g : X × (W × U) → _) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk (hg.comp (by fun_prop)) (by fun_prop))

lemma measurable_mapSlots {g : W → W'} (hg : Measurable g) :
    Measurable (mapSlots g : X × ((J → W) × U) → _) :=
  Measurable.prodMk (by fun_prop) (Measurable.prodMk
    (Measurable.of_eval fun j => hg.comp ((measurable_pi_apply j).comp (by fun_prop)))
    (by fun_prop))

lemma liftSlot_lump (slot : X → J) (hslot : Measurable slot)
    (T : Kernel (X × (W × U)) (X × (W × U))) [IsMarkovKernel T]
    (T' : Kernel (X × (W' × U)) (X × (W' × U))) [IsMarkovKernel T'] {g : W → W'} (hg : Measurable g)
    (h : ∀ p, (T p).map (mapSmall g) = T' (mapSmall g p)) (p : X × ((J → W) × U)) :
    (liftSlot slot hslot T p).map (mapSlots g) = liftSlot slot hslot T' (mapSlots g p) := by
  obtain ⟨x, w, v⟩ := p
  have e := h (x, (w (slot x), v))
  change _ = liftSlot slot hslot T' (x, (fun j => g (w j), v))
  rw [liftSlot_apply, liftSlot_apply]
  change _ = (T' (mapSmall g (x, (w (slot x), v)))).map _
  rw [← e, Measure.map_map (measurable_mapSlots hg) (measurable_back w _),
    Measure.map_map (measurable_back _ _) (measurable_mapSmall hg)]
  congr 1
  ext1 q
  simp only [Function.comp, mapSlots, mapSmall, Prod.mk.injEq, true_and, and_true]
  ext j
  exact Function.apply_update (fun _ => g) w (slot x) q.2.1 j

lemma normW_of_mass_zero (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) {h : H}
    (hm : mass T a h = 0) : normW T a h = T h := by
  rw [normW, Kernel.withDensity_apply _ (measurable_normDensity T a)]
  simp only [hm, if_true]
  exact withDensity_one

lemma mass_map (T : Kernel H Y) (a : Wt H Y) (T' : Kernel H Y') (a' : Wt H Y') {g : Y → Y'}
    (hg : Measurable g) {h : H} (hT : T' h = (T h).map g) (hw : ∀ y, a.w (h, y) = a'.w (h, g y)) :
    mass T a h = mass T' a' h := by
  have hw' : Measurable fun y => a'.w (h, y) := a'.meas.comp measurable_prodMk_left
  rw [mass, mass, hT, lintegral_map hw' hg]
  simp only [hw]

lemma normW_map (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) (T' : Kernel H Y')
    [IsMarkovKernel T'] (a' : Wt H Y') {g : Y → Y'} (hg : Measurable g) {h : H}
    (hT : T' h = (T h).map g) (hw : ∀ y, a.w (h, y) = a'.w (h, g y)) :
    (normW T a h).map g = normW T' a' h := by
  have hm := mass_map T a T' a' hg hT hw
  by_cases h0 : mass T a h = 0
  · rw [normW_of_mass_zero T a h0, normW_of_mass_zero T' a' (hm ▸ h0), hT]
  · refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hfg : Measurable fun y => f (g y) := hf.comp hg
    have hw' : Measurable fun y => a'.w (h, y) * f y :=
      (a'.meas.comp measurable_prodMk_left).mul hf
    rw [lintegral_map hf hg, lintegral_normW T a h0 hfg, lintegral_normW T' a' (hm ▸ h0) hf, hm, hT,
      lintegral_map hw' hg]
    simp only [hw]

lemma lintegral_next_inner {B Y₀ : Type} [MeasurableSpace B] [MeasurableSpace Y₀]
    (next : Kernel Y X) [IsMarkovKernel next] (D : Kernel S Y₀) [IsMarkovKernel D]
    {g : S × Y₀ → Y × B} (hg : Measurable g) (p : S) {f : X × B → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂(((next ∥ₖ Kernel.id) ∘ₖ inner D g) p) =
      ∫⁻ y, ∫⁻ x', f (x', (g (p, y)).2) ∂(next (g (p, y)).1) ∂(D p) := by
  have h1 : Measurable fun r => ∫⁻ q, f q ∂((next ∥ₖ (Kernel.id : Kernel B B)) r) :=
    hf.lintegral_kernel
  have h2 : Measurable fun r => ∫⁻ q, f q ∂((next ∥ₖ (Kernel.id : Kernel B B)) (g r)) := h1.comp hg
  rw [Kernel.lintegral_comp _ _ _ hf, inner, Kernel.lintegral_map _ hg _ h1,
    Kernel.lintegral_id_prod h2]
  congr 1 with y
  rw [Kernel.lintegral_parallelComp _ hf]
  congr 1 with x'
  have h3 : Measurable fun d : B => f (x', d) := hf.comp measurable_prodMk_left
  rw [Kernel.id_apply, lintegral_dirac' _ h3]

lemma par_apply {B : Type} [MeasurableSpace B] (next : Kernel Y X) [IsMarkovKernel next]
    (r : Y × B) : (next ∥ₖ (Kernel.id : Kernel B B)) r = (next r.1).map fun x => (x, r.2) := by
  rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_dirac]

lemma next_det_apply {B : Type} [MeasurableSpace B] (next : Kernel Y X) [IsMarkovKernel next]
    {g : S → Y × B} (hg : Measurable g) (p : S) :
    ((next ∥ₖ Kernel.id) ∘ₖ Kernel.deterministic g hg) p =
      (next (g p).1).map fun x => (x, (g p).2) := by
  rw [Kernel.comp_deterministic_eq_comap, Kernel.comap_apply, par_apply]

end
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] [DecidableEq ι] [DecidableEq κ] [DecidableEq κ']
variable {X A Z Rec : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Z] [MeasurableSpace Rec]
  [MeasurableSingletonClass Rec]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
variable {J : Type} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
variable (L : Layout ι κ X Z Rec G J) (c : Call ι κ' X A Z Rec G J)

noncomputable def Call.tryZ (itemD : Kernel Rec Z) : Kernel X (A × Z) :=
  c.mu ⊗ₖ itemD.comap c.mkRec c.hmkRec

instance (itemD : Kernel Rec Z) [IsMarkovKernel itemD] : IsMarkovKernel (c.tryZ itemD) := by
  have := c.markov_mu
  unfold Call.tryZ; infer_instance
def Call.omZ (p : X × (A × Z)) : G := L.π (c.mkRec (p.1, p.2.1), p.2.2)

lemma Call.measurable_omZ : Measurable (c.omZ L) :=
  L.hπ.comp (Measurable.prodMk (c.hmkRec.comp (by fun_prop)) (by fun_prop))

noncomputable def Call.wZ : Wt X (A × Z) where
  w p := c.acc.w ((p.1, p.2.1), c.omZ L p)
  meas := c.acc.meas.comp (Measurable.prodMk (by fun_prop) (c.measurable_omZ L))
  le_one _ := c.acc.le_one _

def Call.gOpenZ (q : (X × (Z × Unit)) × (A × Z)) : ((X × A) × G) × (Z × Unit) :=
  (((q.1.1, q.2.1), c.omZ L (q.1.1, q.2)), (q.2.2, ()))

lemma Call.measurable_gOpenZ : Measurable (c.gOpenZ L) :=
  Measurable.prodMk (Measurable.prodMk (by fun_prop) ((c.measurable_omZ L).comp (by fun_prop)))
    (by fun_prop)

noncomputable def Call.openZ (itemD : Kernel Rec Z) [IsMarkovKernel itemD] :
    Kernel (X × (Z × Unit)) (X × (Z × Unit)) :=
  (c.afterOpen ∥ₖ Kernel.id) ∘ₖ
    inner ((normW (c.tryZ itemD) (c.wZ L)).comap Prod.fst measurable_fst) (c.gOpenZ L)

noncomputable def Call.revealZ : Kernel (X × (Z × Unit)) (X × (Z × Unit)) :=
  (c.afterReveal ∥ₖ Kernel.id) ∘ₖ Kernel.deterministic
    (fun p : X × (Z × Unit) => ((p.1, p.2.1), (L.dflt.2, p.2.2))) (by fun_prop)

noncomputable def Call.withdrawZ : Kernel (X × (Z × Unit)) (X × (Z × Unit)) :=
  (c.afterWithdraw ∥ₖ Kernel.id) ∘ₖ Kernel.deterministic
    (fun p : X × (Z × Unit) => (p.1, (L.dflt.2, p.2.2))) (by fun_prop)

instance (itemD : Kernel Rec Z) [IsMarkovKernel itemD] : IsMarkovKernel (c.openZ L itemD) := by
  have := inner_markov ((normW (c.tryZ itemD) (c.wZ L)).comap
    (Prod.fst : X × (Z × Unit) → X) measurable_fst) (c.measurable_gOpenZ L)
  unfold Call.openZ; infer_instance
instance : IsMarkovKernel (c.revealZ L) := by unfold Call.revealZ; infer_instance
instance : IsMarkovKernel (c.withdrawZ L) := by unfold Call.withdrawZ; infer_instance

noncomputable def Call.opsZ (hintD : Kernel X X) (itemD : Kernel Rec Z) [IsMarkovKernel itemD] :
    Fin 4 → Kernel (X × (Z × Unit)) (X × (Z × Unit)) :=
  ![hintD ∥ₖ Kernel.id, c.openZ L itemD, c.revealZ L, c.withdrawZ L]

instance (hintD : Kernel X X) [IsMarkovKernel hintD] (itemD : Kernel Rec Z) [IsMarkovKernel itemD]
    (i : Fin 4) : IsMarkovKernel (c.opsZ L hintD itemD i) := by
  fin_cases i <;> simp only [Call.opsZ] <;> first | infer_instance | (simp; infer_instance)

noncomputable def Call.realZ (hintD : Kernel X X) (itemD : Kernel Rec Z) [IsMarkovKernel itemD] :
    Kernel (X × ((J → Z) × Unit)) (X × ((J → Z) × Unit)) :=
  liftSlot c.slot c.hslot (select c.op c.hop (c.opsZ L hintD itemD))

instance (hintD : Kernel X X) [IsMarkovKernel hintD] (itemD : Kernel Rec Z) [IsMarkovKernel itemD] :
    IsMarkovKernel (c.realZ L hintD itemD) := by unfold Call.realZ; infer_instance
noncomputable def Layout.itemZ (s : E ι) : Kernel Rec Z := (L.item.joint s).snd
instance (s : E ι) : IsMarkovKernel (L.itemZ s) := by unfold Layout.itemZ; infer_instance

lemma Layout.lintegral_itemZ (s : E ι) (r : Rec) {f : Z → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(L.itemZ s r) =
      ∫⁻ u, ∫⁻ z, f z ∂(L.item.K (r, u)) ∂(N (mv (L.item.C r) s) (L.item.Γ r)) := by
  have h : Measurable fun y : E κ × Z => f y.2 := hf.comp measurable_snd
  rw [Layout.itemZ, Kernel.lintegral_snd _ _ hf, L.item.lintegral_joint s r h]

lemma Layout.itemZ_apply (s : E ι) (r : Rec) :
    L.itemZ s r = L.item.Kat r ∘ₘ N (mv (L.item.C r) s) (L.item.Γ r) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [L.lintegral_itemZ s r hf, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable]
  rfl

lemma Call.lintegral_tryZ (itemD : Kernel Rec Z) [IsMarkovKernel itemD] (x : X)
    {f : A × Z → ℝ≥0∞} (hf : Measurable f) : ∫⁻ y, f y ∂(c.tryZ itemD x) =
      ∫⁻ a, ∫⁻ z, f (a, z) ∂(itemD (c.mkRec (x, a))) ∂(c.mu x) := by
  have := c.markov_mu
  rw [Call.tryZ, Kernel.lintegral_compProd _ _ _ hf]; rfl
def forgetTry (y : A × (E κ × Z)) : A × Z := (y.1, y.2.2)

lemma measurable_forgetTry : Measurable (forgetTry : A × (E κ × Z) → _) := by
  unfold forgetTry; fun_prop

lemma Call.tryZ_itemZ (s : E ι) (x : X) :
    c.tryZ (L.itemZ s) x = ((c.sel L).tryReal s x).map forgetTry := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h : Measurable fun y : A × (E κ × Z) => f (forgetTry y) := hf.comp measurable_forgetTry
  rw [c.lintegral_tryZ _ x hf, lintegral_map hf measurable_forgetTry,
    (c.sel L).lintegral_tryReal s x h]
  congr 1 with a
  exact L.lintegral_itemZ s _ (hf.comp measurable_prodMk_left)

lemma Call.mass_tryZ (s : E ι) (x : X) :
    mass ((c.sel L).tryReal s) (c.sel L).wReal x = mass (c.tryZ (L.itemZ s)) (c.wZ L) x :=
  mass_map _ _ _ _ measurable_forgetTry (c.tryZ_itemZ L s x) fun _ => rfl

lemma Call.ops_lump (s : E ι) (i : Fin 4) (p : Sm κ X Z Unit) :
    (c.realOps L s i p).map (mapSmall Prod.snd) =
      c.opsZ L (c.hint.real s) (L.itemZ s) i (mapSmall Prod.snd p) := by
  have hψ : Measurable (mapSmall Prod.snd : Sm κ X Z Unit → X × (Z × Unit)) :=
    measurable_mapSmall measurable_snd
  fin_cases i
  · change (c.hintReal s p).map _ = (c.hint.real s ∥ₖ Kernel.id) _
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h1 : Measurable fun q => f (mapSmall Prod.snd q) := hf.comp hψ
    have h2 : Measurable fun x' : X => (x', (mapSmall Prod.snd p : X × (Z × Unit)).2) := by fun_prop
    have h3 : Measurable fun x' : X => f (x', (mapSmall Prod.snd p : X × (Z × Unit)).2) :=
      hf.comp h2
    rw [lintegral_map hf hψ, Call.hintReal, lintegral_next_inner _ _ measurable_gHintReal p h1,
      par_apply, lintegral_map hf h2, Step.lintegral_real _ _ _ h3]
    rfl
  · change (c.openReal L s p).map _ = c.openZ L (L.itemZ s) _
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have h1 : Measurable fun q => f (mapSmall Prod.snd q) := hf.comp hψ
    rw [lintegral_map hf hψ, Call.openReal, Call.openZ,
      lintegral_next_inner _ _ (c.measurable_gOpenReal L) p h1,
      lintegral_next_inner _ _ (c.measurable_gOpenZ L) _ hf, Kernel.comap_apply, Kernel.comap_apply]
    have e := normW_map ((c.sel L).tryReal s) (c.sel L).wReal (c.tryZ (L.itemZ s)) (c.wZ L)
      measurable_forgetTry (c.tryZ_itemZ L s p.1) fun _ => rfl
    have hq : Measurable fun q : (A × Z) × X =>
        f (q.2, (c.gOpenZ L (mapSmall Prod.snd p, q.1)).2) :=
      hf.comp (Measurable.prodMk measurable_snd
        (measurable_snd.comp ((c.measurable_gOpenZ L).comp (by fun_prop))))
    have h4 : Measurable fun y : A × Z => ∫⁻ x', f (x', (c.gOpenZ L (mapSmall Prod.snd p, y)).2)
        ∂(c.afterOpen (c.gOpenZ L (mapSmall Prod.snd p, y)).1) :=
      hq.lintegral_kernel_prod_right' (κ := c.afterOpen.comap
        (fun y : A × Z => (c.gOpenZ L (mapSmall Prod.snd p, y)).1)
        (measurable_fst.comp ((c.measurable_gOpenZ L).comp measurable_prodMk_left)))
    change _ = ∫⁻ y, _ ∂(normW (c.tryZ (L.itemZ s)) (c.wZ L) p.1)
    rw [← e, lintegral_map h4 measurable_forgetTry]
    rfl
  · change (c.reveal L Unit p).map _ = c.revealZ L _
    rw [Call.reveal, Call.revealZ, next_det_apply, next_det_apply,
      Measure.map_map hψ (by fun_prop)]
    rfl
  · change (c.withdrawReal L p).map _ = c.withdrawZ L _
    rw [Call.withdrawReal, Call.withdrawZ, next_det_apply, next_det_apply,
      Measure.map_map hψ (by fun_prop)]
    rfl

lemma Call.real_lump (s : E ι) (p : X × ((J → E κ × Z) × Unit)) :
    (c.real L s p).map (mapSlots Prod.snd) =
      c.realZ L (c.hint.real s) (L.itemZ s) (mapSlots Prod.snd p) :=
  liftSlot_lump c.slot c.hslot _ _ measurable_snd (fun q => c.ops_lump L s (c.op q.1) q) p

lemma Call.tryZ_within {e : ℝ≥0∞} {D D' : Kernel Rec Z} [IsMarkovKernel D] [IsMarkovKernel D']
    (x : X) (h : ∀ a, Within e (D (c.mkRec (x, a))) (D' (c.mkRec (x, a)))) :
    Within e (c.tryZ D x) (c.tryZ D' x) := by
  have le : ∀ {D D' : Kernel Rec Z} [IsMarkovKernel D] [IsMarkovKernel D'],
      (∀ a, D (c.mkRec (x, a)) ≤ e • D' (c.mkRec (x, a))) → ∀ f : A × Z → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂(c.tryZ D x) ≤ e * ∫⁻ y, f y ∂(c.tryZ D' x) := fun {D D'} _ _ hD f hf => by
    have hm : Measurable fun a => ∫⁻ z, f (a, z) ∂(D' (c.mkRec (x, a))) :=
      hf.lintegral_kernel_prod_right' (κ := D'.comap (fun a => c.mkRec (x, a))
        (c.hmkRec.comp measurable_prodMk_left))
    rw [c.lintegral_tryZ D x hf, c.lintegral_tryZ D' x hf, ← lintegral_const_mul _ hm]
    exact lintegral_mono fun a =>
      (lintegral_mono' (hD a) le_rfl).trans (by rw [lintegral_smul_measure]; rfl)
  exact within_of_lintegral fun f hf =>
    ⟨le (fun a => (h a).1) f hf, le (fun a => (h a).2) f hf⟩

def Call.Close (e : ℝ≥0∞) (hintD : Kernel X X) (itemD : Kernel Rec Z) (s : E ι) (x : X) : Prop :=
  (c.op x = 0 → Within e (hintD x) (c.hint.real s x)) ∧
  (c.op x = 1 → mass ((c.sel L).tryReal s) (c.sel L).wReal x ≠ 0 ∧
    ∀ a, Within e (itemD (c.mkRec (x, a))) (L.item.Kat (c.mkRec (x, a)) ∘ₘ
      N (mv (L.item.C (c.mkRec (x, a))) s) (L.item.Γ (c.mkRec (x, a)))))

theorem Call.realZ_within {e : ℝ≥0∞} (he : 1 ≤ e) (he' : e ≠ ⊤) (hintD : Kernel X X)
    [IsMarkovKernel hintD] (itemD : Kernel Rec Z) [IsMarkovKernel itemD] (s : E ι)
    (p : X × ((J → Z) × Unit)) (h : c.Close L e hintD itemD s p.1) :
    Within (e ^ 2) (c.realZ L hintD itemD p) (c.realZ L (c.hint.real s) (L.itemZ s) p) := by
  obtain ⟨x, w, v⟩ := p
  have h12 : 1 ≤ e ^ 2 := one_le_pow₀ he
  have he2 : e ≤ e ^ 2 := by rw [sq]; exact le_mul_of_one_le_right' he
  rw [Call.realZ, Call.realZ, liftSlot_apply, liftSlot_apply]
  refine Within.map (measurable_back w _) ?_
  change Within _ (c.opsZ L hintD itemD (c.op x) _) (c.opsZ L (c.hint.real s) (L.itemZ s) (c.op x) _)
  obtain ⟨h0, h1⟩ := h
  dsimp only at h0 h1
  generalize hi : c.op x = i at h0 h1
  fin_cases i
  · change Within _ ((hintD ∥ₖ Kernel.id) _) ((c.hint.real s ∥ₖ Kernel.id) _)
    rw [par_apply, par_apply]
    exact ((h0 rfl).map (by fun_prop)).mono he2
  · change Within _ (c.openZ L itemD _) (c.openZ L (L.itemZ s) _)
    obtain ⟨hm, hD⟩ := h1 rfl
    rw [c.mass_tryZ L s x] at hm
    have hT : Within e (c.tryZ (L.itemZ s) x) (c.tryZ itemD x) :=
      c.tryZ_within x fun a => by rw [L.itemZ_apply]; exact (hD a).symm
    have hN := (normW_within _ _ (c.wZ L) he' hT hm).symm
    rw [Call.openZ, Call.openZ, Kernel.comp_apply, Kernel.comp_apply]
    refine Within.comp_same _ ?_
    rw [inner, inner, Kernel.map_apply _ (c.measurable_gOpenZ L),
      Kernel.map_apply _ (c.measurable_gOpenZ L), Kernel.prod_apply, Kernel.prod_apply,
      Kernel.id_apply]
    exact (hN.prod_left _).map (c.measurable_gOpenZ L)
  · exact (Within.refl _).mono h12
  · exact (Within.refl _).mono h12

end AdaptiveHints.Proof
