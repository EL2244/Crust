import Whiteout.Hints.Measurable
import Whiteout.Hints.Step
/-! # Stored hints and their withdrawal -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {H H' Y Z W : Type} [MeasurableSpace H] [MeasurableSpace H'] [MeasurableSpace Y] [MeasurableSpace Z]
  [MeasurableSpace W]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

lemma le_smul_of_lintegral {c : ℝ≥0∞} {μ ν : Measure Y}
    (h : ∀ f : Y → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂μ ≤ c * ∫⁻ y, f y ∂ν) : μ ≤ c • ν := by
  rw [Measure.le_iff]
  intro s hs
  simpa [lintegral_indicator_one hs] using h (s.indicator 1) (measurable_one.indicator hs)

lemma within_of_lintegral {c : ℝ≥0∞} {μ ν : Measure Y}
    (h : ∀ f : Y → ℝ≥0∞, Measurable f →
      ∫⁻ y, f y ∂μ ≤ c * ∫⁻ y, f y ∂ν ∧ ∫⁻ y, f y ∂ν ≤ c * ∫⁻ y, f y ∂μ) : Within c μ ν :=
  ⟨le_smul_of_lintegral fun f hf => (h f hf).1, le_smul_of_lintegral fun f hf => (h f hf).2⟩

lemma ratio_bound {lo hi T U x y : ℝ≥0∞} (hhi0 : hi ≠ 0) (hhi : hi ≠ ⊤) (hlo : lo ≠ 0)
    (hlo' : lo ≠ ⊤) (hx : x ≤ (lo * T)⁻¹ * U) (hy : (hi * T)⁻¹ * U ≤ y) : x ≤ hi / lo * y := by
  refine hx.trans (le_trans (le_of_eq ?_) (mul_le_mul_right hy _))
  rw [ENNReal.mul_inv (Or.inl hlo) (Or.inl hlo'), ENNReal.mul_inv (Or.inl hhi0) (Or.inl hhi),
    div_eq_mul_inv]
  calc lo⁻¹ * T⁻¹ * U = (hi * hi⁻¹) * (lo⁻¹ * T⁻¹ * U) := by
        rw [ENNReal.mul_inv_cancel hhi0 hhi, one_mul]
    _ = hi * lo⁻¹ * (hi⁻¹ * T⁻¹ * U) := by ring

lemma normW_apply (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) {h : H} (hm : mass T a h ≠ 0) :
    normW T a h = (mass T a h)⁻¹ • (T h).withDensity fun y => a.w (h, y) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hw : Measurable fun y => a.w (h, y) := a.meas.comp measurable_prodMk_left
  rw [lintegral_normW T a hm hf, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hw hf]
  rfl

lemma mass_mul_lintegral_normW (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) (h : H)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    mass T a h * ∫⁻ y, f y ∂(normW T a h) = ∫⁻ y, a.w (h, y) * f y ∂(T h) := by
  by_cases hm : mass T a h = 0
  · have hw : Measurable fun y => a.w (h, y) := a.meas.comp measurable_prodMk_left
    have h0 := (lintegral_eq_zero_iff hw).1 hm
    rw [hm, zero_mul]
    symm
    have hwf : Measurable fun y => a.w (h, y) * f y := hw.mul hf
    rw [lintegral_eq_zero_iff hwf]
    filter_upwards [h0] with y hy
    simp only [Pi.zero_apply] at hy
    simp [hy]
  · rw [lintegral_normW T a hm hf, ← mul_assoc, ENNReal.mul_inv_cancel hm
      (ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one T a h)), one_mul]

noncomputable def Step.Kat (st : Step ι κ H Z) (h : H) : Kernel (E κ) Z :=
  st.K.comap (fun u => (h, u)) measurable_prodMk_left

instance (st : Step ι κ H Z) (h : H) : IsMarkovKernel (st.Kat h) := by
  unfold Step.Kat; infer_instance

noncomputable def Step.joint (st : Step ι κ H Z) (s : E ι) : Kernel H (E κ × Z) :=
  gaussK (fun h => mv (st.C h) s) st.Γ (measurable_mv st.hC measurable_const) st.hΓ ⊗ₖ st.K

instance (st : Step ι κ H Z) (s : E ι) : IsMarkovKernel (st.joint s) := by
  unfold Step.joint; infer_instance

lemma Step.lintegral_joint (st : Step ι κ H Z) (s : E ι) (h : H) {f : E κ × Z → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y, f y ∂(st.joint s h) =
      ∫⁻ u, ∫⁻ z, f (u, z) ∂(st.K (h, u)) ∂(N (mv (st.C h) s) (st.Γ h)) := by
  rw [Step.joint, Kernel.lintegral_compProd _ _ _ hf]; rfl

def Smooth (η : ℝ) (lo hi : ℝ≥0∞) (Γ : Matrix κ κ ℝ) (K : Kernel (E κ) Z) (p : Z → G) : Prop :=
  ∀ (μ : E κ) (S : Matrix κ κ ℝ), S.PosSemidef → (S - η • Γ).PosSemidef → ∀ om : G,
    ((K ∘ₘ N μ S).map p) {om} ∈ Set.Icc lo hi

noncomputable def cosetWt (π : H × Z → G) (hπ : Measurable π) (om : H → G) (hom : Measurable om) :
    Wt H (E κ × Z) where
  w p := if π (p.1, p.2.2) = om p.1 then 1 else 0
  meas := Measurable.ite
    (measurableSet_eq_fun (hπ.comp (by fun_prop)) (hom.comp measurable_fst))
    measurable_const measurable_const
  le_one p := by split_ifs <;> simp

noncomputable def Step.cond (st : Step ι κ H Z) (s : E ι) (π : H × Z → G) (hπ : Measurable π)
    (om : H → G) (hom : Measurable om) : Kernel H (E κ × Z) :=
  normW (st.joint s) (cosetWt π hπ om hom)

instance (st : Step ι κ H Z) (s : E ι) (π : H × Z → G) (hπ : Measurable π)
    (om : H → G) (hom : Measurable om) : IsMarkovKernel (st.cond s π hπ om hom) := by
  unfold Step.cond; infer_instance

lemma map_comp_singleton (K : Kernel (E κ) Z) [IsMarkovKernel K] {p : Z → G} (hp : Measurable p)
    (m : Measure (E κ)) (om : G) :
    ((K ∘ₘ m).map p) {om} = ∫⁻ u, ∫⁻ z, (if p z = om then 1 else 0) ∂(K u) ∂m := by
  have hs : MeasurableSet (p ⁻¹' {om}) := hp (measurableSet_singleton om)
  rw [Measure.map_apply hp (measurableSet_singleton om), Measure.bind_apply hs K.aemeasurable]
  congr 1 with u
  rw [← lintegral_indicator_one hs]
  congr 1 with z

lemma self_sub_eta_psd {Γ : Matrix κ κ ℝ} (hΓ : Γ.PosSemidef) {η : ℝ} (hη : η ≤ 1) :
    (Γ - η • Γ).PosSemidef := by
  have : Γ - η • Γ = (1 - η) • Γ := by rw [sub_smul, one_smul]
  rw [this]; exact hΓ.smul (sub_nonneg.2 hη)

lemma eta_le_one {k : ℝ} (hk : 0 ≤ k) : k / (k + 1) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

def Step.CanWithdraw (st : Step ι κ H Z) (π : H × Z → G) (P : H → Matrix ι ι ℝ) (k : ℝ)
    (lo hi : ℝ≥0∞) (h : H) : Prop :=
  (P h).PosDef ∧ (st.Γ h).PosDef ∧ (P h - k • Dl (st.C h) (st.Γ h)).PosSemidef ∧
    Smooth (k / (k + 1)) lo hi (st.Γ h) (st.Kat h) (fun z => π (h, z))

theorem Step.withdraw (st : Step ι κ H Z) (s : E ι) {π : H × Z → G} (hπ : Measurable π)
    {om : H → G} (hom : Measurable om) {P : H → Matrix ι ι ℝ} (hP : MeasM P) {k : ℝ} (hk : 0 ≤ k)
    {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) (hhi : hi ≠ ⊤) (ν : Measure H) [IsProbabilityMeasure ν]
    (good : ∀ᵐ h ∂ν, st.CanWithdraw π P k lo hi h) :
    Within (hi / lo)
      (((ν ⊗ₘ st.cond s π hπ om hom) ⊗ₘ post (fun x => P x.1) (hP.comp measurable_fst) s).map
        (fun y => (y.1.1, y.2 + aMap (st.C y.1.1) (st.Γ y.1.1) y.1.2.1)))
      (ν ⊗ₘ post (fun h => P h + Dl (st.C h) (st.Γ h)) (hP.add (measM_Dl st.hC st.hΓ)) s) := by
  have hmap : Measurable fun y : (H × (E κ × Z)) × E ι =>
      (y.1.1, y.2 + aMap (st.C y.1.1) (st.Γ y.1.1) y.1.2.1) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_snd.add
      (measurable_aMap (st.hC.comp (measurable_fst.comp measurable_fst))
        (st.hΓ.comp (measurable_fst.comp measurable_fst)) (by fun_prop)))
  refine within_of_lintegral fun f hf => ?_
  have hg := hf.comp hmap
  have hg1 := hg.lintegral_kernel_prod_right'
    (κ := post (fun x : H × (E κ × Z) => P x.1) (hP.comp measurable_fst) s)
  have hL := hg1.lintegral_kernel_prod_right' (κ := st.cond s π hπ om hom)
  have hR := hf.lintegral_kernel_prod_right'
    (κ := post (fun h => P h + Dl (st.C h) (st.Γ h)) (hP.add (measM_Dl st.hC st.hΓ)) s)
  rw [lintegral_map hf hmap]
  erw [Measure.lintegral_compProd hg, Measure.lintegral_compProd hg1]
  rw [Measure.lintegral_compProd hf, ← lintegral_const_mul _ hR, ← lintegral_const_mul _ hL]
  suffices key : ∀ᵐ h ∂ν,
      (∫⁻ y, ∫⁻ V, f (h, V + aMap (st.C h) (st.Γ h) y.1) ∂(N (mv (P h) s) (P h))
          ∂(st.cond s π hπ om hom h) ≤
        hi / lo * ∫⁻ V, f (h, V) ∂(N (mv (P h + Dl (st.C h) (st.Γ h)) s)
          (P h + Dl (st.C h) (st.Γ h)))) ∧
      (∫⁻ V, f (h, V) ∂(N (mv (P h + Dl (st.C h) (st.Γ h)) s) (P h + Dl (st.C h) (st.Γ h))) ≤
        hi / lo * ∫⁻ y, ∫⁻ V, f (h, V + aMap (st.C h) (st.Γ h) y.1) ∂(N (mv (P h) s) (P h))
          ∂(st.cond s π hπ om hom h)) from
    ⟨lintegral_mono_ae (key.mono fun _ hx => hx.1), lintegral_mono_ae (key.mono fun _ hx => hx.2)⟩
  filter_upwards [good] with h ⟨g1, g2, g3, g4⟩
  set C := st.C h
  set Γ := st.Γ h
  set Q := P h
  have hη := eta_le_one hk
  have hπh : Measurable fun z => π (h, z) := hπ.comp measurable_prodMk_left
  let w : E κ → ℝ≥0∞ := fun u => ∫⁻ z, (if π (h, z) = om h then 1 else 0) ∂(st.Kat h u)
  have hind : Measurable fun z => (if π (h, z) = om h then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite (hπh (measurableSet_singleton _)) measurable_const measurable_const
  have hw : Measurable w := hind.lintegral_kernel
  have hcw : Measurable fun y : E κ × Z => (cosetWt (κ := κ) π hπ om hom).w (h, y) :=
    (cosetWt π hπ om hom).meas.comp measurable_prodMk_left
  have hM : mass (st.joint s) (cosetWt π hπ om hom) h ∈ Set.Icc lo hi := by
    have := g4 (mv C s) Γ g2.posSemidef (self_sub_eta_psd g2.posSemidef hη) (om h)
    rw [map_comp_singleton _ hπh] at this
    rw [mass, st.lintegral_joint s h hcw]
    exact this
  have hQ' : (Q + Dl C Γ).PosDef := g1.add_posSemidef (delta_psd C g2)
  have hW : ∀ V, ∫⁻ u, w u ∂(Br (Q + Dl C Γ) C Γ V) ∈ Set.Icc lo hi := fun V => by
    have h1 : (Q + Dl C Γ - Cᵀ * Γ⁻¹ * C).PosSemidef := by
      simpa [Dl] using g1.posSemidef
    have h2 : (Q + Dl C Γ - Dl C Γ - k • Dl C Γ).PosSemidef := by simpa using g3
    have := g4 (mv (C * (Q + Dl C Γ)⁻¹) V) _ (bridge_cov_psd hQ' g2 h1)
      (bridge_cov_ge_eta hQ' g2 hη (delta_le_of_kappa hk h2)) (om h)
    rwa [map_comp_singleton _ hπh] at this
  have hfh : Measurable fun V => f (h, V) := hf.comp measurable_prodMk_left
  have ha : Measurable fun p : E κ × E ι => (p.2 + aMap C Γ p.1, p.1) := by unfold aMap; fun_prop
  have hF : Measurable fun p : E ι × E κ => w p.2 * f (h, p.1) :=
    (hw.comp measurable_snd).mul (hfh.comp measurable_fst)
  have hI : Measurable fun u : E κ => ∫⁻ V, f (h, V + aMap C Γ u) ∂(N (mv Q s) Q) :=
    (hfh.comp (measurable_fst.comp ha)).lintegral_prod_right'
  have hI' : Measurable fun y : E κ × Z => ∫⁻ V, f (h, V + aMap C Γ y.1) ∂(N (mv Q s) Q) :=
    hI.comp measurable_fst
  have hI'' : Measurable fun y : E κ × Z => (cosetWt (κ := κ) π hπ om hom).w (h, y) *
      ∫⁻ V, f (h, V + aMap C Γ y.1) ∂(N (mv Q s) Q) := hcw.mul hI'
  have hU : ∫⁻ y, (cosetWt (κ := κ) π hπ om hom).w (h, y) *
        ∫⁻ V, f (h, V + aMap C Γ y.1) ∂(N (mv Q s) Q) ∂(st.joint s h) =
      ∫⁻ V, (∫⁻ u, w u ∂(Br (Q + Dl C Γ) C Γ V)) * f (h, V)
        ∂(N (mv (Q + Dl C Γ) s) (Q + Dl C Γ)) := by
    have B := congrArg (fun μ => ∫⁻ p, w p.2 * f (h, p.1) ∂μ) (bridge_refund C g1 g2 s)
    rw [lintegral_map hF ha, Measure.lintegral_compProd hF] at B
    have B2 := lintegral_prod (μ := N (mv C s) Γ) (ν := N (mv Q s) Q) _ (hF.comp ha).aemeasurable
    rw [st.lintegral_joint s h hI'']
    calc _ = ∫⁻ u, ∫⁻ V, w u * f (h, V + aMap C Γ u) ∂(N (mv Q s) Q) ∂(N (mv C s) Γ) := by
          congr 1 with u
          have hV : Measurable fun V => f (h, V + aMap C Γ u) :=
            hfh.comp (measurable_id.add_const _)
          rw [lintegral_const_mul _ hV]
          exact lintegral_mul_const (μ := st.K (h, u))
            (∫⁻ V, f (h, V + aMap C Γ u) ∂(N (mv Q s) Q)) hind
      _ = _ := B2.symm.trans B
      _ = _ := by
          congr 1 with V
          exact lintegral_mul_const (μ := Br (Q + Dl C Γ) C Γ V) (f (h, V)) hw
  have hM0 : mass (st.joint s) (cosetWt π hπ om hom) h ≠ 0 := fun e =>
    hlo (le_antisymm (e ▸ hM.1) zero_le)
  have hhi0 : hi ≠ 0 := fun e => hM0 (le_antisymm (e ▸ hM.2) zero_le)
  have hlo' : lo ≠ ⊤ := ne_top_of_le_ne_top hhi (hM.1.trans hM.2)
  rw [Step.cond, lintegral_normW _ _ hM0 hI', hU]
  set R := ∫⁻ V, f (h, V) ∂(N (mv (Q + Dl C Γ) s) (Q + Dl C Γ))
  set U := ∫⁻ V, (∫⁻ u, w u ∂(Br (Q + Dl C Γ) C Γ V)) * f (h, V)
        ∂(N (mv (Q + Dl C Γ) s) (Q + Dl C Γ))
  have U1 : U ≤ hi * R := by
    rw [← lintegral_const_mul _ hfh]
    exact lintegral_mono fun V => mul_le_mul_left (hW V).2 _
  have U2 : lo * R ≤ U := by
    rw [← lintegral_const_mul _ hfh]
    exact lintegral_mono fun V => mul_le_mul_left (hW V).1 _
  constructor
  · calc _ ≤ lo⁻¹ * (hi * R) := mul_le_mul' (ENNReal.inv_le_inv.2 hM.1) U1
      _ = hi / lo * R := by rw [div_eq_mul_inv]; ring
  · calc R = (hi * hi⁻¹) * (lo⁻¹ * lo) * R := by
          rw [ENNReal.mul_inv_cancel hhi0 hhi, ENNReal.inv_mul_cancel hlo hlo', one_mul, one_mul]
      _ = hi / lo * (hi⁻¹ * (lo * R)) := by rw [div_eq_mul_inv]; ring
      _ ≤ _ := mul_le_mul_right (mul_le_mul' (ENNReal.inv_le_inv.2 hM.2) U2) _

theorem unread_item (ν : Measure H) [IsProbabilityMeasure ν] (cond : Kernel H W)
    [IsMarkovKernel cond] (cond' : Kernel H' W) [IsMarkovKernel cond'] (T : Kernel H H')
    [IsMarkovKernel T] (keep : ∀ᵐ h ∂ν, ∀ᵐ h' ∂(T h), cond' h' = cond h) :
    (T ∥ₖ Kernel.id) ∘ₘ (ν ⊗ₘ cond) = (T ∘ₘ ν) ⊗ₘ cond' := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun h' => ∫⁻ y, f (h', y) ∂(cond' h') := hf.lintegral_kernel_prod_right'
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    Measure.lintegral_compProd hf.lintegral_kernel, Measure.lintegral_compProd hf,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [keep] with h hk
  have e : ∀ y, ∫⁻ b, f b ∂((T ∥ₖ (Kernel.id : Kernel W W)) (h, y)) =
      ∫⁻ h', f (h', y) ∂(T h) := fun y => by
    rw [Kernel.lintegral_parallelComp _ hf]
    congr 1 with h'
    rw [Kernel.id_apply]
    exact lintegral_dirac' _ (hf.comp measurable_prodMk_left)
  simp_rw [e]
  rw [lintegral_lintegral_swap (f := fun y h' => f (h', y)) (hf.comp measurable_swap).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hk] with h' e'
  rw [e']

end AdaptiveHints.Proof
