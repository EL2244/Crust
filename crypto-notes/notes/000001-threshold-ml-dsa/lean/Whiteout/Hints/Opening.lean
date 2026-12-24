import Whiteout.Hints.Items
/-! # Opening with a selection -/

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {H A Z : Type} [MeasurableSpace H] [MeasurableSpace A] [MeasurableSpace Z]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

noncomputable def Sel.tryReal (σ : Sel ι κ H A Z G) (s : E ι) : Kernel H (A × (E κ × Z)) :=
  σ.mu ⊗ₖ σ.st.joint s

instance (σ : Sel ι κ H A Z G) (s : E ι) : IsMarkovKernel (σ.tryReal s) := by
  unfold Sel.tryReal; infer_instance

noncomputable def Sel.openReal (σ : Sel ι κ H A Z G) (s : E ι) : Kernel H (A × (E κ × Z)) :=
  normW (σ.tryReal s) σ.wReal

instance (σ : Sel ι κ H A Z G) (s : E ι) : IsMarkovKernel (σ.openReal s) := by
  unfold Sel.openReal; infer_instance

lemma Sel.lintegral_tryReal (σ : Sel ι κ H A Z G) (s : E ι) (h : H) {f : A × (E κ × Z) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y, f y ∂(σ.tryReal s h) =
      ∫⁻ a, ∫⁻ u, ∫⁻ z, f (a, (u, z)) ∂(σ.st.K ((h, a), u))
        ∂(N (mv (σ.st.C (h, a)) s) (σ.st.Γ (h, a))) ∂(σ.mu h) := by
  rw [Sel.tryReal, Kernel.lintegral_compProd _ _ _ hf]
  congr 1 with a
  exact σ.st.lintegral_joint s (h, a) (hf.comp measurable_prodMk_left)

lemma Sel.lintegral_trySim (σ : Sel ι κ H A Z G) (P : H → Matrix ι ι ℝ) (hP : MeasM P) (h : H)
    (V : E ι) {f : A × (E κ × Z) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(σ.trySim P hP (h, V)) =
      ∫⁻ a, ∫⁻ u, ∫⁻ z, f (a, (u, z)) ∂(σ.st.K ((h, a), u))
        ∂(Br (P h) (σ.st.C (h, a)) (σ.st.Γ (h, a)) V) ∂(σ.mu h) := by
  rw [Sel.trySim, Kernel.lintegral_compProd _ _ _ hf]
  congr 1 with a
  exact Kernel.lintegral_compProd _ _ _ (hf.comp measurable_prodMk_left)

noncomputable def Sel.total (σ : Sel ι κ H A Z G) (h : H) : ℝ≥0∞ :=
  ∫⁻ a, ∑ om, σ.acc.w ((h, a), om) ∂(σ.mu h)

noncomputable def Sel.pbar (σ : Sel ι κ H A Z G) (h : H) : ℝ≥0∞ :=
  (Fintype.card G : ℝ≥0∞)⁻¹ * σ.total h

def Sel.CanOpen (σ : Sel ι κ H A Z G) (P : H → Matrix ι ι ℝ) (k : ℝ) (lo hi : ℝ≥0∞) (h : H) : Prop :=
  (P h).PosDef ∧ σ.pbar h ≠ 0 ∧ ∀ a, (∃ om, σ.acc.w ((h, a), om) ≠ 0) →
    (σ.st.Γ (h, a)).PosDef ∧
    (P h - Dl (σ.st.C (h, a)) (σ.st.Γ (h, a)) - k • Dl (σ.st.C (h, a)) (σ.st.Γ (h, a))).PosSemidef ∧
    Smooth (k / (k + 1)) lo hi (σ.st.Γ (h, a)) (σ.st.Kat (h, a)) (fun z => σ.π ((h, a), z))

lemma lintegral_acc_bounds (K : Kernel (E κ) Z) [IsMarkovKernel K] {p : Z → G} (hp : Measurable p)
    (m : Measure (E κ)) {lo hi : ℝ≥0∞} (hb : ∀ om, ((K ∘ₘ m).map p) {om} ∈ Set.Icc lo hi)
    (g : G → ℝ≥0∞) :
    ∫⁻ u, ∫⁻ z, g (p z) ∂(K u) ∂m ∈ Set.Icc (lo * ∑ om, g om) (hi * ∑ om, g om) := by
  have hg : Measurable g := measurable_of_finite g
  have hgp : Measurable fun z => g (p z) := hg.comp hp
  rw [← Measure.lintegral_bind K.aemeasurable hgp.aemeasurable, ← lintegral_map hg hp,
    lintegral_fintype, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun om _ => by rw [mul_comm]; exact mul_le_mul_right (hb om).1 _,
    Finset.sum_le_sum fun om _ => by rw [mul_comm hi]; exact mul_le_mul_right (hb om).2 _⟩

lemma Sel.measurable_sum_acc (σ : Sel ι κ H A Z G) (h : H) :
    Measurable fun a => ∑ om, σ.acc.w ((h, a), om) :=
  Finset.measurable_sum _ fun _ _ => σ.acc.meas.comp (by fun_prop)

lemma Sel.mass_real (σ : Sel ι κ H A Z G) (s : E ι) {P : H → Matrix ι ι ℝ} {k : ℝ} (hk : 0 ≤ k)
    {lo hi : ℝ≥0∞} {h : H} (good : σ.CanOpen P k lo hi h) :
    mass (σ.tryReal s) σ.wReal h ∈ Set.Icc (lo * σ.total h) (hi * σ.total h) := by
  have hw : Measurable fun y => σ.wReal.w (h, y) := σ.wReal.meas.comp measurable_prodMk_left
  rw [mass, σ.lintegral_tryReal s h hw, Sel.total, ← lintegral_const_mul _ (σ.measurable_sum_acc h),
    ← lintegral_const_mul _ (σ.measurable_sum_acc h)]
  have key : ∀ a, ∫⁻ u, ∫⁻ z, σ.wReal.w (h, (a, (u, z))) ∂(σ.st.K ((h, a), u))
      ∂(N (mv (σ.st.C (h, a)) s) (σ.st.Γ (h, a))) ∈
      Set.Icc (lo * ∑ om, σ.acc.w ((h, a), om)) (hi * ∑ om, σ.acc.w ((h, a), om)) := fun a => by
    by_cases ha : ∃ om, σ.acc.w ((h, a), om) ≠ 0
    · obtain ⟨g2, _, g4⟩ := good.2.2 a ha
      exact lintegral_acc_bounds (σ.st.Kat (h, a)) (σ.hπ.comp measurable_prodMk_left) _
        (g4 _ _ g2.posSemidef (self_sub_eta_psd g2.posSemidef (eta_le_one hk)))
        (fun om => σ.acc.w ((h, a), om))
    · push Not at ha
      simp [Sel.wReal, ha]
  exact ⟨lintegral_mono fun a => (key a).1, lintegral_mono fun a => (key a).2⟩

lemma psd_of_kappa {P D : Matrix ι ι ℝ} {k : ℝ} (hk : 0 ≤ k) (hD : D.PosSemidef)
    (h : (P - D - k • D).PosSemidef) : (P - D).PosSemidef := by
  have : P - D = (P - D - k • D) + k • D := by abel
  rw [this]; exact h.add (hD.smul hk)

lemma Sel.mass_sim (σ : Sel ι κ H A Z G) {P : H → Matrix ι ι ℝ} (hP : MeasM P) {k : ℝ} (hk : 0 ≤ k)
    {lo hi : ℝ≥0∞} {h : H} (good : σ.CanOpen P k lo hi h) (V : E ι) :
    mass (σ.trySim P hP) σ.wSim (h, V) ∈ Set.Icc (lo * σ.total h) (hi * σ.total h) := by
  have hw : Measurable fun y => σ.wSim.w ((h, V), y) := σ.wSim.meas.comp measurable_prodMk_left
  rw [mass, σ.lintegral_trySim P hP h V hw, Sel.total,
    ← lintegral_const_mul _ (σ.measurable_sum_acc h),
    ← lintegral_const_mul _ (σ.measurable_sum_acc h)]
  have key : ∀ a, ∫⁻ u, ∫⁻ z, σ.wSim.w ((h, V), (a, (u, z))) ∂(σ.st.K ((h, a), u))
      ∂(Br (P h) (σ.st.C (h, a)) (σ.st.Γ (h, a)) V) ∈
      Set.Icc (lo * ∑ om, σ.acc.w ((h, a), om)) (hi * ∑ om, σ.acc.w ((h, a), om)) := fun a => by
    by_cases ha : ∃ om, σ.acc.w ((h, a), om) ≠ 0
    · obtain ⟨g2, g3, g4⟩ := good.2.2 a ha
      exact lintegral_acc_bounds (σ.st.Kat (h, a)) (σ.hπ.comp measurable_prodMk_left) _
        (g4 _ _ (bridge_cov_psd good.1 g2 (psd_of_kappa hk (delta_psd _ g2) g3))
          (bridge_cov_ge_eta good.1 g2 (eta_le_one hk) (delta_le_of_kappa hk g3)))
        (fun om => σ.acc.w ((h, a), om))
    · push Not at ha
      simp [Sel.wReal, Sel.wSim, ha]
  exact ⟨lintegral_mono fun a => (key a).1, lintegral_mono fun a => (key a).2⟩

lemma Sel.total_ne_zero (σ : Sel ι κ H A Z G) {h : H} (hp : σ.pbar h ≠ 0) : σ.total h ≠ 0 :=
  fun e => hp (by rw [Sel.pbar, e, mul_zero])

noncomputable def Sel.after (σ : Sel ι κ H A Z G) (P : H → Matrix ι ι ℝ)
    (x : H × (A × (E κ × Z))) : Matrix ι ι ℝ :=
  P x.1 - Dl (σ.st.C (x.1, x.2.1)) (σ.st.Γ (x.1, x.2.1))

lemma Sel.measM_after (σ : Sel ι κ H A Z G) {P : H → Matrix ι ι ℝ} (hP : MeasM P) :
    MeasM (σ.after P) :=
  (hP.comp measurable_fst).sub ((measM_Dl σ.st.hC σ.st.hΓ).comp (by fun_prop))

theorem Sel.open_step (σ : Sel ι κ H A Z G) (s : E ι) {P : H → Matrix ι ι ℝ} (hP : MeasM P)
    {k : ℝ} (hk : 0 ≤ k) {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) (hlh : lo ≤ hi) (hhi : hi ≠ ⊤)
    (ν : Measure H) [IsProbabilityMeasure ν] (good : ∀ᵐ h ∂ν, σ.CanOpen P k lo hi h) :
    Within (hi / lo)
      (((ν ⊗ₘ post P hP s) ⊗ₘ σ.openSim P hP).map σ.dec)
      ((ν ⊗ₘ σ.openReal s) ⊗ₘ post (σ.after P) (σ.measM_after hP) s) := by
  have hhi0 : hi ≠ 0 := fun e => hlo (le_antisymm (e ▸ hlh) zero_le)
  have hlo' : lo ≠ ⊤ := ne_top_of_le_ne_top hhi hlh
  refine within_of_lintegral fun f hf => ?_
  have hg : Measurable fun y => f (σ.dec y) := hf.comp σ.measurable_dec
  have hg1 := hg.lintegral_kernel_prod_right' (κ := σ.openSim P hP)
  have hL := hg1.lintegral_kernel_prod_right' (κ := post P hP s)
  have hr1 := hf.lintegral_kernel_prod_right' (κ := post (σ.after P) (σ.measM_after hP) s)
  have hR := hr1.lintegral_kernel_prod_right' (κ := σ.openReal s)
  rw [lintegral_map hf σ.measurable_dec, Measure.lintegral_compProd hg,
    Measure.lintegral_compProd hg1, Measure.lintegral_compProd hf, Measure.lintegral_compProd hr1,
    ← lintegral_const_mul _ hR, ← lintegral_const_mul _ hL]
  suffices key : ∀ᵐ h ∂ν,
      (∫⁻ V, ∫⁻ y, f (σ.dec ((h, V), y)) ∂(σ.openSim P hP (h, V)) ∂(post P hP s h) ≤
        hi / lo * ∫⁻ y, ∫⁻ V, f ((h, y), V) ∂(post (σ.after P) (σ.measM_after hP) s (h, y))
          ∂(σ.openReal s h)) ∧
      (∫⁻ y, ∫⁻ V, f ((h, y), V) ∂(post (σ.after P) (σ.measM_after hP) s (h, y))
          ∂(σ.openReal s h) ≤
        hi / lo * ∫⁻ V, ∫⁻ y, f (σ.dec ((h, V), y)) ∂(σ.openSim P hP (h, V)) ∂(post P hP s h)) from
    ⟨lintegral_mono_ae (key.mono fun _ hx => hx.1), lintegral_mono_ae (key.mono fun _ hx => hx.2)⟩
  filter_upwards [good] with h gd
  have hT := σ.total_ne_zero gd.2.1
  have hloT : lo * σ.total h ≠ 0 := mul_ne_zero hlo hT
  have hws : Measurable fun x : (H × E ι) × (A × (E κ × Z)) => σ.wSim.w x * f (σ.dec x) :=
    σ.wSim.meas.mul hg
  have hS : Measurable fun V => ∫⁻ y, σ.wSim.w ((h, V), y) * f (σ.dec ((h, V), y))
      ∂(σ.trySim P hP (h, V)) :=
    (hws.lintegral_kernel_prod_right' (κ := σ.trySim P hP)).comp measurable_prodMk_left
  have hry : Measurable fun y => ∫⁻ V, f ((h, y), V)
      ∂(post (σ.after P) (σ.measM_after hP) s (h, y)) := hr1.comp measurable_prodMk_left
  have hwr : Measurable fun y => σ.wReal.w (h, y) * ∫⁻ V, f ((h, y), V)
      ∂(post (σ.after P) (σ.measM_after hP) s (h, y)) :=
    (σ.wReal.meas.comp measurable_prodMk_left).mul hry
  have hU : ∫⁻ V, ∫⁻ y, σ.wSim.w ((h, V), y) * f (σ.dec ((h, V), y)) ∂(σ.trySim P hP (h, V))
        ∂(post P hP s h) =
      ∫⁻ y, σ.wReal.w (h, y) * ∫⁻ V, f ((h, y), V)
        ∂(post (σ.after P) (σ.measM_after hP) s (h, y)) ∂(σ.tryReal s h) := by
    have hV : ∀ V, Measurable fun y => σ.wSim.w ((h, V), y) * f (σ.dec ((h, V), y)) :=
      fun V => hws.comp measurable_prodMk_left
    simp_rw [fun V => σ.lintegral_trySim P hP h V (hV V)]
    rw [σ.lintegral_tryReal s h hwr, lintegral_lintegral_swap]
    swap
    ·
      have h1 : Measurable fun q : ((E ι × A) × E κ) × Z =>
          σ.wSim.w ((h, q.1.1.1), (q.1.1.2, (q.1.2, q.2))) *
            f (σ.dec ((h, q.1.1.1), (q.1.1.2, (q.1.2, q.2)))) := hws.comp (by fun_prop)
      have h2 := h1.lintegral_kernel_prod_right'
        (κ := σ.st.K.comap (fun q : (E ι × A) × E κ => ((h, q.1.2), q.2)) (by fun_prop))
      have h3 := h2.lintegral_kernel_prod_right'
        (κ := (σ.st.draw (fun x => P x.1) (hP.comp measurable_fst)).comap
          (fun q : E ι × A => ((h, q.2), q.1)) (by fun_prop))
      exact h3.aemeasurable
    congr 1 with a
    by_cases ha : ∃ om, σ.acc.w ((h, a), om) ≠ 0
    swap
    · push Not at ha
      simp [Sel.wReal, Sel.wSim, ha]
    obtain ⟨g2, g3, _⟩ := gd.2.2 a ha
    set C := σ.st.C (h, a)
    set Γ := σ.st.Γ (h, a)
    have hD := psd_of_kappa hk (delta_psd C g2) g3
    have hq : Measurable fun q : (E κ × E ι) × Z =>
        σ.wReal.w (h, (a, (q.1.1, q.2))) * f ((h, (a, (q.1.1, q.2))), q.1.2) :=
      (σ.wReal.meas.comp (by fun_prop)).mul (hf.comp (by fun_prop))
    have hF : Measurable fun p : E κ × E ι => ∫⁻ z,
        σ.wReal.w (h, (a, (p.1, z))) * f ((h, (a, (p.1, z))), p.2) ∂(σ.st.K ((h, a), p.1)) :=
      hq.lintegral_kernel_prod_right'
        (κ := σ.st.K.comap (fun p : E κ × E ι => ((h, a), p.1)) (by fun_prop))
    have hm : Measurable (fun p : E ι × E κ => (p.2, p.1 - aMap C Γ p.2)) := by
      unfold aMap; fun_prop
    have B := congrArg (fun μ => ∫⁻ p, ∫⁻ z,
        σ.wReal.w (h, (a, (p.1, z))) * f ((h, (a, (p.1, z))), p.2) ∂(σ.st.K ((h, a), p.1)) ∂μ)
      (bridge C gd.1 g2 hD s)
    rw [lintegral_map hF hm, lintegral_prod _ hF.aemeasurable] at B
    have B2 := Measure.lintegral_compProd (μ := N (mv (P h) s) (P h)) (κ := Br (P h) C Γ)
      (hF.comp hm)
    refine (B2.symm.trans B).trans ?_
    congr 1 with u
    dsimp only
    have hsw : Measurable (Function.uncurry fun (V : E ι) (z : Z) =>
        σ.wReal.w (h, (a, (u, z))) * f ((h, (a, (u, z))), V)) :=
      (σ.wReal.meas.comp (by fun_prop)).mul (hf.comp (by fun_prop))
    rw [lintegral_lintegral_swap hsw.aemeasurable]
    congr 1 with z
    exact lintegral_const_mul _ (hf.comp measurable_prodMk_left)
  have mr := σ.mass_real s hk gd
  have ms := σ.mass_sim hP hk gd
  have mr0 : mass (σ.tryReal s) σ.wReal h ≠ 0 := fun e => hloT (le_antisymm (e ▸ mr.1) zero_le)
  have ms0 : ∀ V, mass (σ.trySim P hP) σ.wSim (h, V) ≠ 0 := fun V e =>
    hloT (le_antisymm (e ▸ (ms V).1) zero_le)
  have eS : ∀ V, ∫⁻ y, f (σ.dec ((h, V), y)) ∂(σ.openSim P hP (h, V)) =
      (mass (σ.trySim P hP) σ.wSim (h, V))⁻¹ *
        ∫⁻ y, σ.wSim.w ((h, V), y) * f (σ.dec ((h, V), y)) ∂(σ.trySim P hP (h, V)) := fun V =>
    lintegral_normW _ _ (ms0 V) (hg.comp measurable_prodMk_left)
  simp_rw [eS]
  rw [Sel.openReal, lintegral_normW _ _ mr0 hry, ← hU]
  constructor
  · refine ratio_bound (T := σ.total h) hhi0 hhi hlo hlo' ?_
      (mul_le_mul_left (ENNReal.inv_le_inv.2 mr.2) _)
    rw [← lintegral_const_mul _ hS]
    exact lintegral_mono fun V => mul_le_mul_left (ENNReal.inv_le_inv.2 (ms V).1) _
  · refine ratio_bound (T := σ.total h) hhi0 hhi hlo hlo'
      (mul_le_mul_left (ENNReal.inv_le_inv.2 mr.1) _) ?_
    rw [← lintegral_const_mul _ hS]
    exact lintegral_mono fun V => mul_le_mul_left (ENNReal.inv_le_inv.2 (ms V).2) _

noncomputable def Step.lift (st : Step ι κ H Z) (B : Type) [MeasurableSpace B] :
    Step ι κ (H × B) Z where
  C x := st.C x.1
  Γ x := st.Γ x.1
  hC := st.hC.comp measurable_fst
  hΓ := st.hΓ.comp measurable_fst
  K := st.K.comap (fun p : (H × B) × E κ => (p.1.1, p.2)) (by fun_prop)
  markov := inferInstance

noncomputable def Step.condOm (st : Step ι κ H Z) (s : E ι) (π : H × Z → G) (hπ : Measurable π) :
    Kernel (H × G) (E κ × Z) :=
  (st.lift G).cond s (fun p => π (p.1.1, p.2)) (hπ.comp (by fun_prop)) Prod.snd measurable_snd

instance (st : Step ι κ H Z) (s : E ι) (π : H × Z → G) (hπ : Measurable π) :
    IsMarkovKernel (st.condOm s π hπ) := by unfold Step.condOm; infer_instance

lemma Step.lift_joint (st : Step ι κ H Z) (s : E ι) (h : H) (om : G) :
    (st.lift G).joint s (h, om) = st.joint s h := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Step.lintegral_joint _ _ _ hf, Step.lintegral_joint _ _ _ hf]; rfl

lemma Step.tower (st : Step ι κ H Z) (s : E ι) {π : H × Z → G} (hπ : Measurable π) (h : H)
    (c : G → ℝ≥0∞) {g : G × (E κ × Z) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, c (π (h, y.2)) * g (π (h, y.2), y) ∂(st.joint s h) =
      ∫⁻ y, c (π (h, y.2)) * ∫⁻ y', g (π (h, y.2), y') ∂(st.condOm s π hπ (h, π (h, y.2)))
        ∂(st.joint s h) := by
  have hp : Measurable fun y : E κ × Z => π (h, y.2) := hπ.comp (by fun_prop)
  have hi : ∀ om : G, Measurable fun y : E κ × Z => (if π (h, y.2) = om then (1 : ℝ≥0∞) else 0) :=
    fun om => Measurable.ite (hp (measurableSet_singleton om)) measurable_const measurable_const
  have hgo : ∀ om : G, Measurable fun y => g (om, y) := fun om => hg.comp measurable_prodMk_left
  have split : ∀ (F : G → E κ × Z → ℝ≥0∞) (y : E κ × Z), F (π (h, y.2)) y =
      ∑ om, (if π (h, y.2) = om then (1 : ℝ≥0∞) else 0) * F om y := fun F y => by simp
  rw [lintegral_congr (split fun om y => c om * g (om, y)),
    lintegral_congr (split fun om _ => c om * ∫⁻ y', g (om, y') ∂(st.condOm s π hπ (h, om))),
    lintegral_finsetSum (f := fun om (y : E κ × Z) =>
      (if π (h, y.2) = om then (1 : ℝ≥0∞) else 0) * (c om * g (om, y))) _
      fun om _ => (hi om).mul ((hgo om).const_mul _),
    lintegral_finsetSum (f := fun om (y : E κ × Z) => (if π (h, y.2) = om then (1 : ℝ≥0∞) else 0) *
      (c om * ∫⁻ y', g (om, y') ∂(st.condOm s π hπ (h, om)))) _
      fun om _ => (hi om).mul measurable_const]
  refine Finset.sum_congr rfl fun om _ => ?_
  have e := mass_mul_lintegral_normW ((st.lift G).joint s)
    (cosetWt (fun p : (H × G) × Z => π (p.1.1, p.2)) (hπ.comp (by fun_prop)) Prod.snd measurable_snd)
    (h, om) (hgo om)
  rw [mass, st.lift_joint] at e
  have hig : Measurable fun y : E κ × Z =>
      (if π (h, y.2) = om then (1 : ℝ≥0∞) else 0) * g (om, y) := (hi om).mul (hgo om)
  rw [lintegral_mul_const _ (hi om)]
  calc ∫⁻ y, (if π (h, y.2) = om then (1 : ℝ≥0∞) else 0) * (c om * g (om, y)) ∂(st.joint s h)
      = c om * ∫⁻ y, (if π (h, y.2) = om then (1 : ℝ≥0∞) else 0) * g (om, y) ∂(st.joint s h) := by
        rw [← lintegral_const_mul _ hig]
        congr 1 with y; ring
    _ = _ := by
        erw [← e]
        simp only [cosetWt, Step.condOm, Step.cond]
        ring

theorem Sel.open_factor (σ : Sel ι κ H A Z G) (s : E ι) (ν : Measure H) [IsProbabilityMeasure ν]
    (pos : ∀ᵐ h ∂ν, mass (σ.tryReal s) σ.wReal h ≠ 0) :
    (ν ⊗ₘ σ.openReal s).map (fun x => (σ.shown x, x.2.2)) =
      ((ν ⊗ₘ σ.openReal s).map σ.shown) ⊗ₘ σ.st.condOm s σ.π σ.hπ := by
  have hφ : Measurable fun x : H × (A × (E κ × Z)) => (σ.shown x, x.2.2) :=
    σ.measurable_shown.prodMk (by fun_prop)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hc := hf.lintegral_kernel_prod_right' (κ := σ.st.condOm s σ.π σ.hπ)
  have h1 : Measurable fun x : H × (A × (E κ × Z)) => f (σ.shown x, x.2.2) := hf.comp hφ
  have h2 : Measurable fun x : H × (A × (E κ × Z)) =>
      ∫⁻ y, f (σ.shown x, y) ∂(σ.st.condOm s σ.π σ.hπ (σ.shown x)) := hc.comp σ.measurable_shown
  rw [lintegral_map hf hφ, Measure.lintegral_compProd hf, lintegral_map hc σ.measurable_shown,
    Measure.lintegral_compProd h1, Measure.lintegral_compProd h2]
  refine lintegral_congr_ae ?_
  filter_upwards [pos] with h hm
  have h1' : Measurable fun y => f (σ.shown (h, y), y.2) := h1.comp measurable_prodMk_left
  have h2' : Measurable fun y => ∫⁻ y', f (σ.shown (h, y), y')
      ∂(σ.st.condOm s σ.π σ.hπ (σ.shown (h, y))) := h2.comp measurable_prodMk_left
  have hw : Measurable fun y => σ.wReal.w (h, y) := σ.wReal.meas.comp measurable_prodMk_left
  have h3 : Measurable fun y => σ.wReal.w (h, y) * f (σ.shown (h, y), y.2) := hw.mul h1'
  have h4 : Measurable fun y => σ.wReal.w (h, y) * ∫⁻ y', f (σ.shown (h, y), y')
      ∂(σ.st.condOm s σ.π σ.hπ (σ.shown (h, y))) := hw.mul h2'
  rw [Sel.openReal, lintegral_normW _ _ hm h1', lintegral_normW _ _ hm h2', Sel.tryReal,
    Kernel.lintegral_compProd _ _ _ h3, Kernel.lintegral_compProd _ _ _ h4]
  congr 2 with a
  exact σ.st.tower s σ.hπ (h, a) (fun om => σ.acc.w ((h, a), om))
    (g := fun q => f (((h, a), q.1), q.2)) (hf.comp (by fun_prop))

lemma Sel.mass_real_ne_zero (σ : Sel ι κ H A Z G) (s : E ι) {P : H → Matrix ι ι ℝ} {k : ℝ}
    (hk : 0 ≤ k) {lo hi : ℝ≥0∞} (hlo : lo ≠ 0) {h : H} (good : σ.CanOpen P k lo hi h) :
    mass (σ.tryReal s) σ.wReal h ≠ 0 := fun e =>
  mul_ne_zero hlo (σ.total_ne_zero good.2.1) (le_antisymm (e ▸ (σ.mass_real s hk good).1) zero_le)

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {H : Type} [MeasurableSpace H]

theorem normW_within {Y : Type} [MeasurableSpace Y] (T T' : Kernel H Y) [IsMarkovKernel T]
    [IsMarkovKernel T'] (a : Wt H Y) {c : ℝ≥0∞} (hc : c ≠ ⊤) {h : H} (hT : Within c (T h) (T' h))
    (hm : mass T a h ≠ 0) : Within (c ^ 2) (normW T a h) (normW T' a h) := by
  have le : ∀ {μ ν : Measure Y}, μ ≤ c • ν → ∀ g : Y → ℝ≥0∞, ∫⁻ y, g y ∂μ ≤ c * ∫⁻ y, g y ∂ν :=
    fun hμ g => (lintegral_mono' hμ le_rfl).trans (by rw [lintegral_smul_measure]; rfl)
  have m1 : mass T a h ≤ c * mass T' a h := le hT.1 _
  have m2 : mass T' a h ≤ c * mass T a h := le hT.2 _
  have hm' : mass T' a h ≠ 0 := fun e => hm (le_antisymm (by simpa [e] using m1) zero_le)
  have hc0 : c ≠ 0 := fun e => hm (le_antisymm (by simpa [e] using m1) zero_le)
  have inv : ∀ {x y : ℝ≥0∞}, x ≤ c * y → y⁻¹ ≤ c * x⁻¹ := fun {x y} hxy => by
    have := ENNReal.inv_le_inv.2 hxy
    rw [ENNReal.mul_inv (Or.inl hc0) (Or.inl hc)] at this
    calc y⁻¹ = c * (c⁻¹ * y⁻¹) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]
      _ ≤ _ := mul_le_mul_right this _
  refine within_of_lintegral fun f hf => ?_
  rw [lintegral_normW T a hm hf, lintegral_normW T' a hm' hf]
  exact ⟨(mul_le_mul' (inv m2) (le hT.1 _)).trans (le_of_eq (by ring)),
    (mul_le_mul' (inv m1) (le hT.2 _)).trans (le_of_eq (by ring))⟩

end AdaptiveHints.Proof
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical
set_option linter.unusedSectionVars false
namespace AdaptiveHints.Proof
attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {H H' A Y Z : Type} [MeasurableSpace H] [MeasurableSpace H'] [MeasurableSpace A] [MeasurableSpace Y]
  [MeasurableSpace Z]
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

lemma normW_congr (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) (T' : Kernel H' Y)
    [IsMarkovKernel T'] (a' : Wt H' Y) {h : H} {h' : H'} (hT : T h = T' h')
    (hw : ∀ y, a.w (h, y) = a'.w (h', y)) : normW T a h = normW T' a' h' := by
  have hm : mass T a h = mass T' a' h' := by simp only [mass, hT, hw]
  rw [normW, normW, Kernel.withDensity_apply _ (measurable_normDensity T a),
    Kernel.withDensity_apply _ (measurable_normDensity T' a'), hT]
  simp only [hm, hw]

lemma mass_of_one (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) {h : H}
    (hw : ∀ y, a.w (h, y) = 1) : mass T a h = 1 := by simp [mass, hw]

lemma normW_of_one (T : Kernel H Y) [IsMarkovKernel T] (a : Wt H Y) {h : H}
    (hw : ∀ y, a.w (h, y) = 1) : normW T a h = T h := by
  rw [normW_apply T a (by rw [mass_of_one T a hw]; exact one_ne_zero), mass_of_one T a hw]
  simp [hw]

lemma Sel.unnormalised (σ : Sel ι κ H A Z G) (s : E ι) {P : H → Matrix ι ι ℝ} (hP : MeasM P)
    {h : H} (g1 : (P h).PosDef)
    (gd : ∀ a, (∃ om, σ.acc.w ((h, a), om) ≠ 0) → (σ.st.Γ (h, a)).PosDef ∧
      (P h - Dl (σ.st.C (h, a)) (σ.st.Γ (h, a))).PosSemidef)
    {f : (H × (A × (E κ × Z))) × E ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ V, ∫⁻ y, σ.wSim.w ((h, V), y) * f (σ.dec ((h, V), y)) ∂(σ.trySim P hP (h, V))
        ∂(post P hP s h) =
      ∫⁻ y, σ.wReal.w (h, y) * ∫⁻ V, f ((h, y), V)
        ∂(post (σ.after P) (σ.measM_after hP) s (h, y)) ∂(σ.tryReal s h) := by
  have hg : Measurable fun y => f (σ.dec y) := hf.comp σ.measurable_dec
  have hr1 := hf.lintegral_kernel_prod_right' (κ := post (σ.after P) (σ.measM_after hP) s)
  have hws : Measurable fun x : (H × E ι) × (A × (E κ × Z)) => σ.wSim.w x * f (σ.dec x) :=
    σ.wSim.meas.mul hg
  have hry : Measurable fun y => ∫⁻ V, f ((h, y), V)
      ∂(post (σ.after P) (σ.measM_after hP) s (h, y)) := hr1.comp measurable_prodMk_left
  have hwr : Measurable fun y => σ.wReal.w (h, y) * ∫⁻ V, f ((h, y), V)
      ∂(post (σ.after P) (σ.measM_after hP) s (h, y)) :=
    (σ.wReal.meas.comp measurable_prodMk_left).mul hry
  have hV : ∀ V, Measurable fun y => σ.wSim.w ((h, V), y) * f (σ.dec ((h, V), y)) :=
    fun V => hws.comp measurable_prodMk_left
  simp_rw [fun V => σ.lintegral_trySim P hP h V (hV V)]
  rw [σ.lintegral_tryReal s h hwr, lintegral_lintegral_swap]
  swap
  ·
    have h1 : Measurable fun q : ((E ι × A) × E κ) × Z =>
        σ.wSim.w ((h, q.1.1.1), (q.1.1.2, (q.1.2, q.2))) *
          f (σ.dec ((h, q.1.1.1), (q.1.1.2, (q.1.2, q.2)))) := hws.comp (by fun_prop)
    have h2 := h1.lintegral_kernel_prod_right'
      (κ := σ.st.K.comap (fun q : (E ι × A) × E κ => ((h, q.1.2), q.2)) (by fun_prop))
    have h3 := h2.lintegral_kernel_prod_right'
      (κ := (σ.st.draw (fun x => P x.1) (hP.comp measurable_fst)).comap
        (fun q : E ι × A => ((h, q.2), q.1)) (by fun_prop))
    exact h3.aemeasurable
  congr 1 with a
  by_cases ha : ∃ om, σ.acc.w ((h, a), om) ≠ 0
  swap
  · push Not at ha
    simp [Sel.wReal, Sel.wSim, ha]
  obtain ⟨g2, hD⟩ := gd a ha
  set C := σ.st.C (h, a)
  set Γ := σ.st.Γ (h, a)
  have hq : Measurable fun q : (E κ × E ι) × Z =>
      σ.wReal.w (h, (a, (q.1.1, q.2))) * f ((h, (a, (q.1.1, q.2))), q.1.2) :=
    (σ.wReal.meas.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  have hF : Measurable fun p : E κ × E ι => ∫⁻ z,
      σ.wReal.w (h, (a, (p.1, z))) * f ((h, (a, (p.1, z))), p.2) ∂(σ.st.K ((h, a), p.1)) :=
    hq.lintegral_kernel_prod_right'
      (κ := σ.st.K.comap (fun p : E κ × E ι => ((h, a), p.1)) (by fun_prop))
  have hm : Measurable (fun p : E ι × E κ => (p.2, p.1 - aMap C Γ p.2)) := by
    unfold aMap; fun_prop
  have B := congrArg (fun μ => ∫⁻ p, ∫⁻ z,
      σ.wReal.w (h, (a, (p.1, z))) * f ((h, (a, (p.1, z))), p.2) ∂(σ.st.K ((h, a), p.1)) ∂μ)
    (bridge C g1 g2 hD s)
  rw [lintegral_map hF hm, lintegral_prod _ hF.aemeasurable] at B
  have B2 := Measure.lintegral_compProd (μ := N (mv (P h) s) (P h)) (κ := Br (P h) C Γ)
    (hF.comp hm)
  refine (B2.symm.trans B).trans ?_
  congr 1 with u
  dsimp only
  have hsw : Measurable (Function.uncurry fun (V : E ι) (z : Z) =>
      σ.wReal.w (h, (a, (u, z))) * f ((h, (a, (u, z))), V)) :=
    (σ.wReal.meas.comp (by fun_prop)).mul (hf.comp (by fun_prop))
  rw [lintegral_lintegral_swap hsw.aemeasurable]
  congr 1 with z
  exact lintegral_const_mul _ (hf.comp measurable_prodMk_left)

lemma Sel.mass_real_one (σ : Sel ι κ H A Z G) (s : E ι) {h : H}
    (h1 : ∀ a om, σ.acc.w ((h, a), om) = 1) : mass (σ.tryReal s) σ.wReal h = 1 :=
  mass_of_one _ _ fun _ => h1 _ _

theorem Sel.open_step_exact (σ : Sel ι κ H A Z G) (s : E ι) {P : H → Matrix ι ι ℝ} (hP : MeasM P)
    (ν : Measure H) [IsProbabilityMeasure ν]
    (good : ∀ᵐ h ∂ν, (P h).PosDef ∧ ∀ a, (∀ om, σ.acc.w ((h, a), om) = 1) ∧
      (σ.st.Γ (h, a)).PosDef ∧ (P h - Dl (σ.st.C (h, a)) (σ.st.Γ (h, a))).PosSemidef) :
    ((ν ⊗ₘ post P hP s) ⊗ₘ σ.openSim P hP).map σ.dec =
      (ν ⊗ₘ σ.openReal s) ⊗ₘ post (σ.after P) (σ.measM_after hP) s := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg : Measurable fun y => f (σ.dec y) := hf.comp σ.measurable_dec
  have hg1 := hg.lintegral_kernel_prod_right' (κ := σ.openSim P hP)
  have hr1 := hf.lintegral_kernel_prod_right' (κ := post (σ.after P) (σ.measM_after hP) s)
  rw [lintegral_map hf σ.measurable_dec, Measure.lintegral_compProd hg,
    Measure.lintegral_compProd hg1, Measure.lintegral_compProd hf, Measure.lintegral_compProd hr1]
  refine lintegral_congr_ae ?_
  filter_upwards [good] with h ⟨g1, g2⟩
  have wr : ∀ y, σ.wReal.w (h, y) = 1 := fun y => (g2 y.1).1 _
  have ws : ∀ V y, σ.wSim.w ((h, V), y) = 1 := fun _ y => wr y
  have U := σ.unnormalised s hP g1 (fun a _ => (g2 a).2) hf
  simp only [wr, ws, one_mul] at U
  rw [Sel.openReal, normW_of_one _ _ wr, ← U]
  congr 1 with V
  rw [Sel.openSim, normW_of_one _ _ (ws V)]

end AdaptiveHints.Proof
end
