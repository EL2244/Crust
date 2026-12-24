import Whiteout.Proof.General.CapDefs
import Whiteout.Proof.General.Loop
import Whiteout.Proof.General.Solve
/-! # A forgery against the capped simulator is a solution -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w)
  (sol : τ.G → τ.Sig → τ.Z)

lemma Kc_of_ne (Lc : ℕ) (p : X4 τ × Hid τ) (h : p.1.1.op P 𝒜 ≠ 1) :
    Kc 𝒜 H Lc p = Solve.K 𝒜 H p := by
  simp [Kc, Kernel.piecewise_apply, h]

lemma Kc_of_eq (Lc : ℕ) (p : X4 τ × Hid τ) (h : p.1.1.op P 𝒜 = 1) :
    Kc 𝒜 H Lc p = capOpen 𝒜 H Lc p := by
  simp [Kc, Kernel.piecewise_apply, h]
def putT (tab : Tab τ) (q : X4 τ × Hid τ) : X4 τ × Hid τ := ((q.1.1, tab), q.2)

omit [Nonempty τ.Salt] in
lemma measurable_putT (tab : Tab τ) : Measurable (putT tab) := by unfold putT; fun_prop

lemma capOpen_tab (y : Y4 τ) (tab : Tab τ) (hid : Hid τ) (Lc : ℕ) :
    capOpen 𝒜 H Lc ((y, tab), hid) = (capOpen 𝒜 H Lc ((y, fun _ => none), hid)).map (putT tab) := by
  unfold capOpen
  induction Lc with
  | zero =>
    simp only [capLoop, Kernel.id_apply]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_dirac' _ hf, lintegral_map hf (measurable_putT tab),
      lintegral_dirac' (f := fun a => f (putT tab a)) _ (hf.comp (measurable_putT tab))]
    rfl
  | succ L ih =>
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_map hf (measurable_putT tab), lintegral_capLoop_succ _ _ _ _ _ L _ hf,
      lintegral_capLoop_succ (f := fun a => f (putT tab a)) _ _ _ _ _ L _ (hf.comp (measurable_putT tab)), ih,
      lintegral_map hf (measurable_putT tab)]
    rfl

lemma Kc_nonplain (Lc : ℕ) (y : Y4 τ) (hid : Hid τ) (h : y.op P 𝒜 ≠ 0) (tab : Tab τ) :
    Kc 𝒜 H Lc ((y, tab), hid) = (Kc 𝒜 H Lc ((y, fun _ => none), hid)).map (putT tab) := by
  by_cases h1 : y.op P 𝒜 = 1
  · rw [Kc_of_eq 𝒜 H Lc _ h1, Kc_of_eq 𝒜 H Lc _ h1]
    exact capOpen_tab 𝒜 H y tab hid Lc
  · rw [Kc_of_ne 𝒜 H Lc _ h1, Kc_of_ne 𝒜 H Lc _ h1]
    obtain ⟨m, F, -, hF, hK, -⟩ := Solve.K_nonplain 𝒜 H y hid h
    have hF1 : ∀ t : Tab τ, Measurable fun q => ((((F q).1, t), (F q).2) : X4 τ × Hid τ) :=
      fun t => Measurable.prodMk ((measurable_fst.comp hF).prodMk measurable_const)
        (measurable_snd.comp hF)
    rw [hK tab, hK (fun _ => none), Measure.map_map (measurable_putT tab) (hF1 _)]
    rfl

lemma upd_plain (Lc : ℕ) (g : τ.Pt → τ.CT) (q : Y4 τ × Hid τ) (h : q.1.op P 𝒜 = 0) :
    (B2c 𝒜 H sol Lc).upd g q = (B2 𝒜 H sol).upd g q := by
  simp only [B2c, B2, Kernel.piecewise_apply, Set.mem_ofPred_eq, h, if_true]

lemma step_eq (Lc : ℕ) (p : (Y4 τ × Hid τ) × Tab τ) :
    ((fill p.2 ((B2c 𝒜 H sol Lc).ask p.1)).toMeasure.bind fun tab =>
      ((B2c 𝒜 H sol Lc).upd (restrict ((B2c 𝒜 H sol Lc).ask p.1) tab) p.1).map fun y => (y, tab)) =
      (Kc 𝒜 H Lc (Solve.glueT p)).map Solve.splitT := by
  by_cases h : p.1.1.op P 𝒜 = 0
  · have e1 : (B2c 𝒜 H sol Lc).ask p.1 = (B2 𝒜 H sol).ask p.1 := rfl
    have e2 : ∀ g, (B2c 𝒜 H sol Lc).upd g p.1 = (B2 𝒜 H sol).upd g p.1 :=
      fun g => upd_plain 𝒜 H sol Lc g p.1 h
    have e3 : Kc 𝒜 H Lc (Solve.glueT p) = Solve.K 𝒜 H (Solve.glueT p) :=
      Kc_of_ne 𝒜 H Lc _ (by change p.1.1.op P 𝒜 ≠ 1; rw [h]; decide)
    simp only [e1, e2, e3]
    exact Solve.step_eq 𝒜 H sol p
  · obtain ⟨⟨y, hid⟩, tab⟩ := p
    have hask : (B2c 𝒜 H sol Lc).ask (y, hid) = ∅ := if_neg h
    have hupd : ∀ g, (B2c 𝒜 H sol Lc).upd g (y, hid) =
        (Kc 𝒜 H Lc ((y, fun _ => none), hid)).map fun q => (q.1.1, q.2) := by
      intro g
      simp only [B2c, Kernel.piecewise_apply, Set.mem_ofPred_eq, h, if_false]
      rw [Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]
    rw [hask, Solve.fill_empty, PMF.toMeasure_pure, Measure.dirac_bind (measurable_of_countable _), hupd,
      Solve.glueT, Kc_nonplain 𝒜 H Lc y hid h tab, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map Solve.measurable_splitT (measurable_putT tab)]
    rfl

lemma run_eq (Lc : ℕ) (t : τ.G) (n : ℕ) : (B2c 𝒜 H sol Lc).run t n =
    (AdaptiveHints.Proof.run (fun _ => Kc 𝒜 H Lc) (((B2c 𝒜 H sol Lc).run t 0).map Solve.glueT) n).map Solve.splitT := by
  induction n with
  | zero =>
    rw [AdaptiveHints.Proof.run, Measure.map_map Solve.measurable_splitT Solve.measurable_glueT]
    exact Measure.map_id.symm
  | succ n ih =>
    rw [show (B2c 𝒜 H sol Lc).run t (n + 1) = ((B2c 𝒜 H sol Lc).run t n).bind
        (fun p => (Kc 𝒜 H Lc (Solve.glueT p)).map Solve.splitT) from by
      rw [Solver.run]; congr 1; funext p; exact step_eq 𝒜 H sol Lc p, AdaptiveHints.Proof.run]
    set ρ := AdaptiveHints.Proof.run (fun _ => Kc 𝒜 H Lc) (((B2c 𝒜 H sol Lc).run t 0).map Solve.glueT) n
    rw [ih]
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hk : Measurable fun p => (Kc 𝒜 H Lc (Solve.glueT p)).map Solve.splitT :=
      (Measure.measurable_map _ Solve.measurable_splitT).comp ((Kc 𝒜 H Lc).measurable.comp Solve.measurable_glueT)
    have hk2 : Measurable fun p => ∫⁻ x, f x ∂((Kc 𝒜 H Lc (Solve.glueT p)).map Solve.splitT) :=
      (Measure.measurable_lintegral hf).comp hk
    have hf2 : Measurable fun q => f (Solve.splitT q) := hf.comp Solve.measurable_splitT
    rw [Measure.lintegral_bind hk.aemeasurable hf.aemeasurable,
      lintegral_map hk2 Solve.measurable_splitT, lintegral_map hf Solve.measurable_splitT,
      Measure.lintegral_bind (Kc 𝒜 H Lc).aemeasurable hf2.aemeasurable]
    refine lintegral_congr fun q => ?_
    exact lintegral_map hf Solve.measurable_splitT

lemma Kc_inv (Lc : ℕ) (t : τ.G) (q : X4 τ × Hid τ) (I : Solve.InvT t q.1) :
    ∀ᵐ q' ∂(Kc 𝒜 H Lc q), Solve.InvT t q'.1 := by
  by_cases h1 : q.1.1.op P 𝒜 = 1
  · rw [Kc_of_eq 𝒜 H Lc _ h1]
    refine capLoop_ae _ _ _ _ _ {q : X4 τ × Hid τ | Solve.InvT t q.1} (Solve.measurableSet_InvT t) q
      (show q ∈ {q : X4 τ × Hid τ | Solve.InvT t q.1} from I) ?_ Lc
    intro y _
    obtain ⟨g1, g2⟩ := Solve.good_openY 𝒜 (L := L) q.1.1 y.1
      (P.Abar y.2.2 - P.cGO (recT 𝒜 L q.1.1 y.1))
    refine ⟨g2 q.1.2 I.1, ?_⟩
    change (Solve.openY 𝒜 L q.1.1 y.1 (P.Abar y.2.2 - P.cGO (recT 𝒜 L q.1.1 y.1))).b.view.1.1 = t
    rw [g1]; exact I.2
  · rw [Kc_of_ne 𝒜 H Lc _ h1]
    exact Solve.K_inv 𝒜 H t q I

lemma run_inv (Lc : ℕ) (t : τ.G) (ν : Measure (X4 τ × Hid τ)) (h0 : ∀ᵐ q ∂ν, Solve.InvT t q.1) (n : ℕ) :
    ∀ᵐ q ∂(AdaptiveHints.Proof.run (fun _ => Kc 𝒜 H Lc) ν n), Solve.InvT t q.1 := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    rw [AdaptiveHints.Proof.run, Measure.ae_comp_iff (Solve.measurableSet_InvT t)]
    filter_upwards [ih] with q hq using Kc_inv 𝒜 H Lc t q hq

noncomputable def capView (Lc : ℕ) (ν : Measure (X4 τ)) (γ : Measure (E τ.κ)) (n : ℕ) : Measure (X4 τ) :=
  (AdaptiveHints.Proof.run (fun _ => Kc 𝒜 H Lc) (initSim (layout H) ν γ) n).fst

lemma capView_eq (Lc : ℕ) (ν : Measure (X4 τ)) [SFinite ν] (γ : Measure (E τ.κ)) [SFinite γ] (n : ℕ) :
    capView 𝒜 H Lc ν γ n = capK 𝒜 H Lc n ∘ₘ (ν.prod γ) := by
  have hm : Measurable (fun p : X4 τ × E τ.κ =>
      ((p.1, (fun _ => (layout H).dflt, p.2)) : X4 τ × ((τ.Ct → E τ.κ × τ.Z) × E τ.κ))) := by fun_prop
  rw [capView, run_eq_runK, initSim, capK, Measure.fst, ← Measure.map_comp _ _ measurable_fst]
  congr 1
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    lintegral_map hg.lintegral_kernel hm]
  rfl

lemma capOut_eq (Lc n : ℕ) (th : τ.G × (τ.κ → ℝ)) :
    capOut 𝒜 H Lc n th = capView 𝒜 H Lc (startX P th.1).toMeasure (Measure.dirac (L.V0 th.2)) n := by
  rw [capView_eq, capOut, Kernel.comp_apply, startK, Kernel.prod_apply]
  rfl

lemma measurable_capView_dirac (Lc : ℕ) (ν : Measure (X4 τ)) [IsProbabilityMeasure ν] (n : ℕ) :
    Measurable fun V : E τ.κ => capView 𝒜 H Lc ν (Measure.dirac V) n := by
  have : (fun V : E τ.κ => capView 𝒜 H Lc ν (Measure.dirac V) n) =
      (capK 𝒜 H Lc n ∘ₖ (Kernel.const (E τ.κ) ν ×ₖ Kernel.id)) := by
    funext V
    rw [capView_eq, Kernel.comp_apply, Kernel.prod_apply]; rfl
  rw [this]; exact Kernel.measurable _

lemma capView_bind (Lc : ℕ) (ν : Measure (X4 τ)) [IsProbabilityMeasure ν]
    (γ : Measure (E τ.κ)) [IsProbabilityMeasure γ] (n : ℕ) :
    capView 𝒜 H Lc ν γ n = γ.bind fun V => capView 𝒜 H Lc ν (Measure.dirac V) n := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun y => ∫⁻ z, g z ∂capK 𝒜 H Lc n y := hg.lintegral_kernel
  rw [Measure.lintegral_bind (measurable_capView_dirac 𝒜 H Lc ν n).aemeasurable hg.aemeasurable,
    capView_eq, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    lintegral_prod_symm' _ hg1]
  refine lintegral_congr fun V => ?_
  rw [capView_eq, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    lintegral_prod_symm' _ hg1, lintegral_dirac' _ hg1.lintegral_prod_left']

lemma init_eq (Lc : ℕ) (t : τ.G) : ((B2c 𝒜 H sol Lc).run t 0).map Solve.glueT =
    initSim (layout H) (startX P t).toMeasure ((Solve.hLaw L w).map L.V0) :=
  Solve.init_eq 𝒜 H sol t

lemma per_t {emb : τ.W1 → τ.G} {ζ : ℤ} (hX : Extract P emb ζ sol) (Lc : ℕ) (t : τ.G) (n : ℕ) :
    ∫⁻ h, capOut 𝒜 H Lc n (t, h) (WinX P 𝒜) ∂(Solve.hLaw L w) ≤ (B2c 𝒜 H sol Lc).run t n
      {p | ∃ ct, p.2 ((B2c 𝒜 H sol Lc).out p.1).1 = some ct ∧
        Rel P emb ζ t ((B2c 𝒜 H sol Lc).out p.1).1.2 (P.SIB ct) ((B2c 𝒜 H sol Lc).out p.1).2} := by
  have := Solve.hLaw_prob H
  have hV : Measurable L.V0 := measurable_V0
  have : IsProbabilityMeasure ((Solve.hLaw L w).map L.V0) := (Measure.isProbabilityMeasure_map_iff hV.aemeasurable).2 inferInstance
  have hW := measurableSet_WinX P 𝒜
  have e1 : ∫⁻ h, capOut 𝒜 H Lc n (t, h) (WinX P 𝒜) ∂(Solve.hLaw L w) =
      capView 𝒜 H Lc (startX P t).toMeasure ((Solve.hLaw L w).map L.V0) n (WinX P 𝒜) := by
    have hm := measurable_capView_dirac 𝒜 H Lc (startX P t).toMeasure n
    have hm2 : Measurable fun V => capView 𝒜 H Lc (startX P t).toMeasure
        (Measure.dirac V) n (WinX P 𝒜) := (Measure.measurable_coe hW).comp hm
    simp_rw [capOut_eq]
    rw [capView_bind, Measure.bind_apply hW hm.aemeasurable, lintegral_map hm2 hV]
  have hinv := run_inv 𝒜 H Lc t (initSim (layout H) (startX P t).toMeasure ((Solve.hLaw L w).map L.V0)) (by
    rw [initSim, ae_map_iff (by fun_prop) (Solve.measurableSet_InvT t)]
    have h0 : ∀ᵐ x ∂(startX P t).toMeasure, Solve.InvT t x := by
      filter_upwards [Solve.ae_support (startX P t)] with x hx
      exact ⟨FreshPoint.inv_start P t hx, FreshPoint.pub_start P t hx⟩
    exact Measure.quasiMeasurePreserving_fst.ae h0) n
  rw [e1, run_eq, init_eq, capView, Measure.fst_apply hW]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply Solve.measurable_splitT.aemeasurable _)
  filter_upwards [hinv] with q hq hw
  obtain ⟨h1, h2⟩ := FreshPoint.win_table P 𝒜 hq.1 hw
  refine ⟨_, h1, ?_⟩
  have := hX _ _ h2
  rw [← hq.2]
  exact this

theorem step8c : Step8c 𝒜 H := by
  intro emb ζ sol hX Lc n
  have := Solve.hLaw_prob H
  have hsm : ∀ i, 0 < w.sm i := fun i => (H.widths i).sm_pos
  have hW := measurableSet_WinX P 𝒜
  have hS : Measurable (capOut 𝒜 H Lc n) := (capOut 𝒜 H Lc n).measurable
  have hS' : Measurable fun th => capOut 𝒜 H Lc n th (WinX P 𝒜) := (Measure.measurable_coe hW).comp hS
  have hK := Rounded.measurable_mapK P.Abar L.sg w.a hsm
  have : ((unif τ.G).toMeasure).IsAddRightInvariant := ⟨fun g => by
    rw [PMF.toMeasure_map _ _ (measurable_of_countable _)]
    congr 1
    ext x
    rw [PMF.map_apply, tsum_eq_single (x - g) (fun y hy => if_neg fun e => hy (by simp [e]))]
    simp [unif]⟩
  have e : ∫⁻ x, B1c 𝒜 H Lc n x ∂(Rounded.inIdeal (unif τ.G).toMeasure w.a) =
      ∫⁻ th, capOut 𝒜 H Lc n th (WinX P 𝒜) ∂((unif τ.G).toMeasure.prod (Solve.hLaw L w)) := by
    rw [Solve.hLaw, ← Rounded.map_ideal P.Abar _ L.sg w.a hsm,
      Measure.lintegral_bind hK.aemeasurable hS'.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [B1c, Measure.bind_apply hW hS.aemeasurable]
  rw [e, lintegral_prod _ hS'.aemeasurable, lintegral_fintype, solveProb]
  refine Finset.sum_le_sum fun t _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton t), mul_comm]
  exact mul_le_mul_right (per_t 𝒜 H sol hX Lc t n) _

end Whiteout.General.Cap
