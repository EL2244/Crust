import Whiteout.Statement.Simulator.Capped
/-! # The simulated machine and one sample of MLWE -/

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof

instance runK_markov {X : Type} [MeasurableSpace X] (S : ℕ → Kernel X X) [∀ n, IsMarkovKernel (S n)]
    (n : ℕ) : IsMarkovKernel (runK S n) := by
  induction n with
  | zero => unfold runK; infer_instance
  | succ n ih => unfold runK; infer_instance

lemma run_eq_runK {X : Type} [MeasurableSpace X] (S : ℕ → Kernel X X) (ν : Measure X) (n : ℕ) :
    AdaptiveHints.Proof.run S ν n = runK S n ∘ₘ ν := by
  induction n with
  | zero => simp [AdaptiveHints.Proof.run, runK]
  | succ n ih => rw [AdaptiveHints.Proof.run, ih, runK, Measure.comp_assoc]

variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ}

noncomputable def simK (H : Hyp P L w) (n : ℕ) : Kernel (X4 τ × E τ.κ) (X4 τ) :=
  ((runK (fun _ => (call 𝒜 L).sim (layout H)) n).comap
    (fun p : X4 τ × E τ.κ => (p.1, (fun _ => (layout H).dflt, p.2))) (by fun_prop)).map Prod.fst

instance (H : Hyp P L w) (n : ℕ) : IsMarkovKernel (simK 𝒜 H n) :=
  Kernel.IsMarkovKernel.map _ measurable_fst

lemma viewSim_eq (H : Hyp P L w) (ν : Measure (X4 τ)) [SFinite ν] (γ : Measure (E τ.κ)) [SFinite γ]
    (n : ℕ) : viewSim (layout H) (fun _ => call 𝒜 L) ν γ n = simK 𝒜 H n ∘ₘ (ν.prod γ) := by
  have hm : Measurable (fun p : X4 τ × E τ.κ =>
      ((p.1, (fun _ => (layout H).dflt, p.2)) : X4 τ × ((τ.Ct → E τ.κ × τ.Z) × E τ.κ))) := by fun_prop
  rw [viewSim, run_eq_runK, initSim, simK, Measure.fst, ← Measure.map_comp _ _ measurable_fst]
  congr 1
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    lintegral_map hg.lintegral_kernel hm]
  rfl
instance : IsMarkovKernel (startK P L) := by unfold startK; infer_instance

noncomputable def simOutK (H : Hyp P L w) (n : ℕ) : Kernel (τ.G × (τ.κ → ℝ)) (X4 τ) :=
  simK 𝒜 H n ∘ₖ startK P L

instance (H : Hyp P L w) (n : ℕ) : IsMarkovKernel (simOutK 𝒜 H n) := by
  unfold simOutK; infer_instance

lemma simOut_eq (H : Hyp P L w) (n : ℕ) : simOut 𝒜 H n = simOutK 𝒜 H n := by
  funext th
  rw [simOut, viewSim_eq, simOutK, Kernel.comp_apply, startK, Kernel.prod_apply]
  rfl

lemma measurable_simOut (H : Hyp P L w) (n : ℕ) : Measurable (simOut 𝒜 H n) := by
  rw [simOut_eq]; exact (simOutK 𝒜 H n).measurable

instance simOut_prob (H : Hyp P L w) (n : ℕ) (th : τ.G × (τ.κ → ℝ)) :
    IsProbabilityMeasure (simOut 𝒜 H n th) := by
  rw [simOut_eq]; infer_instance

lemma measurable_viewSim_dirac (H : Hyp P L w) (ν : Measure (X4 τ)) [IsProbabilityMeasure ν] (n : ℕ) :
    Measurable fun V : E τ.κ => viewSim (layout H) (fun _ => call 𝒜 L) ν (Measure.dirac V) n := by
  have : (fun V : E τ.κ => viewSim (layout H) (fun _ => call 𝒜 L) ν (Measure.dirac V) n) =
      (simK 𝒜 H n ∘ₖ (Kernel.const (E τ.κ) ν ×ₖ Kernel.id)) := by
    funext V
    rw [viewSim_eq, Kernel.comp_apply, Kernel.prod_apply]; rfl
  rw [this]; exact Kernel.measurable _

lemma viewSim_bind (H : Hyp P L w) (ν : Measure (X4 τ)) [IsProbabilityMeasure ν]
    (γ : Measure (E τ.κ)) [IsProbabilityMeasure γ] (n : ℕ) :
    viewSim (layout H) (fun _ => call 𝒜 L) ν γ n =
      γ.bind fun V => viewSim (layout H) (fun _ => call 𝒜 L) ν (Measure.dirac V) n := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have hg1 : Measurable fun y => ∫⁻ z, g z ∂simK 𝒜 H n y := hg.lintegral_kernel
  rw [Measure.lintegral_bind (measurable_viewSim_dirac 𝒜 H ν n).aemeasurable hg.aemeasurable,
    viewSim_eq, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    lintegral_prod_symm' _ hg1]
  refine lintegral_congr fun V => ?_
  rw [viewSim_eq, Measure.lintegral_bind (Kernel.aemeasurable _) hg.aemeasurable,
    lintegral_prod_symm' _ hg1, lintegral_dirac' _ hg1.lintegral_prod_left']

lemma measurableSet_WinX (P : Par τ) (𝒜 : Adv τ) : MeasurableSet (WinX P 𝒜) :=
  (Set.to_countable _).measurableSet

end Whiteout.General
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
namespace Whiteout.General
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ}

lemma ae_pmf {X : Type} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X] (p : PMF X)
    {Q : X → Prop} (h : ∀ x ∈ p.support, Q x) : ∀ᵐ x ∂p.toMeasure, Q x := by
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (Set.to_countable _).measurableSet]
  exact Set.disjoint_left.2 fun x hx hq => hq (h x hx)

lemma Hyp.W0_posDef (H : Hyp P L w) : L.W0.PosDef := by
  rw [Led.W0, posDef_diagonal_iff]; intro i; have := H.sound.s0_pos i; positivity
lemma Hyp.β_pos (H : Hyp P L w) : 0 < L.β := mul_pos H.sound.wS_pos H.sound.Bc_pos

lemma Hyp.B0_nonneg (H : Hyp P L w) : 0 ≤ L.B0 :=
  add_nonneg (mul_nonneg (sub_nonneg.2 (by exact_mod_cast H.sound.f_le_N)) H.sound.Bsig_nonneg)
    H.sound.slack_nonneg

lemma Hyp.B_pos (H : Hyp P L w) : 0 < L.B := by
  have := H.β_pos; have := H.B0_nonneg; unfold Led.B; positivity

lemma Hyp.inv_eq (H : Hyp P L w) : (L.B • L.W0)⁻¹ = diagonal fun i => L.sg i ^ 2 := by
  refine inv_eq_right_inv ?_
  rw [Led.W0, ← diagonal_smul, diagonal_mul_diagonal, ← diagonal_one]
  congr 1 with i
  have := H.sound.s0_pos i
  have := H.B_pos
  simp only [Pi.smul_apply, smul_eq_mul, Led.sg, div_pow, Real.sq_sqrt H.B_pos.le]
  field_simp

lemma real5_le (H : Hyp P L w) (h45 : Step45 𝒜 H) (hr : StepReq 𝒜 H) (hS : Smoothing P w)
    (s : τ.Z) (n : ℕ) :
    real5 𝒜 H s n (WinX P 𝒜) ≤ R6 w n *
      ∫⁻ y, simOut 𝒜 H n (P.Abar s, fun i => (s i : ℝ) + y i) (WinX P 𝒜) ∂(Gd 0 L.sg) := by
  have h := real_within_sim_one_hint (layout H) (fun _ => call 𝒜 L) (items H) (fun _ => hintData 𝒜 H)
    H.α_ge (by simp) hS H.W0_posDef H.B0_nonneg (k := 9) (by norm_num) H.β_pos (intE s)
    (startX P (P.Abar s)).toMeasure
    (ae_pmf _ fun x hx => by
      rw [startX, PMF.support_map] at hx
      obtain ⟨sc, -, rfl⟩ := hx
      refine ⟨fun j hj => hj, ?_⟩
      simp [Layout.ledger, layout, Led.B, Led.Tm, Y4.start])
    (fun n => by
      have e := h45 s n
      rw [real5] at e
      rw [e]
      refine ae_pmf _ fun x hx => ?_
      rw [PMF.support_map] at hx
      obtain ⟨p, hp, rfl⟩ := hx
      exact hr s n p hp) n
  have h1 := h.1 (WinX P 𝒜)
  rw [Measure.smul_apply, smul_eq_mul] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  have hB : L.B0 + 9 * L.β = L.B := rfl
  have hmv : Measurable (mv (L.B • L.W0)) := (mv _).continuous.measurable
  have : IsProbabilityMeasure ((N (intE s) (L.B • L.W0)⁻¹).map (mv (L.B • L.W0))) :=
    (Measure.isProbabilityMeasure_map_iff hmv.aemeasurable).2 inferInstance
  have hF : Measurable fun V : E τ.κ => viewSim (layout H) (fun _ => call 𝒜 L)
      (startX P (P.Abar s)).toMeasure (Measure.dirac V) n (WinX P 𝒜) :=
    (Measure.measurable_coe (measurableSet_WinX P 𝒜)).comp (measurable_viewSim_dirac 𝒜 H _ n)
  rw [hB, viewSim_bind, Measure.bind_apply (measurableSet_WinX P 𝒜)
    (measurable_viewSim_dirac 𝒜 H _ n).aemeasurable, lintegral_map hF hmv, H.inv_eq, N_diag_eq_map,
    lintegral_map (f := fun u => viewSim (layout H) (fun _ => call 𝒜 L)
      (startX P (P.Abar s)).toMeasure (Measure.dirac (mv (L.B • L.W0) u)) n (WinX P 𝒜))
      (hF.comp hmv) (by fun_prop), Compose.Gd_shift,
    lintegral_map (f := fun y : τ.κ → ℝ => viewSim (layout H) (fun _ => call 𝒜 L)
      (startX P (P.Abar s)).toMeasure (Measure.dirac (mv (L.B • L.W0) (WithLp.toLp 2 y))) n
      (WinX P 𝒜)) ((hF.comp hmv).comp (by fun_prop)) (by fun_prop)]
  rfl

lemma win4_eq (H : Hyp P L w) (h45 : Step45 𝒜 H) (n : ℕ) :
    win4 P 𝒜 L.fit n = ∫⁻ s, real5 𝒜 H s n (WinX P 𝒜) ∂(D w.pi 0) := by
  rw [← H.Dk_eq, lintegral_countable', win4, Pr, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun s => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), mul_comm, h45 s n,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (measurableSet_WinX P 𝒜),
    PMF.toOuterMeasure_map_apply]
  rfl

lemma win6_eq (H : Hyp P L w) (n : ℕ) :
    win6 𝒜 H n = ∫⁻ s, ∫⁻ y, simOut 𝒜 H n (P.Abar s, fun i => (s i : ℝ) + y i) (WinX P 𝒜)
      ∂(Gd 0 L.sg) ∂(D w.pi 0) := by
  have := isProbabilityMeasure_D (fun i => (H.widths i).p_pos) (0 : τ.κ → ℝ)
  have hA : Measurable (Prod.map P.Abar (id : (τ.κ → ℝ) → τ.κ → ℝ)) :=
    (measurable_of_countable _).prodMap measurable_id
  have hT : Measurable fun x : (τ.κ → ℤ) × (τ.κ → ℝ) => (x.1, fun i => (x.1 i : ℝ) + x.2 i) :=
    measurable_from_prod_countable_right fun s => by fun_prop
  have hG : Measurable fun th => simOut 𝒜 H n th (WinX P 𝒜) :=
    (Measure.measurable_coe (measurableSet_WinX P 𝒜)).comp (measurable_simOut 𝒜 H n)
  rw [win6, Measure.bind_apply (measurableSet_WinX P 𝒜) (measurable_simOut 𝒜 H n).aemeasurable,
    lintegral_map hG hA, Rounded.realLaw,
    lintegral_map (f := fun x => simOut 𝒜 H n (Prod.map P.Abar id x) (WinX P 𝒜)) (hG.comp hA) hT,
    lintegral_prod (fun x : (τ.κ → ℤ) × (τ.κ → ℝ) =>
      simOut 𝒜 H n (Prod.map P.Abar id (x.1, fun i => (x.1 i : ℝ) + x.2 i)) (WinX P 𝒜))
      ((hG.comp hA).comp hT).aemeasurable]
  rfl

theorem step46 (H : Hyp P L w) (h45 : Step45 𝒜 H) (hr : StepReq 𝒜 H) : Step46 𝒜 H := by
  intro hS n
  rw [win4_eq 𝒜 H h45, win6_eq, ← lintegral_const_mul _ (measurable_of_countable _)]
  exact lintegral_mono fun s => real5_le 𝒜 H h45 hr hS s n

theorem step67 (H : Hyp P L w) : Step67 𝒜 H := by
  intro n
  have hsm : ∀ i, 0 < w.sm i := fun i => (H.widths i).sm_pos
  have h2 : Within _ _ _ := Rounded.map_real_within P.Abar H.widths H.α_ge H.sm_ge
  have h3 := (h2.comp_same (simOutK 𝒜 H n)).1 (WinX P 𝒜)
  rw [Measure.smul_apply, smul_eq_mul] at h3
  have hK := Rounded.measurable_mapK P.Abar L.sg w.a hsm
  have hb : Measurable fun x => (Rounded.mapK P.Abar L.sg w.a w.sm x).bind (simOutK 𝒜 H n) :=
    (Measure.measurable_bind' (simOutK 𝒜 H n).measurable).comp hK
  rw [Measure.bind_bind hK.aemeasurable (simOutK 𝒜 H n).aemeasurable,
    Measure.bind_apply (measurableSet_WinX P 𝒜) hb.aemeasurable] at h3
  simp only [win6, B1, simOut_eq]
  exact h3

end Whiteout.General
end
