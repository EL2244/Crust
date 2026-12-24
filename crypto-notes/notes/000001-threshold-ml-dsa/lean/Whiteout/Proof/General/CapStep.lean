import Whiteout.Proof.General.CapDefs
import Whiteout.Proof.General.Solve
import Whiteout.Proof.General.StepClock
/-! # One step of the simulator against its capped form -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w)

lemma w01 (x : (X4 τ × E τ.κ) × Try τ) : ((call 𝒜 L).sel (layout H)).wSim.w x = 0 ∨
    ((call 𝒜 L).sel (layout H)).wSim.w x = 1 := by
  simp only [Sel.wSim, Sel.wReal, Call.sel, call]
  split
  · split_ifs <;> simp
  · simp

lemma K_open_eq (y : Y4 τ) (tab : Tab τ) (v : τ.Ct → E τ.κ × τ.Z) (V : E τ.κ) (h : y.op P 𝒜 = 1) :
    Solve.K 𝒜 H ((y, tab), (v, V)) =
      (((call 𝒜 L).sel (layout H)).openSim (layout H).P (layout H).hP ((y, fun _ => none), V)).map
        fun q => openG 𝒜 L (((y, tab), (v, V)), q) := by
  have hmo : Measurable fun q : Try τ => openG 𝒜 L (((y, tab), (v, V)), q) :=
    (measurable_openG 𝒜).comp measurable_prodMk_left
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hmo, Solve.lintegral_K 𝒜 H (y, tab) v V hf]
  dsimp only
  rw [h]
  change ∫⁻ q, _ ∂((call 𝒜 L).openSim (layout H) _) = _
  rw [Call.openSim, Solve.lintegral_par_inner _ _ ((call 𝒜 L).measurable_gOpenSim (layout H)) _
    (f := fun q : X4 τ × ((E τ.κ × τ.Z) × E τ.κ) =>
      f (q.1, (Function.update v (y.slot P 𝒜) q.2.1, q.2.2)))
    (hf.comp (Solve.measurable_wb v _)), Kernel.comap_apply, Solve.openSim_tab 𝒜 H y tab fun _ => none]
  refine lintegral_congr fun q => ?_
  have e : ((call 𝒜 L).gOpenSim (layout H) (((y, tab), (v (y.slot P 𝒜), V)), q)).1 =
      (((y, tab), q.1), P.Abar q.2.2 - P.cGO (recT 𝒜 L y q.1)) := rfl
  rw [e, Solve.afterOpen_eq, lintegral_dirac]
  rfl

theorem kOpen1 : KOpen1 𝒜 H := by
  rintro ⟨⟨y, tab⟩, v, V⟩ hop F hF
  set σ := (call 𝒜 L).sel (layout H)
  have hmo : Measurable fun q : Try τ => openG 𝒜 L (((y, tab), (v, V)), q) :=
    (measurable_openG 𝒜).comp measurable_prodMk_left
  have hw : ∀ q, σ.wSim.w (((y, fun _ => none), V), q) =
      {q | ((((y, tab), (v, V)) : X4 τ × Hid τ), q) ∈ accS 𝒜 H}.indicator 1 q := by
    intro q
    rcases w01 𝒜 H (((y, fun _ => none), V), q) with h0 | h0
    · have : q ∉ {q | ((((y, tab), (v, V)) : X4 τ × Hid τ), q) ∈ accS 𝒜 H} := by
        simp only [Set.mem_ofPred_eq, accS, not_not]; exact h0
      rw [Set.indicator_of_notMem this, h0]
    · have : q ∈ {q | ((((y, tab), (v, V)) : X4 τ × Hid τ), q) ∈ accS 𝒜 H} := by
        simp only [Set.mem_ofPred_eq, accS]; rw [h0]; exact one_ne_zero
      rw [Set.indicator_of_mem this, h0, Pi.one_apply]
  have hms : MeasurableSet {q | ((((y, tab), (v, V)) : X4 τ × Hid τ), q) ∈ accS 𝒜 H} :=
    measurable_prodMk_left (measurableSet_accS 𝒜 H)
  have hmass : tryT 𝒜 H ((y, tab), (v, V)) {q | ((((y, tab), (v, V)) : X4 τ × Hid τ), q) ∈ accS 𝒜 H} =
      AdaptiveHints.Proof.mass (σ.trySim (layout H).P (layout H).hP) σ.wSim ((y, fun _ => none), V) := by
    rw [AdaptiveHints.Proof.mass, ← lintegral_indicator_one hms]
    exact lintegral_congr fun q => (hw q).symm
  rw [hmass, K_open_eq 𝒜 H y tab v V hop, lintegral_map hF hmo]
  change AdaptiveHints.Proof.mass (σ.trySim (layout H).P (layout H).hP) σ.wSim ((y, fun _ => none), V) *
    ∫⁻ a, F (openG 𝒜 L (((y, tab), (v, V)), a))
      ∂(normW (σ.trySim (layout H).P (layout H).hP) σ.wSim ((y, fun _ => none), V)) = _
  rw [mass_mul_lintegral_normW _ _ _ (f := fun a => F (openG 𝒜 L (((y, tab), (v, V)), a))) (hF.comp hmo)]
  refine lintegral_congr fun q => ?_
  change σ.wSim.w (((y, fun _ => none), V), q) * _ = _
  rw [hw q]
  by_cases hq : q ∈ {q | ((((y, tab), (v, V)) : X4 τ × Hid τ), q) ∈ accS 𝒜 H}
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, Pi.one_apply, one_mul]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, zero_mul]

lemma K_reveal_eq (y : Y4 τ) (tab : Tab τ) (v : τ.Ct → E τ.κ × τ.Z) (V : E τ.κ) (h : y.op P 𝒜 = 2) :
    Solve.K 𝒜 H ((y, tab), (v, V)) = Measure.dirac
      ((y.afterReveal P 𝒜 (v (y.slot P 𝒜)).2, tab), (Function.update v (y.slot P 𝒜) (0, 0), V)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Solve.lintegral_K 𝒜 H (y, tab) v V hf, lintegral_dirac' _ hf]
  dsimp only
  rw [h]
  change ∫⁻ q, _ ∂((call 𝒜 L).reveal (layout H) (E τ.κ) _) = _
  rw [Call.reveal, Solve.lintegral_par_det _ _ _
    (f := fun q : X4 τ × ((E τ.κ × τ.Z) × E τ.κ) =>
      f (q.1, (Function.update v (y.slot P 𝒜) q.2.1, q.2.2)))
    (hf.comp (Solve.measurable_wb v _))]
  simp only [call, Kernel.deterministic_apply, lintegral_dirac]
  rfl

lemma K_withdraw_eq (y : Y4 τ) (tab : Tab τ) (v : τ.Ct → E τ.κ × τ.Z) (V : E τ.κ) (h : y.op P 𝒜 = 3) :
    Solve.K 𝒜 H ((y, tab), (v, V)) = Measure.dirac
      ((y.afterWithdraw P 𝒜, tab), (Function.update v (y.slot P 𝒜) (0, 0),
        V + aMap ((P.CzO (y.rcd (y.slot P 𝒜)).1).map (Int.cast : ℤ → ℝ)) (L.Γ (y.slot P 𝒜))
          (v (y.slot P 𝒜)).1)) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Solve.lintegral_K 𝒜 H (y, tab) v V hf, lintegral_dirac' _ hf]
  dsimp only
  rw [h]
  change ∫⁻ q, _ ∂((call 𝒜 L).withdrawSim (layout H) _) = _
  rw [Call.withdrawSim, Solve.lintegral_par_det _ _ _
    (f := fun q : X4 τ × ((E τ.κ × τ.Z) × E τ.κ) =>
      f (q.1, (Function.update v (y.slot P 𝒜) q.2.1, q.2.2)))
    (hf.comp (Solve.measurable_wb v _))]
  simp only [call, Kernel.deterministic_apply, lintegral_dirac]
  rfl

lemma measurableSet_inv : MeasurableSet {q : X4 τ × Hid τ | Clock.Inv L q.1.1} :=
  measurable_fst (measurable_fst (Set.to_countable {y : Y4 τ | Clock.Inv L y}).measurableSet)

lemma inv_K (q : X4 τ × Hid τ) (I : Clock.Inv L q.1.1) (hop : q.1.1.op P 𝒜 ≠ 1) :
    ∀ᵐ q' ∂(Solve.K 𝒜 H q), Clock.Inv L q'.1.1 := by
  obtain ⟨⟨y, tab⟩, v, V⟩ := q
  have S := H.sound
  have hcase : y.op P 𝒜 = 0 ∨ y.op P 𝒜 = 2 ∨ y.op P 𝒜 = 3 := by
    revert hop; generalize y.op P 𝒜 = k; intro h; fin_cases k <;> simp_all
  rcases hcase with h | h | h
  · rw [Solve.K_plain 𝒜 H _ _ h, ae_map_iff (by fun_prop) (measurableSet_inv (P := P) (τ := τ))]
    filter_upwards [Solve.ae_support (plainX P 𝒜 (y, tab))] with x hx
    exact Clock.inv_plainX 𝒜 S I (by rw [h]; decide) hx
  · rw [K_reveal_eq 𝒜 H y tab v V h]
    exact (ae_dirac_iff (measurableSet_inv (P := P) (τ := τ))).2 (I.reveal 𝒜 S h _)
  · rw [K_withdraw_eq 𝒜 H y tab v V h]
    exact (ae_dirac_iff (measurableSet_inv (P := P) (τ := τ))).2 (I.withdraw 𝒜 S h)

lemma inv_openG (q : X4 τ × Hid τ) (I : Clock.Inv L q.1.1) (hop : q.1.1.op P 𝒜 = 1) (t : Try τ)
    (ht : (q, t) ∈ accS 𝒜 H) : Clock.Inv L (openG 𝒜 L (q, t)).1.1 := by
  obtain ⟨i, ct, ha⟩ := Clock.op_one_addr 𝒜 hop
  obtain ⟨h1, h2⟩ := Clock.op_one 𝒜 ha hop
  have hsl : q.1.1.slot P 𝒜 = ct := by simp [Y4.slot, ha]
  have hJ : ¬ P.isSel ct ∨ q.1.1.pick P i ct t.1.2
      (P.Abar t.2.2 - P.cGO (recT 𝒜 L q.1.1 t.1)) = t.1.1 := by
    simp only [accS, Set.mem_ofPred_eq, Sel.wSim, Sel.wReal, Call.sel, call, ha] at ht
    by_contra hc
    push Not at hc
    simp only [recT, hsl] at hc ht
    rw [if_neg (by tauto)] at ht
    exact ht rfl
  simp only [openG, Solve.openY, ha]
  have e : q.1.1.chal P L.fit (q.1.1.slot P 𝒜) t.1.1 t.1.2 = q.1.1.chal P L.fit ct t.1.1 t.1.2 := by
    rw [hsl]
  simpa [recT, hsl] using General.StepClock.inv_open4 H.sound I h1 h2 t.1.1 t.1.2 _ hJ

end Whiteout.General.Cap
