import Whiteout.Proof.General.CapStep
import Whiteout.Proof.General.Loop
/-! # A run of the simulator against its capped form -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt] {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w)

lemma lintegral_runK {X : Type} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K] :
    ∀ n {f : X → ℝ≥0∞}, Measurable f → ∀ x, ∫⁻ y, f y ∂(runK (fun _ => K) n x) = val K f n x
  | 0, f, hf, x => by rw [runK, Kernel.id_apply, lintegral_dirac' _ hf]; rfl
  | n + 1, f, hf, x => by
    rw [runK, Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
      lintegral_runK K n hf.lintegral_kernel x, val_succ']

omit [Nonempty τ.Salt] in
lemma m0c_ne_zero (hS : Smoothing P w) : m0c w ≠ 0 := by
  unfold m0c
  refine (ENNReal.div_pos_iff.2 ⟨?_, by simp⟩).ne'
  exact (ENNReal.ofReal_pos.2 (loS_pos hS.lt_one _)).ne'

theorem val_le (hS : Smoothing P w) (hM : CapMass 𝒜 H) {f : X4 τ × Hid τ → ℝ≥0∞} (hf : Measurable f)
    (h1 : ∀ x, f x ≤ 1) (Lc : ℕ) : ∀ (k : ℕ) (q : X4 τ × Hid τ), Clock.Inv L q.1.1 →
      val (Solve.K 𝒜 H) f k q ≤ val (Kc 𝒜 H Lc) f k q + k * (1 - m0c w) ^ Lc := by
  intro k
  induction k with
  | zero => intro q _; simp [val]
  | succ k ih =>
    intro q I
    have hg := measurable_val (Solve.K 𝒜 H) hf k
    have hgc := measurable_val (Kc 𝒜 H Lc) hf k
    have hgc1 := val_le_one (Kc 𝒜 H Lc) h1 k
    set ε := (1 - m0c w) ^ Lc with hε
    have hkk : (k : ℝ≥0∞) * ε + ε = ((k + 1 : ℕ) : ℝ≥0∞) * ε := by push_cast; ring
    by_cases hop : q.1.1.op P 𝒜 = 1
    · have hK : Kc 𝒜 H Lc q = capOpen 𝒜 H Lc q := by
        simp only [Kc, Kernel.piecewise_apply, Set.mem_ofPred_eq, hop, if_true]
      set T := tryT 𝒜 H q
      set s := {t : Try τ | (q, t) ∈ accS 𝒜 H} with hs
      have hms : MeasurableSet s := measurable_prodMk_left (measurableSet_accS 𝒜 H)
      set Z := T s
      have hZm : m0c w ≤ Z := hM hS q I hop
      have hZ0 : Z ≠ 0 := fun h => m0c_ne_zero hS (le_zero_iff.1 (h ▸ hZm))
      have hZt : Z ≠ ⊤ := measure_ne_top _ _
      have hmo : Measurable fun t : Try τ => openG 𝒜 L (q, t) :=
        (measurable_openG 𝒜).comp measurable_prodMk_left
      set A := ∫⁻ t, s.indicator (fun t => val (Kc 𝒜 H Lc) f k (openG 𝒜 L (q, t))) t ∂T
      have e1 : Z * val (Solve.K 𝒜 H) f (k + 1) q ≤ A + Z * (k * ε) := by
        change Z * ∫⁻ x, val (Solve.K 𝒜 H) f k x ∂(Solve.K 𝒜 H q) ≤ _
        rw [kOpen1 𝒜 H q hop _ hg]
        have hsplit : ∀ t, s.indicator (fun t => val (Kc 𝒜 H Lc) f k (openG 𝒜 L (q, t)) + k * ε) t =
            s.indicator (fun t => val (Kc 𝒜 H Lc) f k (openG 𝒜 L (q, t))) t +
              s.indicator (fun _ => (k : ℝ≥0∞) * ε) t := fun t => by
          by_cases ht : t ∈ s <;> simp [ht]
        calc ∫⁻ t, s.indicator (fun t => val (Solve.K 𝒜 H) f k (openG 𝒜 L (q, t))) t ∂T
            ≤ ∫⁻ t, s.indicator (fun t => val (Kc 𝒜 H Lc) f k (openG 𝒜 L (q, t)) + k * ε) t ∂T := by
              refine lintegral_mono fun t => ?_
              by_cases ht : t ∈ s
              · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
                exact ih _ (inv_openG 𝒜 H q I hop t ht)
              · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
          _ = A + Z * (k * ε) := by
              have hm2 : Measurable fun t => s.indicator
                  (fun t => val (Kc 𝒜 H Lc) f k (openG 𝒜 L (q, t))) t := (hgc.comp hmo).indicator hms
              rw [lintegral_congr hsplit, lintegral_add_left hm2, lintegral_indicator_const hms, mul_comm]
      have hA : A ≤ Z := by
        calc A ≤ ∫⁻ t, s.indicator 1 t ∂T :=
              lintegral_mono fun t => Set.indicator_le_indicator (hgc1 _)
          _ = Z := lintegral_indicator_one hms
      have hu1 : Z⁻¹ * A ≤ 1 :=
        (mul_le_mul' le_rfl hA).trans (ENNReal.inv_mul_cancel hZ0 hZt).le
      have hZu : Z * (Z⁻¹ * A) = A := by rw [← mul_assoc, ENNReal.mul_inv_cancel hZ0 hZt, one_mul]
      have hcap := capLoop_bound (tryT 𝒜 H) (accS 𝒜 H) (measurableSet_accS 𝒜 H) (openG 𝒜 L)
        (measurable_openG 𝒜) q hgc hu1 hZu Lc
      have e2 : val (Kc 𝒜 H Lc) f (k + 1) q = ∫⁻ x, val (Kc 𝒜 H Lc) f k x ∂(capOpen 𝒜 H Lc q) := by
        change ∫⁻ x, _ ∂(Kc 𝒜 H Lc q) = _
        rw [hK]
      have e3 : val (Solve.K 𝒜 H) f (k + 1) q ≤ Z⁻¹ * A + k * ε := by
        rw [← ENNReal.mul_le_mul_iff_right hZ0 hZt, mul_add, hZu]; exact e1
      have e4 : (1 - Z) ^ Lc ≤ ε := pow_le_pow_left' (tsub_le_tsub_left hZm 1) Lc
      calc val (Solve.K 𝒜 H) f (k + 1) q ≤ Z⁻¹ * A + k * ε := e3
        _ ≤ (val (Kc 𝒜 H Lc) f (k + 1) q + ε) + k * ε := by
            rw [e2]; exact add_le_add (hcap.trans (add_le_add le_rfl e4)) le_rfl
        _ = _ := by rw [add_assoc, add_comm ε, hkk]
    · have hK : Kc 𝒜 H Lc q = Solve.K 𝒜 H q := by
        simp only [Kc, Kernel.piecewise_apply, Set.mem_ofPred_eq, hop, if_false]
      change ∫⁻ x, val (Solve.K 𝒜 H) f k x ∂(Solve.K 𝒜 H q) ≤
        ∫⁻ x, val (Kc 𝒜 H Lc) f k x ∂(Kc 𝒜 H Lc q) + _
      rw [hK]
      calc ∫⁻ x, val (Solve.K 𝒜 H) f k x ∂(Solve.K 𝒜 H q)
          ≤ ∫⁻ x, (val (Kc 𝒜 H Lc) f k x + k * ε) ∂(Solve.K 𝒜 H q) := by
            refine lintegral_mono_ae ?_
            filter_upwards [inv_K 𝒜 H q I hop] with x hx using ih x hx
        _ = ∫⁻ x, val (Kc 𝒜 H Lc) f k x ∂(Solve.K 𝒜 H q) + k * ε := by
            rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
        _ ≤ _ := by rw [← hkk]; exact add_le_add le_rfl le_self_add

theorem sim_le_cap (hS : Smoothing P w) (hM : CapMass 𝒜 H) (Lc n : ℕ) (th : τ.G × (τ.κ → ℝ)) :
    simOut 𝒜 H n th (WinX P 𝒜) ≤ capOut 𝒜 H Lc n th (WinX P 𝒜) + n * (1 - m0c w) ^ Lc := by
  have hW := measurableSet_WinX P 𝒜
  set f : X4 τ × Hid τ → ℝ≥0∞ := fun q => (Prod.fst ⁻¹' WinX P 𝒜).indicator 1 q
  have hf : Measurable f := measurable_one.indicator (measurable_fst hW)
  have h1 : ∀ q, f q ≤ 1 := fun q => by
    by_cases hq : q ∈ Prod.fst ⁻¹' WinX P 𝒜 <;> simp [f, hq]
  have hsim : ∀ x : X4 τ × E τ.κ, simK 𝒜 H n x (WinX P 𝒜) =
      val (Solve.K 𝒜 H) f n (x.1, (fun _ => (layout H).dflt, x.2)) := by
    intro x
    rw [simK, Kernel.map_apply' _ measurable_fst _ hW, Kernel.comap_apply,
      ← lintegral_indicator_one (measurable_fst hW), lintegral_runK _ n hf]
  have hcap : ∀ x : X4 τ × E τ.κ, capK 𝒜 H Lc n x (WinX P 𝒜) =
      val (Kc 𝒜 H Lc) f n (x.1, (fun _ => (layout H).dflt, x.2)) := by
    intro x
    rw [capK, Kernel.map_apply' _ measurable_fst _ hW, Kernel.comap_apply,
      ← lintegral_indicator_one (measurable_fst hW), lintegral_runK _ n hf]
  have hinv : ∀ᵐ x ∂(startK P L th), Clock.Inv L x.1.1 := by
    have h0 : ∀ᵐ x ∂(startX P th.1).toMeasure, Clock.Inv L x.1 := by
      filter_upwards [Solve.ae_support (startX P th.1)] with x hx
      simp only [startX, PMF.support_map, Set.mem_image] at hx
      obtain ⟨sc, -, rfl⟩ := hx
      exact Clock.inv_start H.sound _
    rw [startK, Kernel.prod_apply]
    exact Measure.quasiMeasurePreserving_fst.ae h0
  rw [simOut_eq, simOutK, capOut, Kernel.comp_apply, Kernel.comp_apply,
    Measure.bind_apply hW (Kernel.aemeasurable _), Measure.bind_apply hW (Kernel.aemeasurable _)]
  calc ∫⁻ x, simK 𝒜 H n x (WinX P 𝒜) ∂(startK P L th)
      ≤ ∫⁻ x, (capK 𝒜 H Lc n x (WinX P 𝒜) + n * (1 - m0c w) ^ Lc) ∂(startK P L th) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hinv] with x hx
        rw [hsim, hcap]
        exact val_le 𝒜 H hS hM hf h1 Lc n _ hx
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]

end Whiteout.General.Cap
