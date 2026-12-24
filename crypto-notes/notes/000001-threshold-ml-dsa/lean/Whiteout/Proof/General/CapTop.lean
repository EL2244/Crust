import Whiteout.Proof.General.Acceptance
import Whiteout.Proof.General.CapRun
/-! # The hops with the capped reductions -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {τ : Ty} [Nonempty τ.Salt]

lemma B1_le {P : Par τ} (𝒜 : Adv τ) {L : Led P} {w : Wid τ} (H : Hyp P L w) (hS : Smoothing P w)
    (Lc n : ℕ) :
    ∫⁻ x, B1 𝒜 H n x ∂(Rounded.inReal P.Abar w.a) ≤
      n * (1 - m0c w) ^ Lc + ∫⁻ x, B1c 𝒜 H Lc n x ∂(Rounded.inReal P.Abar w.a) := by
  have hsm : ∀ i, 0 < w.sm i := fun i => (H.widths i).sm_pos
  have hW := measurableSet_WinX P 𝒜
  have hpt : ∀ x, B1 𝒜 H n x ≤ B1c 𝒜 H Lc n x + n * (1 - m0c w) ^ Lc := fun x => by
    have := isProbabilityMeasure_D hsm x.1
    have : IsProbabilityMeasure (Rounded.mapK P.Abar L.sg w.a w.sm x) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
    rw [B1, B1c, Measure.bind_apply hW (measurable_simOut 𝒜 H n).aemeasurable,
      Measure.bind_apply hW (Kernel.aemeasurable _)]
    calc ∫⁻ th, simOut 𝒜 H n th (WinX P 𝒜) ∂(Rounded.mapK P.Abar L.sg w.a w.sm x)
        ≤ ∫⁻ th, (capOut 𝒜 H Lc n th (WinX P 𝒜) + n * (1 - m0c w) ^ Lc)
            ∂(Rounded.mapK P.Abar L.sg w.a w.sm x) :=
          lintegral_mono fun th => sim_le_cap 𝒜 H hS (capMass (𝒜 := 𝒜) H) Lc n th
      _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have : IsProbabilityMeasure (Rounded.inReal P.Abar w.a) := by
    unfold Rounded.inReal
    exact (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by
      exact Rounded.measurable_frac.prodMk ((measurable_of_countable _).comp Rounded.measurable_rnd)))).2 inferInstance
  calc ∫⁻ x, B1 𝒜 H n x ∂(Rounded.inReal P.Abar w.a)
      ≤ ∫⁻ x, (B1c 𝒜 H Lc n x + n * (1 - m0c w) ^ Lc) ∂(Rounded.inReal P.Abar w.a) := lintegral_mono hpt
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
        add_comm]

end Whiteout.General.Cap
