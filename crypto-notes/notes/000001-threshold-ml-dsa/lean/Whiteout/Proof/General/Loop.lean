import Whiteout.Proof.General.Values
import Whiteout.Statement.Simulator.Capped
/-! # A loop with a cap -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace Whiteout.General.Cap
open AdaptiveHints.Proof
variable {H Y : Type} [MeasurableSpace H] [MeasurableSpace Y]
variable (T : Kernel H Y) [IsMarkovKernel T] (s : Set (H × Y)) (hs : MeasurableSet s) (F : H × Y → H)
  (hF : Measurable F)

lemma lintegral_capLoop_succ (L : ℕ) (h : H) {f : H → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(capLoop T s hs F hF (L + 1) h) =
      ∫⁻ y, (if (h, y) ∈ s then f (F (h, y)) else ∫⁻ x, f x ∂(capLoop T s hs F hF L h)) ∂(T h) := by
  have hk : Measurable fun p : H × Y => ∫⁻ x, f x ∂(Kernel.piecewise hs (Kernel.deterministic F hF)
      ((capLoop T s hs F hF L).comap Prod.fst measurable_fst) p) := hf.lintegral_kernel
  rw [capLoop, Kernel.lintegral_comp _ _ _ hf, Kernel.lintegral_id_prod hk]
  refine lintegral_congr fun y => ?_
  rw [Kernel.piecewise_apply]
  split_ifs with hy
  · rw [Kernel.deterministic_apply, lintegral_dirac' _ hf]
  · rw [Kernel.comap_apply]

lemma capLoop_bound (h : H) {f : H → ℝ≥0∞} (hf : Measurable f) {u : ℝ≥0∞} (hu : u ≤ 1)
    (hZu : T h {y | (h, y) ∈ s} * u = ∫⁻ y, {y | (h, y) ∈ s}.indicator (fun y => f (F (h, y))) y ∂(T h))
    (L : ℕ) : u ≤ ∫⁻ x, f x ∂(capLoop T s hs F hF L h) + (1 - T h {y | (h, y) ∈ s}) ^ L := by
  set Z := T h {y | (h, y) ∈ s}
  have hsm : MeasurableSet {y | (h, y) ∈ s} := measurable_prodMk_left hs
  have hZ : Z ≤ 1 := prob_le_one
  have key := loop_bound (e := 0) (err := 0) hu hZ (fun j => ∫⁻ x, f x ∂(capLoop T s hs F hF j h)) L
    (fun j _ => by
      rw [lintegral_capLoop_succ T s hs F hF j h hf]
      have e1 : (fun y => if (h, y) ∈ s then f (F (h, y)) else ∫⁻ x, f x ∂(capLoop T s hs F hF j h)) =
          fun y => {y | (h, y) ∈ s}.indicator (fun y => f (F (h, y))) y +
            {y | (h, y) ∈ s}ᶜ.indicator (fun _ => ∫⁻ x, f x ∂(capLoop T s hs F hF j h)) y := by
        funext y
        by_cases hy : (h, y) ∈ s
        · simp [Set.indicator, hy]
        · simp [Set.indicator, hy]
      have hc : T h {y | (h, y) ∈ s}ᶜ = 1 - Z := by rw [prob_compl_eq_one_sub hsm]
      have hm1 : Measurable fun y => {y | (h, y) ∈ s}.indicator (fun y => f (F (h, y))) y :=
        (hf.comp (hF.comp measurable_prodMk_left)).indicator hsm
      rw [e1, lintegral_add_left hm1,
        lintegral_indicator_const hsm.compl, hc, ← hZu]
      simp [mul_comm])
  simpa using key

lemma capLoop_ae (Q : Set H) (hQ : MeasurableSet Q) (h : H) (h0 : h ∈ Q)
    (hstep : ∀ y, (h, y) ∈ s → F (h, y) ∈ Q) : ∀ L, ∀ᵐ x ∂(capLoop T s hs F hF L h), x ∈ Q := by
  intro L
  rw [ae_iff]
  have hQc : MeasurableSet {x | ¬ x ∈ Q} := hQ.compl
  induction L with
  | zero => simp [capLoop, Kernel.id_apply, Measure.dirac_apply' _ hQc, h0]
  | succ L ih =>
    rw [← lintegral_indicator_one hQc, lintegral_capLoop_succ T s hs F hF L h
      (measurable_one.indicator hQc), lintegral_indicator_one hQc, ih]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    split_ifs with hy
    · simp [Set.indicator, hstep y hy]
    · rfl

end Whiteout.General.Cap
