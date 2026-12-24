import Graupel.Proof.Delivery.IdealAccept
import Graupel.Proof.Delivery.IdealX
import Graupel.Proof.Delivery.Share
/-! # Graupel: the hint as a factor, proved -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live
open scoped ENNReal

/-- The draws that come before the matrix and the pads matter. -/
structure Rest where
  (φ : Residues) (s : Pair) (Γ : Gamma) (pick : Option (Fin 16 × Challenge)) (u : Party → Use.Coins .wideNoise)
  (u' : Party → Use.Coins .narrowNoise)
def Rest.draw (r : Rest) (x : Mat × (Party → Vec 6 Fq)) : Draw := ⟨r.φ, r.s, r.Γ, x.1, r.pick, r.u, r.u', x.2⟩
def restLaw : PMF Rest := (unif Residues).bind fun φ => testedKey.bind fun s => (roundedGamma (gammaCentre s)).bind fun Γ =>
  challengeDraw.bind fun pick => (unif (Party → Use.Coins .wideNoise)).bind fun u =>
    (unif (Party → Use.Coins .narrowNoise)).bind fun u' => PMF.pure ⟨φ, s, Γ, pick, u, u'⟩
/-- The matrix and the pads may be drawn last. -/
theorem drawLaw_split : drawLaw = restLaw.bind fun r => padLaw.map r.draw := by
  rw [drawLaw_eq, restLaw]
  simp only [PMF.bind_bind, PMF.pure_bind, padLaw, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun φ => congrArg _ (funext fun s => congrArg _ (funext fun Γ => ?_)))
  rw [PMF.bind_comm (unif Mat) challengeDraw]
  refine congrArg _ (funext fun pick => ?_)
  rw [PMF.bind_comm (unif Mat) (unif (Party → Use.Coins .wideNoise))]
  refine congrArg _ (funext fun u => ?_)
  rw [PMF.bind_comm (unif Mat) (unif (Party → Use.Coins .narrowNoise))]
  refine congrArg _ (funext fun u' => congrArg _ (funext fun A => ?_))
  rw [← PMF.bind_pure_comp]
  rfl
theorem restLaw_mem {r : Rest} (h : r ∈ restLaw.support) : r.s ∈ testedKey.support ∧ r.pick ∈ challengeDraw.support := by
  rw [restLaw] at h
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at h
  obtain ⟨φ, -, s, hs, Γ, -, pick, hp, u, -, u', -, rfl⟩ := h
  exact ⟨hs, hp⟩
theorem outer_one {α : Type} (p : PMF α) : p.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]; simp
/-- A draw whose first part meets B and whose hint is light: at least 1 - h of B, when the hint is heavy with chance at
most h over the matrix and the pads at each first part that meets B. -/
theorem factor {B : Rest → Prop} {H : Rest → Mat × (Party → Vec 6 Fq) → Prop} {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (bound : ∀ r ∈ restLaw.support, B r → padLaw.toOuterMeasure {x | H r x} ≤ ENNReal.ofReal h) :
    (1 - h) * chance drawLaw (fun d => B ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩) ≤
      chance drawLaw (fun d => B ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩ ∧ ¬ H ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩ (d.A, d.P)) := by
  unfold chance
  rw [drawLaw_split, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  have lhs : ∀ r : Rest, (padLaw.map r.draw).toOuterMeasure {d | B ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩} = if B r then 1 else 0 := by
    intro r
    rw [PMF.toOuterMeasure_map_apply]
    have pre : r.draw ⁻¹' {d | B ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩} = {_x | B r} := rfl
    rw [pre]
    by_cases hb : B r
    · rw [if_pos hb, ← outer_one padLaw]; congr 1; ext x; simp [hb]
    · rw [if_neg hb]; simp [hb]
  simp only [lhs]
  rw [← ENNReal.toReal_ofReal (show 0 ≤ 1 - h by linarith), ← ENNReal.toReal_mul, ← ENNReal.tsum_mul_left]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc _ ≤ ∑' r, restLaw r * 1 := ENNReal.tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (by
          rw [PMF.toOuterMeasure_map_apply]; exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans (outer_one _).le) (by positivity)
      _ = 1 := by simp)) (ENNReal.tsum_le_tsum fun r => ?_)
  by_cases hr : r ∈ restLaw.support
  · by_cases hb : B r
    · rw [if_pos hb, mul_one, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [PMF.toOuterMeasure_map_apply]
      have hb' := bound r hr hb
      have set : r.draw ⁻¹' {d | B ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩ ∧ ¬ H ⟨d.φ, d.s, d.Γ, d.pick, d.u, d.u'⟩ (d.A, d.P)} =
          {x | H r x}ᶜ := by ext x; simp [Rest.draw, hb]
      rw [set, outer_compl padLaw]
      calc ENNReal.ofReal (1 - h) = 1 - ENNReal.ofReal h := by rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
        _ ≤ 1 - padLaw.toOuterMeasure {x | H r x} := tsub_le_tsub_left hb' _
    · rw [if_neg hb, mul_zero, mul_zero]; exact bot_le
  · rw [(PMF.apply_eq_zero_iff _ _).2 hr]; simp
end Graupel.Luck.Ideal
