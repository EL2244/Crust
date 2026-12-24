import Pingo.Ramp.Statement.Written
import Pingo.Ramp.Proof.Cover
import Pingo.Game.Written
import Pingo.Rate.Main
/-! The figures with the tilted draw as a loop. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Finset Common Common.Threshold JointTest Coin

theorem checkedLooped_of (s : Contents.WholeLooped) (p : Scores.Printed) : CheckedLooped := by
  intro _ ρ h C U pass some R N k n K shape ample ramp hC hU all rate Γ κ A fit hN B
  have row := Game.Written.row_of ample
  have pos : (K.deal ρ shape).toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  have room := embeds.2 ρ row ramp premise (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_iff.2 (by norm_num))
    (Real.le_sqrt_of_sq_le (by norm_num)) (Real.sqrt_le_iff.2 (by norm_num))
  exact s Γ κ C (K.handed shape U C) some (K.deal ρ shape) pass R A N k n (proper_of row room.1 hC hU p.2.1
    (fun d hd h => spreads row room.1 d hd (all d h)) ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)) p.2.2 fit rate hN ample _
    ((decides' ρ K shape U premise row room hU).2.1 B)
/-- The two forms of the rule pass on the same draws. -/
theorem same_rate {ρ : Row} {K : Pingo.Ramp} (row : ρ ∈ rows) (s0 : 0 < K.s) :
    (K.deal ρ (program ρ (1024 * scale ρ))).toOuterMeasure {d | Spreads ρ d} =
      (K.deal ρ (Rate.rampRule ρ)).toOuterMeasure {d | AllPass ρ d} := by
  refine (PMF.toOuterMeasure_map_apply ..).trans (Eq.trans ?_ (PMF.toOuterMeasure_map_apply ..).symm)
  refine congrArg _ (Set.ext fun d => ?_)
  refine forall₄_congr fun A hA i hi => ?_
  have D0 : (0 : ℤ) < 1024 * scale ρ := by have := scale_pos row; positivity
  have D1 : (1024 * scale ρ : ℝ) ≠ 0 := by have := scale_pos row; positivity
  have r (shape) : (d.part shape i A).rest = fun p k => d.rest i A p k / ((1024 * scale ρ : ℤ) : ℝ) :=
    funext₂ fun p k => (((rests ρ K shape d i A row s0 hA hi).2.1 p k).1).trans (by push_cast; rfl)
  have k1 : (d.part (program ρ (1024 * scale ρ)) i A).kappa = Squares.shaped ρ (d.rest i A) (1024 * scale ρ) :=
    (congrArg (program ρ _) (r (program ρ 0))).trans (by simp [program, mul_div_cancel₀ _ D1])
  have k2 : (d.part (Rate.rampRule ρ) i A).kappa = Squares.shaped ρ (d.rest i A) (1024 * scale ρ) :=
    (congrArg (Rate.rampRule ρ) (r (program ρ 0))).trans (by simp [Rate.rampRule, shapeRule, mul_div_cancel₀ _ D1])
  have t := (Squares.shaped' ρ (d.rest i A) _ (d.part (Rate.rampRule ρ) i A).share (Relation.allTuned ρ row).deviation
    (Squares.rowsWide ρ row).1 D0).1
  rw [← r (Rate.rampRule ρ)] at t
  nth_rw 1 [← k1] at t
  rw [← k2] at t
  exact (iff_of_eq (congrArg (fun x : Part => Squares.Spread ρ x.kappa) (if_pos hi))).trans
    (t.trans (iff_of_eq (congrArg (Part.Passes ρ) (if_pos hi).symm)))
theorem checkedRated_of (s : CheckedLooped) : CheckedRated := by
  intro _ ρ h C U some N k n K shape ample ramp hC hU Γ κ A fit cover B
  have row := Game.Written.row_of ample
  have := (Rate.rampRate ρ row ramp).1
  rw [← same_rate row (Game.Ramp.checks ρ row ramp).2.2.1.1] at this
  exact Rate.figures_of_rate ENNReal.toReal_nonneg this fun R rate =>
    s ρ h C U _ some R N k n ample ramp hC hU (fun _ h => h) rate κ A fit cover
theorem coverLooped_of (s : Contents.WholeLooped) (p : Scores.Printed) : CoverLooped := by
  intro _ ρ h H C pass some R N k n K ample cover few x hx all rate Γ κ A fit hN B
  have row := Game.Written.row_of ample
  have pos : K.deal.toOuterMeasure {d | pass d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨-, -, cov, ok⟩ := listed ρ row cover (places H ρ)
  exact s Γ κ C (ownParts Γ C ()) some K.deal pass R A N k n (((coverKey ρ h Scores.printed K C row few cov).2 pass).1 p.2.1
    (fun d hd e => ok d hd (all d e)) ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)) p.2.2 fit rate hN ample _
    (cover_key pass row few cov hx B)
end Pingo.Ramp.Proof
