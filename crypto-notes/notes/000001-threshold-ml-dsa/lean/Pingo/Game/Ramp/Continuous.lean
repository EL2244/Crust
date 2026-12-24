import Pingo.Game.Ramp.Rows
import Pingo.Game.Ramp.Normal
/-! A key on a ramp, from MLWE with continuous errors. -/
noncomputable section
namespace Pingo.Game.Ramp
open Classical Finset Common Pingo.Ramp JointTest Coin

theorem rampKeyContinuous : RampKeyContinuous := by
  intro ρ K shape U a row keep hU B shown D
  obtain ⟨s1, s2⟩ := sides shape row keep hU B
  have m := measurable_rounded (U := U) keep (accepting B); have one := rounded_le (U := U) (a := a) (accepting B)
  refine ⟨s1.trans ?_, normalForm_fit m one⟩
  have n := normal a (K.rounded U a (accepting B))
  have m0 : 0 ≤ mlweC a D := abs_nonneg _
  have s0 : 0 ≤ World.rom.stmsis65 (solving (shown.map (·.1)) B) := ENNReal.toReal_nonneg
  change _ ≤ _ * World.rom.stmsis65 (solving (shown.map (·.1)) B) at s2
  change _ ≤ _ * (mlweC a D + _) at n
  generalize World.rom.stmsis65 (solving (shown.map (·.1)) B) = s at *
  generalize mlweC a D = x at *
  generalize Ladder.realR a.1 a.2 _ = y at *
  generalize Ladder.uniformR a.1 a.2 _ = z at *
  norm_num at s2 n ⊢
  linarith

theorem unforgeableContinuous (u : ToKeyOnly) : UnforgeableContinuous := by
  intro ρ h tw shape C U a some R Z t α α' N L K row ramp hC hU fit a1 a2 a3 a4 rate Γ A hN h2 h12 h2' h28 hL hZ ht hl htl B
  have pos : (K.deal ρ shape).toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  have keep := (rampRows.1 ρ row ramp).2.2.1 a a1 a2 a3 a4
  have := u Γ C (K.handed shape U C) some (K.deal ρ shape) (AllPass ρ) R Z t α α' A N L
    (proper shape row keep hC hU fit ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)) rate hN h2 h12 h2' h28 hL hZ ht hl htl _
    (rampKeyContinuous ρ K shape U a row keep hU B).1
  rwa [PMF.map_comp] at this
end Pingo.Game.Ramp
