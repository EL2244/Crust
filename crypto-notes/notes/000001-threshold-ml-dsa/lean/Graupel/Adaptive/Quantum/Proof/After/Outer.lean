import Graupel.Adaptive.Quantum.Proof.After.Plan
/-! # After influenced keys: the three rare events, for any bound on the gains at the random oracles -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof Graupel.Adaptive.After.Mirror
open Graupel.Falls.Mirror (New watch)
attribute [local irreducible] Tamper.Short

set_option exponentiation.threshold 600 in
theorem outer : Outer := fun S E F T N A M _ _ _ b rel v gains => by
  have mu : (twin S F T N).chance A ≤ v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) := by
    have := (((collides _ _ _ _ (twin S F T N) (isOracle F T N) watch A).2 v 1 (2 ^ 15 * (M + 2)) (profile F T N)
      gains).1 _ Falls.Mirror.marks (1 / 2 ^ 512) (by positivity) (spread F T N)).1
      ((owns _ _ _ _ _ _ _ _ (twin S F T N) (isOracle F T N) (onSide watch) A M b).2.1 _ _ (budget F T N M))
    exact (twin_le F T N A).trans this
  have s₁ := event_split F T N A (P := fun r => r.1.changed ∧ Short r.1.κ ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1)
    (P₁ := fun r => (r.1.changed ∧ Short r.1.κ ∧ r.2.2.1 ∧ New F T N rel r.2.1.2 r.2.1.1) ∧
      Graupel.Apart F r.2.1.2.hashed ∧ r.2.1.2.strings.Nodup ∧ r.2.2.2.1 ∉ r.2.2.2.2)
    (P₂ := fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => by tauto
  have s₂ := event_split F T N A (P := fun r => ¬ Graupel.Apart F r.2.1.2.hashed ∨ ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => h
  have s₃ := event_split F T N A (P := fun r => ¬ r.2.1.2.strings.Nodup ∨ r.2.2.2.1 ∈ r.2.2.2.2) fun r h => h
  have := checked_le F T N rel A
  have := forging_le F T N rel A
  have := collision_le F T N A
  have := strings_le F T N A
  unfold twin at mu
  linarith
end Graupel.Adaptive.After.Steady
