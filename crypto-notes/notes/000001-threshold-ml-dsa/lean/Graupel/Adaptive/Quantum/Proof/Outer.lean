import Graupel.Adaptive.Quantum.Proof.Plan
/-! # The three rare events of the real game, for any bound on the gains at the random oracles -/
noncomputable section
namespace Graupel.Falls.Steady
open Classical Common Common.Threshold Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls.Mirror
open Common (Gains Sends)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (A : Adaptive.Adversary F T N)

set_option exponentiation.threshold 600 in
theorem twin_rare {M : ℕ} (b : Sends Move.isOracle A M) {v : Gains} (gains : v.Bounds Move.isOracle A) :
    (twin F T N).chance A ≤ v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 512) := by
  have := (((collides _ _ _ _ (twin F T N) Move.isOracle watch A).2 v 1 (2 ^ 15 * (M + 2)) (profile F T N)
    gains).1 _ Mirror.marks (1 / 2 ^ 512) (by positivity) (spread F T N)).1
    ((owns _ _ _ _ _ _ _ _ (twin F T N) Move.isOracle (onSide watch) A M b).2.1 _ _ (budget F T N M))
  exact (twin_le F T N A).trans this
set_option exponentiation.threshold 600 in
theorem split_le (rel : Bool) : forging F T N rel A ≤
    Adaptive.advCollision F T N A + 1 / 2 ^ 257 + (twin F T N).chance A + (checked F T N rel).chance A := by
  have s₁ := event_split F T N A (P := fun r => r.2.1 ∧ New F T N rel r.1.2 r.1.1) (P₁ := fun r => (r.2.1 ∧ New F T N rel r.1.2 r.1.1) ∧
    Apart F r.1.2.hashed ∧ r.1.2.strings.Nodup ∧ r.2.2.1 ∉ r.2.2.2) (P₂ := fun r => ¬ Apart F r.1.2.hashed ∨ ¬ r.1.2.strings.Nodup ∨
    r.2.2.1 ∈ r.2.2.2) fun r h => by tauto
  have s₂ := event_split F T N A (P := fun r => ¬ Apart F r.1.2.hashed ∨ ¬ r.1.2.strings.Nodup ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have s₃ := event_split F T N A (P := fun r => ¬ r.1.2.strings.Nodup ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  rw [checked_eq] at s₁
  have := forging_le F T N rel A
  have := collision_le F T N A
  have := strings_le F T N A
  unfold twin
  linarith
theorem outer : Outer := fun _ F T N A _ _ _ _ b rel _ gains =>
  (split_le F T N A rel).trans (add_le_add_left (add_le_add_right (twin_rare F T N A b gains) _) _)
end Graupel.Falls.Steady
