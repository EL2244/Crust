import Aggregate.Outer.Statement.FirstMessage
/-! # A verifier that accepts and is sound round by round -/
open scoped ENNReal
namespace Aggregate.Circuit.Rounds.Built
open Classical

/-- The toy verifier of one round. It accepts if the first message is the statement, or if the challenge is `y₀`. -/
def guess {Y : Type} (y₀ x : Y) (tr : List (Y × Y)) (_ : Y) : Prop := ∃ m y, tr = [(m, y)] ∧ (m = x ∨ y = y₀)
/-- Its tree after the first message. -/
noncomputable def tree {Y : Type} [Fintype Y] [Nonempty Y] (y₀ x m : Y) : Prot Unit :=
  .chal Y (PMF.uniformOfFintype Y) fun y => .check (m = x ∨ y = y₀) (.ret ())

/-- **The toy verifier realises its tree, accepts, and is sound round by round** with one over the number of challenges as its error. -/
theorem toy (Y : Type) [Fintype Y] [Nonempty Y] (y₀ : Y) : (∀ x, RealisesFirst (guess y₀ x) 0 id (tree y₀ x)) ∧
    (∀ x y m, guess y₀ x [(x, y)] m) ∧ Nonempty (RBR 1 (fun x w => w = x) (guess y₀) (Fintype.card Y : ℝ≥0∞)⁻¹) :=
  have real x : RealisesFirst (guess y₀ x) 0 id (tree y₀ x) := fun m =>
    .inr ⟨Y, _, _, id, .refl _, PMF.map_id _, fun y _ ⟨_, _, e, h⟩ => by
      cases e
      rw [Prot.check, id, id, if_pos h]
      exact .refl _⟩
  ⟨real, fun _ _ _ => ⟨_, _, rfl, .inl rfl⟩, ⟨.ofTree (M₁ := fun _ => Y) 0 _ _ _ (fun _ => id) (tree y₀) (fun _ => id) real fun x m h =>
    Prot.doomed_chal_of_bad {y₀} (by simp [Pr]) fun y hy => Prot.doomed_check.2 fun k => (k.elim h hy).elim⟩⟩
end Aggregate.Circuit.Rounds.Built
