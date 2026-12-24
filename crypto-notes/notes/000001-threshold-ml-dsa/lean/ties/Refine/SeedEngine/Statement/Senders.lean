import Refine.SeedEngine.Statement.Runs
/-! # The plans of sections 10 and 11 give each place enough senders -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build (card)

/-- A place with a form and a kept or open place have more than f senders. There are more than 2f if the form has a product, a star (which these
programs lack) or a dot, at a kept place with no form (a level of a check) and at a loose place, more than 3f at an early place, which has an inner dot, and
2f + κ or more in a bundle on κ slots. -/
def Seated (t : keys.Terms) (s : Step) : Prop := let f := t.f.val
  (s.form.isSome ∨ s.kind = .Kept ∨ s.kind = .Open → f < card s.senders) ∧
  ((∃ F ∈ s.form, F.products.val ≠ [] ∨ F.star.isSome) ∨ s.dot.isSome ∨ s.kind = .Kept ∧ s.form = none ∨ (∃ v, s.kind = .Loose v) →
    2 * f < card s.senders) ∧
  (s.inner.isSome → 3 * f < card s.senders) ∧ (s.packed.isSome → 2 * f + t.slots.val ≤ card s.senders)
/-- **Each such place has more senders than the degree of its form, dot or level,** in each plan that finish or grow gives. Not claimed: that the
mask and the wires of a form stand in the slot of its place, which is the other half of Panels. -/
def Seats : Prop := ∀ c n, Built c n → ∀ P, finish c = some P ∨ (grow c).1 = some P → ∀ s ∈ P.steps.val, Seated P.terms s

end Refine.SeedEngine.Batch.Full
