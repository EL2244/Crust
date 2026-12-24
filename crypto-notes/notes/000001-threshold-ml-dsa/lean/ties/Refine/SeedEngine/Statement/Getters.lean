import Refine.SeedEngine.Statement.Plan
/-! # The calls that read a field of a plan, and those that make a form -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The rows of the lines on bits, or of the other lines. -/
def rowsIn (l : List Line) (bits : Bool) : ℕ := ((l.filter fun a => decide (a.ring = .Bit) = bits).map (·.count.val)).sum

def Getters : Prop := (∀ U, program.members U ⦃ x => nats x.val = listed U.val ⦄) ∧
  (∀ a b c, Form.product a b c ⦃ x => x.products.val = [(a, b)] ∧ x.linear = c ∧ x.star = none ⦄) ∧
  (∀ a, Form.impl.linear a ⦃ x => x.products.val = [] ∧ x.linear = some a ∧ x.star = none ⦄) ∧ ∀ P : Plan,
  Plan.impl.terms P ⦃ x => x = P.terms ⦄ ∧ Plan.impl.parties P ⦃ x => x = P.parties ⦄ ∧ Plan.impl.rounds P ⦃ x => x.val = rounds P ⦄ ∧
  (∀ i : Usize, (i.val < P.nodes.val.length → Plan.count P i ⦃ x => x = (node P i.val).count ⦄ ∧ Plan.ready P i ⦃ x => x = (node P i.val).ready ⦄) ∧
    (i.val < P.publics.val.length → Plan.ready_public P i ⦃ x => x = (shown P i.val).ready ⦄) ∧
    (i.val < P.steps.val.length → Plan.round P i ⦃ x => x = (step P i.val).round ⦄)) ∧
  ((∀ l ∈ P.link, l.after.val < Usize.max) → Plan.weights_ready P ⦃ x => x.map (·.val) = P.link.map (·.after.val + 1) ⦄) ∧
  ((P.lines.val.map (·.count.val)).sum ≤ Usize.max → Plan.rows P ⦃ a b => a.val = rowsIn P.lines.val true ∧ b.val = rowsIn P.lines.val false ⦄)

end Refine.SeedEngine.Batch
