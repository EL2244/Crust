import Refine.SeedEngine.Statement.HonestRun
/-! # The rows of kept and open places hold by themselves

This claim reads no code. In an honest run a kept wire takes the value of its form, and an open place shows it. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The mask and the wires of a form stand in the slot of its place. There are more senders than f, and than 2f if it has a product or a
star. This rule reads no dot, and not the slots of the wires of a star. -/
def Panels (P : Plan) : Prop := ∀ s ∈ P.steps.val, ∀ f ∈ s.form,
  (∀ w ∈ s.mask.toList.map (·.val) ++ formWires f, (node P w).slot = s.slot ∧ ¬ Spread P w) ∧
  P.terms.f.val < (members s.senders.val).card ∧ (f.products.val ≠ [] ∨ f.star.isSome → 2 * P.terms.f.val < (members s.senders.val).card)
/-- The line tests the form of the place s against its wire, or against its reply if it has no wire. -/
def Repeats (L : Line) (s : Step) : Prop := s.form = some L.form ∧ L.ring = s.ring ∧ L.wire = s.out ∧ L.public = if s.out = none then s.public else none
/-- **Places keep their forms.** Let the table share all wires, and let the coordinator wait for message r. A kept place of an earlier
round has given its wire the value of its form, an open place has shown this value, and all rows of a line that repeats the place are zero. -/
def PlaceRows : Prop := ∀ aes P k (T : Table) x c r, OnFields P → Placed P → Panels P →
  (∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w) → Going aes P k T x c → c.next = some r → ∀ s ∈ P.steps.val, s.round.val < r →
    (∀ f ∈ s.form, (∀ o ∈ s.out, T.values o.val = evaluate T.values s.ring s.count.val f) ∧
      (s.out = none → ∀ u ∈ s.public, T.publics u.val = evaluate T.values s.ring s.count.val f)) ∧
    ∀ L, Repeats L s → ∀ i, Check.row Check.checkK T.mem L i = 0 ∧ Check.row Check.checkF T.mem L i = 0

end Refine.SeedEngine.Batch
