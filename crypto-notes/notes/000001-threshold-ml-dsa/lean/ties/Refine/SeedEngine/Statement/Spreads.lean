import Refine.SeedEngine.Statement.CheckOn
import Refine.SeedEngine.Statement.Program
import Refine.SeedEngine.Statement.SlotsHanded
import Refine.SeedEngine.Statement.Spread
/-! # The builder computes the functions of Spread, and its plans keep these rules

The calls are those of Build, so residues modulo p, follow, dots, picks and runs are left out. On programs with ties the rules on readers,
on order and on checks with no claims by slot are claimed only for the programs of Build (Agrees). -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The call x may follow. -/
def May (c : Program) (x : Build.Call) : Prop := ∃ n, Built c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31
/-- **The calls** of Build return on these programs too, and the two new calls return on all programs. -/
def Calls : Prop := Build.CallsUnder May ∧
  ∀ c, covering.Program.on_covering c = ok (onCovering c) ∧ parts.Program.in_parts c = ok (inParts c)
/-- **finish and outside** return on each such program. They refuse with Order, or give this plan. -/
def Finishes : Prop := Words64 → ∀ c n, Built c n →
  Program.finish c = ok ((finish c).elim (.Err .Order) .Ok) ∧ Program.outside c = ok ((outside c).elim (.Err .Order) .Ok)
/-- **The programs of Build are among them,** with the same plans. -/
def Agrees : Prop := Words64 → ∀ c n, Build.Built c n → Built c n ∧ finish c = Build.finish c ∧ outside c = Build.outside c

/-- A plan on a covering draws from all sets of the family alone, and has no value of a set and no given wire with known values. -/
def OnAll (c : Program) (P : Plan) : Prop := P.covered = c.plan.covered ∧
  (P.covered → (∀ G ∈ P.regions.val, G.family = .All) ∧ ∀ x ∈ P.nodes.val, Taken x)
/-- Parts come from the call alone. The set of a part holds d preparers, and two parts of a round have disjoint sets. -/
def Cut (c : Program) (P : Plan) : Prop := PartsOk P ∧ ∀ p < P.steps.val.length, let s := step P p
  s.unseen.val ≠ 0 → c.hides ∧ MayHide P p ∧ s.unseen.val &&& preparers P = s.unseen.val ∧ (members s.unseen.val).card = P.terms.f.val ∧
    ∀ p' < P.steps.val.length, (step P p').round = s.round → (step P p').part ≠ s.part → (step P p').unseen.val &&& s.unseen.val = 0
/-- A check with claims by slot keeps the rules of the check and of the run. The claims lie in rising slots from 0 on, and each line of
the check lies in one of them. -/
def BySlot (P : Plan) (f : Folds) : Prop := P.parties.folds ∧ P.link = none ∧ Check.Slots.SpreadOk P f ∧ Slots.SlotsOk P f ∧
  (f.by_slot.val.map (Check.Slots.slotAt P)).Pairwise (· < ·) ∧ (f.by_slot.val.map (Check.Slots.slotAt P)).head? = some 0 ∧
  (∀ i ∈ Check.order f, ∃ a ∈ f.by_slot.val, i ∈ Check.order (Check.Slots.ofSlot f a)) ∧
  (∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!; (step P p).kind = .Kept ∧ (step P p).round.val = P.weighed.val + 1 + l) ∧
  ∀ a ∈ f.by_slot.val, (step P a.opens.val).kind = .Open ∧ StandsBy P a.mask.val 0 ∧ DrawnFrom P a.blinds.val .Blind ∧
    DrawnFrom P a.common.val .Blind
/-- A check with no claims by slot keeps the rules of a ring that does not spread. -/
def AsOne (P : Plan) (f : Folds) : Prop := Check.OnOk P f ∧ BlindsOk P f ∧
  ∀ n, f.ring = .L n → f.whole.val = [] ∧ (f.further.val = [] ∨ f.further.val.length + 1 = P.terms.slots.val)
/-- **The plans** of finish keep the rules on parties, wires, places and draws, on coverings, on parts and on claims by slot, and with no
ties those on readers, on order and on the other checks. Those of outside keep the rules of a draw and on coverings. -/
def Rules : Prop := Words64 → ∀ c n, Built c n →
  (∀ P ∈ finish c, Regular P ∧ DrawOk P ∧ P.run = false ∧ OnAll c P ∧ Cut c P ∧
    (∀ f ∈ P.folds.val, f.alone = false ∧ (f.by_slot.val ≠ [] → BySlot P f)) ∧ (c.plan.ties.val = [] → P.link = none ∧ P.ties.val = [] ∧
      ReadersOk P ∧ FlowOk P ∧ ∀ f ∈ P.folds.val, f.by_slot.val = [] → AsOne P f)) ∧
  ∀ P ∈ outside c, Sourced P ∧ DrawOk P ∧ OnAll c P
/-- finish accepts a program on a covering, with a part and with claims in two slots. -/
def Met : Prop := ∃ c n P, Built c n ∧ finish c = some P ∧ P.covered ∧ P.ties.val = [] ∧ (∃ s ∈ P.steps.val, s.unseen.val ≠ 0) ∧
  ∃ f ∈ P.folds.val, f.by_slot.val.length = 2

end Refine.SeedEngine.Batch.Spread
