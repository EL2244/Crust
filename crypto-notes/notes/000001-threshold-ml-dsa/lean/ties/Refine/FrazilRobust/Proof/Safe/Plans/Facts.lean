import Refine.FrazilRobust.Statement.Safe
import Refine.SeedEngineFirm.Statement.SheetCalls
/-! # What the plans of a batch and of its run for u hold -/
noncomputable section
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Rust frazil_robust Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngineFirm
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open seed_engine.keys (Terms)
open seed_engine.program (Plan)

/-- A given wire of this ring and count. -/
def Gave (G : Plan) (w : Usize) (ring : Batch.Ring) (n : ℕ) : Prop := IsWire G w.val ring n ∧ (node G w.val).op = .Given
/-- The drawn wire, the square and the kept reply of a lift on count lanes. -/
def OnPlan (G : Plan) (count : ℕ) (l : Lift) : Prop :=
  (∃ n, IsWire G l.drawn.val (.Z n) count ∧ ∀ u ∈ l.square, IsShown G u.val (.Z n) count) ∧ ∀ u ∈ l.kept, IsShown G u.val .Bit count
/-- Each public vector is the reply of a place. -/
def AllReplies (G : Plan) : Prop := ∀ u < G.publics.val.length, ∃ p < G.steps.val.length, (step G p).public.map (·.val) = some u
/-- The wire is a source of the caller. -/
def Sprung (G : Plan) (w : Usize) : Prop :=
  w.val < G.own_wires.val ∧ ∃ r a, (node G w.val).op = .Drawn r a ∧ (region G r.val).stream = .Source
/-- The drawn wire of a lift is a source, and its replies are in after round r. -/
def InBy (G : Plan) (r : ℕ) (l : Lift) : Prop := Sprung G l.drawn ∧ ∀ u ∈ l.square.toList ++ l.kept.toList, (shown G u.val).ready.val ≤ r

structure BatchPlan (t : Terms) (s : items.Source) (L : Layout) (G : Plan) : Prop where
  ok : FirmOk G ∧ G.run = false ∧ G.terms = t ∧ G.parties.preparers = s.birth.preparers ∧ G.link = none
  rings : ∀ x ∈ G.nodes.val, x.ring = .Bit ∨ x.ring = .K ∨ (∃ n, x.ring = .Z n) ∨ x.ring = .L 22#usize
  sizes : (G.nodes.val.map (·.count.val)).sum < 2 ^ 56 ∧ (G.steps.val.map Batch.size).sum < 2 ^ 30
  replies : AllReplies G
  lifts : ∀ k < L.nonces.val.length, ∀ a < 2, ∀ l ∈ liftsOf L k a,
    OnPlan G (Frazil.places a * inSlotOf s.order.attempts.val s.slots.val k) l
  kits : ∀ l ∈ L.kits.val.zipIdx, let n := inSlotOf s.order.kits.val s.slots.val l.2
    Gave G l.1.covered (.Z 22#usize) n ∧ IsShown G l.1.shown.val (.Z 22#usize) n ∧ (∀ a ∈ l.1.circle.val ++ l.1.low.val, OnPlan G n a) ∧
    ∀ u ∈ (L.kept.val[l.2]!).val, IsShown G u.val .Bit n
  bits : firmBits G = 22 ∧ ∀ R ∈ G.regions.val, R.stream = .Source ∨ R.stream = .Mask ∨ R.stream = .Blind
  sprung : ∀ k < L.nonces.val.length, ∀ a < 2, ∀ l ∈ liftsOf L k a, Sprung G l.drawn
  covered : ∀ l ∈ L.kits.val, ∀ a ∈ l.circle.val ++ l.low.val, InBy G (node G l.covered.val).ready.val a
  verdicts : ∀ l ∈ L.kits.val.zipIdx, ∀ w ∈ l.1.verdicts.val, IsWire G w.val .Bit (inSlotOf s.order.kits.val s.slots.val l.2) ∧
    (node G w.val).op = .Shown ∧ w.val < G.own_wires.val

structure RunPlan (t : Terms) (s : items.Source) (O : Opening) (G : Plan) : Prop where
  ok : FirmOk G ∧ G.run = true ∧ G.terms = t ∧ G.parties.preparers = s.birth.preparers ∧ Rowed G ∧ firmBits G = 17
  rows : ∀ r ∈ O.rows.val.zipIdx, let n := inSlotOf s.order.attempts.val s.slots.val r.2
    Gave G r.1.x (.Z 17#usize) (2816 * n) ∧ Gave G r.1.key (.Z 17#usize) 2816 ∧ Gave G r.1.minus (.Z 17#usize) (256 * n) ∧
    IsShown G r.1.shown.val (.Z 17#usize) (256 * n)
  check : O.check.val = 0 ∧ ∃ c, SeedEngineFirm.tallies G = [c] ∧ c.commit.val + 1 = Batch.rounds G
  replies : AllReplies G ∧ ∀ r, appended G r ≤ 16
  stars : ∀ L ∈ G.lines.val, L.dot = none ∧ ∀ w ∈ starWires L.form, ∃ r ∈ O.rows.val, w = r.x.val ∨ w = r.key.val
  sizes : G.steps.val.length ≤ 128 ∧ G.lines.val.length ≤ 16 ∧ (G.steps.val.map (·.count.val)).sum ≤ 2 ^ 16 ∧
    (G.steps.val.map Batch.size).sum < 2 ^ 30 ∧ (∀ x ∈ G.steps.val, x.dot = none) ∧ ∀ x ∈ G.nodes.val, x.count.val ≤ 2 ^ 19
  early : ∀ r ∈ O.rows.val, (∀ w ∈ [r.x, r.key, r.minus], (node G w.val).ready.val = 0) ∧ (shown G r.shown.val).ready.val = 1
  plain : ¬ IsAudit G ∧ (∀ R ∈ G.regions.val, R.«name».1.val = 0) ∧
    ∀ x ∈ G.steps.val, x.ring = .L 17#usize ∧ x.form = none ∨ x.ring = .Z 17#usize ∧ x.round.val = 1

end Refine.FrazilRobust.Proof
