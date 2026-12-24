import Refine.SeedEngineFirm.Statement.HonestGap
import Refine.SeedEngineFirm.Statement.HonestJoins
import Refine.SeedEngineFirm.Statement.HonestSearch
/-! # Built plans keep the rules that the claims on honest parties take

These claims read no code. The bound on all lanes in Owed and the rule on lists of picks in Once stay duties of the caller. -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Build (vec ruled)
open Full (lone)

/-- The line is the row of a place. -/
def RowOf (P : Plan) (L : Line) : Prop := ∃ s ∈ P.steps.val, Honest.Repeats L s
/-- The line is the row of an early place s. Its dot reads the wire y, in which the place t keeps the inner dot of s. -/
def LateRow (P : Plan) (L : Line) : Prop := ∃ s ∈ P.steps.val, ∃ t ∈ P.steps.val, ∃ d ∈ s.dot, ∃ y ∈ t.out,
  s.inner.isSome ∧ s.form = some L.form ∧ L.dot = some { d with right.wire := y } ∧ L.parts.val = [] ∧ Build.Rowed s L ∧
  t.kind = .Kept ∧ t.form = some (lone none) ∧ t.dot = s.inner ∧ t.inner = none ∧ t.slot = s.slot
/-- The line of an audit has no star, and reads given wires and a given reply alone. -/
def IsCopy (P : Plan) (L : Line) : Prop :=
  IsAudit P ∧ L.form.star = none ∧ (∀ w ∈ rowWires L, (node P w).op = .Given) ∧ ∀ u ∈ L.public, (shown P u.val).given
/-- The wires of the line lie in its slot, but for further parts. -/
def InSlot (P : Plan) (L : Line) : Prop := ∀ w ∈ rowWires { L with parts := .new _ }, L.slot = some (node P w).slot
/-- Rules on slots and senders of a run that FirmOk does not list. Sums, kept wires, places and lines lie in the slot of what they read, and an
early place has no further parts and more than 3f senders. -/
structure Aligned (P : Plan) : Prop where
  sums : ∀ x ∈ P.nodes.val, ∀ a ∈ operands x.op, (node P a).slot = x.slot
  masks : ∀ s ∈ P.steps.val, ∀ a ∈ s.mask, ∀ o ∈ s.out, (node P o.val).slot = (node P a.val).slot
  places : ∀ s ∈ P.steps.val, ∀ f ∈ s.form, (∀ w ∈ nats s.mask.toList ++ reads f ++ dotWires s, (node P w).slot = s.slot) ∧
    (s.inner.isSome → s.parts.val = [] ∧ 3 * P.terms.f.val < (members s.senders.val).card)
  lines : ∀ L ∈ P.lines.val, InSlot P L
/-- The two rows of the link for a dealer. -/
def dealerRows (d : Dealer) : List Line :=
  [⟨.K, d.depth, ⟨vec [(d.left, d.right)], none, none⟩, some d.claims, none, some 0#usize, ruled 4, none, vec [], 0#usize⟩,
    ⟨.K, 1#usize, lone (some d.last), none, none, none, ruled 5, none, vec [], 0#usize⟩]
/-- The party x holds no list of picks as residues. -/
def LanesPicked (x : Member) : Prop := ∀ n ∈ x.plan.nodes.val, ∀ l p, n.op = .Pick l p → ∀ v, x.mem.publics p.val ≠ .q v

/-- **The plan of a batch.** Low bits are wires of the caller. Its lines are own claims and rows of places, and then the rows of the link. -/
def BatchRules : Prop := ∀ c n, Built c n → n + 2 ^ 24 < 2 ^ 31 → ∀ P ∈ finish c,
  Honest.Sited P ∧ Honest.Slotted P ∧ Honest.Entered P ∧ Dispute.OwnWires P ∧ Dispute.OwnLate P ∧ Dispute.LinesAt P ∧
  (∀ G ∈ P.regions.val, G.stream = .Source ∨ G.stream = .Mask ∨ G.stream = .Blind) ∧
  (∀ w < P.nodes.val.length, ∀ a, (node P w).op = .Low a → w < P.own_wires.val) ∧
  ∃ l, P.lines.val = l ++ (dealers P).flatMap dealerRows ∧ ∀ L ∈ l, IsClaim L ∨ RowOf P L
/-- **Each plan of a run or an audit.** Its lines are rows of places, rows of early places and copies. Aligned holds if copies lie in their
slots, and Once holds if copies modulo 2^n have 17 bits. -/
def RunRules : Prop := ∀ c, May c (.old .grow) → ∀ P ∈ (grow c).1,
  Honest.Sited P ∧ (∀ L ∈ P.lines.val, RowOf P L ∨ LateRow P L ∨ IsCopy P L) ∧ ((∀ L ∈ P.lines.val, IsCopy P L → InSlot P L) → Aligned P) ∧
  ∀ x : Member, x.plan = P → (∀ L ∈ P.lines.val, IsCopy P L → ∀ n, L.ring = .Z n → n.val = 17) → LanesPicked x → Honest.Once x
/-- **The plan of a finished draft** keeps Sited and Once, under the bound on sizes of Finished. Its lines are copies, and it keeps Aligned if the
plans of its attempts do. -/
def DraftRules : Prop := ∀ d l n, Drafted d l n → let c := (tally 0#usize 0#usize d.program).2
  n + 2 ^ 19 + (Call.old .grow).cost c < 2 ^ 31 → ∀ P ∈ (grow c).1, Honest.Sited P ∧ (∀ L ∈ P.lines.val, IsCopy P L) ∧
  ((∀ Q ∈ l, Aligned Q) → Aligned P) ∧ ∀ x : Member, x.plan = P → LanesPicked x → Honest.Once x

end Refine.SeedEngineFirm.Builder
