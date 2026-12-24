import Refine.MoulinHelped.Core.Proof.Field.WeighSpec
import Refine.MoulinHelped.Proof.Channel.Base
import Rust.MoulinMajority.Funs.Deal
open MoulinMajority.Check MoulinHelped
/-! # How a deal is read -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
variable {G : Setup}

/-- The count mod q (true) or mod P (false). -/
def side (h : Bool) (n : ℕ × ℕ) : ℕ := if h then n.2 else n.1
/-- The counts of polynomials that each dealer deals. -/
def dealings (t : MoulinHelped.Task G) (b : Bool) : ℕ × ℕ := (ceilDiv (t.plan.count t b).1 t.width, ceilDiv (t.plan.count t b).2 t.width)
/-- d is the plain (false) or the kept (true) deal of the task t. -/
structure DealIs (d : deal.Deal) (t : MoulinHelped.Task G) (b : Bool) : Prop where
  (kept : d.kept = b) (counts : nats d.counts.val = [(t.plan.count t b).1, (t.plan.count t b).2])
  (small : ∀ h, side h (dealings t b) ≤ 2 ^ 21) (plain : t.slots = 0)
  /-- A resharing deals kept values alone. -/
  (real : b = true ∨ t.receivers = ∅)
/-- A dealer's own row: its polynomials at its point, or at 0 if it receives nothing. -/
def ownRow (H : Here G) (b : Bool) : MoulinMajority.Vals := H.own.curve H.l.task H.l.party b (if H.l.party ∈ H.l.task.dealtTo b then G.point H.l.party else 0)
/-- No values. -/
def Bare (x : alloc.vec.Vec U64 × alloc.vec.Vec U32) : Prop := x.1.val = [] ∧ x.2.val = []
/-- A dealer holds its own row, and any other party nothing. -/
def OwnIs (role : Role) (H : Here G) (b : Bool) (own : alloc.vec.Vec U64 × alloc.vec.Vec U32) : Prop :=
  if role ≠ .follower ∧ H.l.party ∈ H.l.task.dealers then HoldsBoth own (dealings H.l.task b) (ownRow H b) else Bare own
theorem OwnIs.congr {role : Role} {H H' : Here G} {b own} (h : OwnIs role H b own) (ht : H'.l.task = H.l.task) (hs : H'.l.party = H.l.party)
    (hn : H'.named = H.named) : OwnIs role H' b own := by
  unfold OwnIs ownRow PartyState.curve Here.own at *
  rw [ht, hs, hn]; exact h
end Refine.Helped
