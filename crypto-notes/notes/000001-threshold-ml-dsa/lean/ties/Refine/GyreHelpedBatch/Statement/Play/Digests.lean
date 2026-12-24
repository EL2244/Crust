import Refine.GyreHelpedBatch.Statement.Play.Reduction
/-! # The game on the code: digests cover what the game keys on

The game keys an echo by the batch and the view, a coin by these and its tag, and the streams of dealings by the batch. The crate
hashes `rid`, the digest of common data and stage numbers. Equal inputs of the crate come from equal names and views, unless the
digest clashes at two of the inputs under which helpers could hash the messages of these plays. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable {c : Scene} (O : Oracles) (key : Keys c) (γ : CoinIn c.p → Ext Fq)
/-- The moves can give `a` when the coin hash answers by `γ` and all other moves answer in any way. -/
def Can {α : Type} : Moves c α → α → Prop
  | .ret b, a => b = a
  | .draw _ k, a => ∃ b, Can (k b) a
  | .ask mv k, a => ∃ v, (∀ x, mv = .coin x → HEq v (γ x)) ∧ Can (k v) a
/-- The inputs under which a helper may hash the message `b`. -/
def Entry.hashes (e : Entry c) (b : Bytes) : List Inp :=
  [(label "batch", [ofFn (dig e.r), ofFn e.given.2, b]), (label "common", [e.y.dg, b])]
def Book.hashes (k : Book c) : Ask c → List Inp
  | .round n b => (k.procs n).elim [] (·.hashes b)
  | _ => []
/-- The books that requests reach, with the inputs that helpers may have hashed on the way. -/
inductive Kept : Book c → List Inp → Prop
  | empty : Kept .empty []
  | step {k l a v h k'} : Kept k l → Can γ (shim O key a k) (v, h, k') → Kept k' (l ++ k.hashes a)
/-- A helper of such a book that runs or has passed, or one that has just read a message. -/
inductive Stands : Entry c → List Inp → Prop
  | waits {k l n e} : Kept O key γ k l → k.procs n = some e → e.y.stage = .running ∨ e.y.stage = .passed → Stands e l
  | heard {k l n e b e'} : Kept O key γ k l → k.procs n = some e → e.y.stage = .running →
      Can γ (hear O key n e k b) (.ok e') → Stands e' (l ++ e.hashes b)

/-- **Digests cover the names.** For two helpers, in one play or in two, equal `rid` means one batch, equal stage and digest at an echo
mean one batch and view, and equal inputs of a coin mean one batch, view and tag. -/
def Named : Prop := ∀ (c : Scene) (O : Oracles) (key : Keys c) γ e l e' l', Stands O key γ e l → Stands O key γ e' l' →
  (∃ x ∈ l ++ l', ∃ y ∈ l ++ l', x ≠ y ∧ O.digest x.1 x.2 = O.digest y.1 y.2) ∨
  ((e.y.rid = e'.y.rid → e.rid = e'.rid) ∧
    (∀ f f', e.blank O key = .echo f → e'.blank O key = .echo f' → le 4 (e.y.echoStage (.echo f)) = le 4 (e'.y.echoStage (.echo f')) →
      e.y.dg = e'.y.dg → e.rid = e'.rid ∧ e.y.view = e'.y.view) ∧
    ∀ t f t' f', e.blank O key = .coin t f → e'.blank O key = .coin t' f' → coinInput e.y t = coinInput e'.y t' →
      e.rid = e'.rid ∧ e.y.view = e'.y.view ∧ t = t')
end Refine.GyreHelpedBatch.Play
