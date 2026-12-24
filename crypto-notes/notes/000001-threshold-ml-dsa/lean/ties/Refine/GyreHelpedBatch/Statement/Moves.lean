import Refine.GyreHelpedBatch.Statement.Engine
/-! # A round is a run of the model's moves

A process of the model's game *mirrors* a helper of `Statement/Engine` if it holds the same view, counts and deliveries. Each round
that the helper answers is then a run of moves of `Engine.stepPlan`, on the plan, covers and streams that the helper's keys give,
with the helper's coin as the answer of the coin oracle. The model tests a log where the crate tests MACs, so the claim asks that the
log hold the honest helpers' echoes. Refusals and the first round, which gives the nonce, are not compared. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable {p : Setup} {α : Type} (L : GyreHelped.Layer.LockField) (O : Oracles) (w : Part p.toGeometry α) (mk : Marks p p.κ) (rid : Bytes)
/-- The process holds what the helper holds. -/
structure Mirrors (y : Helper p.toGeometry) (x : Proc p p.κ) : Prop where
  view : x.view = y.view
  counts : x.counts = y.counts ∧ x.dealNamed.length = y.counts.length
  got : x.got.map (fun v i => v (.inl i)) = y.got
  live : x.halted = false
/-- One move of the process in the batch `rid`, as `procStep` makes it. -/
def move (mv : Move p L) (x : Proc p p.κ) (said : Log p) : Act p L Empty (fun _ => Unit) (List (List Fq) × Proc p p.κ × Log p) :=
  let y : Helper p.toGeometry := ⟨.running, rid, [], x.view, x.counts, x.got.map fun v i => v (.inl i), 0⟩
  stepPlan mk w.me (fun k => (y.held O w k).2)
    (fun k _ c => (List.finRange p.M).map (Deal.sent p.toGeometry c (y.streams O w k) w.me)) (y.node O w) mv x said
/-- Some moves, on some answers of the oracles, lead from one process and log to another and send the lists `out`. -/
inductive Moves : Proc p p.κ × Log p → List (List Fq) → Proc p p.κ × Log p → Prop
  | none (s) : Moves s [] s
  | more {s s' s'' out out'} (mv : Move p L) : ¬ Leaves (· ≠ (out, s')) (move L O w mk rid mv s.1 s.2) → Moves s' out' s'' →
      Moves s (out ++ out') s''
/-- The reply carries the lists `out`: one for each helper, one for all, or none. Tags have 32 bytes and are not compared. -/
def Carries (M : ℕ) (r : Bytes) (out : List (List Fq)) : Prop :=
  (∃ (v : Fin M → _) (t : Fin M → Bytes), (∀ a, (t a).length = 32) ∧ out = (List.finRange M).map v ∧ r = 2 :: le 4 M ++ routed v t) ∨
  (∃ v, out = [v] ∧ (r = 3 :: wire v ∨ r = 4 :: wire v)) ∨
  out = [] ∧ (r = [] ∨ ∃ t : Fin M → Bytes, (∀ a, (t a).length = 32) ∧ r = 2 :: le 4 M ++ routed (fun _ => []) t)

/-- **Moves.** The process comes to mirror the helper's new state, sends what the reply carries, and enters an echo on the new view
in the log exactly when the helper now waits at an echo. -/
def Moved : Prop := ∀ (p : Setup) L O α (w : Part p.toGeometry α) mk y x (said : Log p) b r y',
  y.stage = .nonces ∨ y.stage = .running → Mirrors y x → y.round O w b = (.ok r, y') →
  ((∃ k, y.node O w = .echo k) → ∀ a ∉ p.Ch, (a, mk.echo x.view) ∈ said) →
  ∃ x' out, Moves L O w mk y'.rid (x, said) out (x', if ∃ k, y'.node O w = .echo k then (w.me, mk.echo x'.view) :: said else said) ∧
    Mirrors y' x' ∧ Carries p.M r out
end Refine.GyreHelpedBatch
