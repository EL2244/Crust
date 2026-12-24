import Refine.GraupelReshare.Statement.Game
import Refine.Graupel.Statement.Pins
/-! # What pins the game across resharing on the crates' calls

Each step of an honest machine runs while the log is short. A forgery counts after any traffic, moves of the key among the
committees of the line included, that leaves out one honest signer of each request for the message, if each committee has fewer
corrupt machines than its threshold. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Finset Common Common.Threshold _root_.Graupel Graupel.Reshare
open Refine.Graupel (Only breaking)
namespace Deployment
variable (D : Deployment)
/-- A request r for the message names the machine j r as a signer and does not go to it, and each command to move the key names
a committee of the line. -/
def Spares (msg : Bytes) (j : Threshold.Request D.τ → Seat D.L) : D.Moves → Prop
  | .step s _ (.inl (.sign r)) => r.msg = msg → j r ∈ r.signers ∧ s ≠ j r
  | .step _ _ (.inl (.reshare _ new _)) => ∃ p, new = Reshare.committee p
  | _ => True
/-- The moves of P, and then the forger with unbounded time. -/
def forgerAfter (P : D.τ.Pub × (Seat D.L → Option D.Machine) → Prog D.Moves Move.Reply Unit) (msg : Bytes) : D.Attacker := fun v => do
  P v
  let s ← breaking (fun x => call (Q := D.Moves) (R := Move.Reply) (.oracle (.inl (.H x)))) v.1.1.pk msg
  pure ⟨⟨v.1.1.pk, Reshare.committee 0⟩, msg, s⟩
end Deployment
/-- The forger wins for certain at every table, after any such moves. -/
def WonAfter : Prop := ∀ (D : Deployment) moment (C : Finset (Seat D.L)) msg j P,
  (∀ p : D.L.Place, #{s ∈ C | s.1 = p ∧ s.2.val < D.L.n p} < D.L.t p) → (∀ r, j r ∉ C) →
  (∀ v, Only (D.Spares msg j) (P v)) → ∀ W, D.forgeAt moment C (D.forgerAfter P msg) W = 1
/-- The caps bar no step while the log has fewer than 2 ^ 32 events. -/
def Allowed : Prop := ∀ (D : Deployment) f w i r x, w.events.length < 2 ^ 32 → (D.modelWith f).allows w i r x
end Refine.GraupelReshare
