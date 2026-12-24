import Refine.Graupel.Statement.Game
import Graupel.Witness.RunSpec
/-! # What pins the game on the crate's calls

A bound on a game says less if the game bars moves or narrows the win. These claims show that it does neither: each step of an
honest machine runs while the log is short, and a forgery counts after any traffic that leaves out one honest signer of each
request for the message, beside T - 1 corrupt parties. -/
noncomputable section
namespace Refine.Graupel
open Classical Finset Common Common.Threshold _root_.Graupel
open Graupel.Control (Opens)

/-- Each call of the program meets P. -/
def Only {Q α : Type} {R : Q → Type} (P : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Only P (k b)
  | .ask x k => P x ∧ ∀ r, Only P (k r)
/-- The signature of the forger with unbounded time, which finds a short vector by search and signs with the nonce 0. -/
def breaking {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (pk : PK) (msg : Bytes) : Prog Q R Sig := do
  let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
  pure ⟨ct, scale (sampleInBall (← H ct)) (epsilon (Opens pk)), fun _ => false⟩
namespace Deployment
variable (D : Deployment)
/-- A request r for the message names the party j r as a signer and does not go to it, and no command moves the key. -/
def Spares (msg : Bytes) (j : Request types → Party) : D.Moves → Prop
  | .step i _ (.inl (.sign r)) => r.msg = msg → j r ∈ r.signers ∧ i ≠ j r
  | .step _ _ (.inl (.reshare ..)) => False
  | _ => True
/-- The moves of P, and then the forger. -/
def forgerAfter (P : Table × (Party → Option D.Machine) → Prog D.Moves Move.Reply Unit) (msg : Bytes) : D.Attacker := fun v => do
  P v
  let s ← breaking (fun x => call (Q := D.Moves) (R := Move.Reply) (.oracle (.H x))) v.1.pk msg
  pure ⟨⟨v.1.pk, committee D.T D.N⟩, msg, s⟩
end Deployment
/-- The forger wins for certain at every table, after any such moves and beside fewer than T corrupt parties. -/
def WonAfter : Prop := ∀ (D : Deployment) moment (C : Finset Party) msg j P, #C < D.T → (∀ r, j r ∉ C) →
  (∀ v, Only (D.Spares msg j) (P v)) → ∀ O, D.forgeAt moment C (D.forgerAfter P msg) O = 1
/-- The caps bar no step while the log has fewer than 2 ^ 54 events. -/
def Allowed : Prop := ∀ (D : Deployment) f w i r x, w.events.length < 2 ^ 54 → (D.modelWith f).allows w i r x
end Refine.Graupel
