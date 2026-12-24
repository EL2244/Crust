import Refine.Freshet.Statement.Prepare.Bounds
/-! # What the game from Hello on gives the adversary

A bound holds as well for a game that refuses moves. The claim here names moves that the game answers, in terms that do not pass through Callable and Reserved. -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare _root_.Freshet

/-- **Tables and identity keys answer.** In each state, the adversary reads each point but coins and the salts of links between honest parties. An honest
identity key signs each body that begins with no byte of a join, a notarize vote or a vouch, and each notarize vote on a message that repeats the note of no session.
These moves leave the state as it was. Each such call counts as one call, and each signature as one request. -/
def Answers : Prop := ∀ [Lock] (Y : Setting) T a k (s : State Y),
  (∀ z, (∀ κ i, z ≠ .coins κ i) → (∀ κ i l, z = .salt κ i l → i ∈ Y.C ∨ l ∈ Y.C) →
    host T a k (.point z) s = pure (some (T z), s) ∧ (Move.point z).isPoint ∧ ¬ (Move.point z).isSent) ∧
  ∀ i ∉ Y.C, ∀ body : Bytes, (∀ b ∈ body.head?, b ≠ 15 ∧ b ≠ 13 ∧ (b = 12 → ∀ κ v, ((shapeOf (Y.sh κ)).terms []).viewOf (body.drop 97) ≠ .ok v)) →
    let m := Nilas.formatted [] (Members.message ⟨.ofFn Y.frame, [], []⟩ (i + 1) body)
    host T a k (.sign i m) s = (fun σ => (some σ, s)) <$> sample (Y.sign (k i).2 m) ∧ (Move.sign i m).isSent

end Refine.Freshet.Whole
