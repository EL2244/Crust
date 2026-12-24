import Rime.Model.AdaptiveGame
import Rime.Reasons.Model.Game
/-! # Rime: adaptive corruption, with reasons

The game is that of Rime.Model.AdaptiveGame, with the same moves, corruptions, states, records and win. Each reply has
a second part. After a move that is refused, it holds the reason at the state before the move, if a step of a party
that is honest so far ran and failed. A corruption has no reason. -/
open Rime.Model Rime.Model.Adaptive
noncomputable section
namespace Rime.Reasons.Adaptive
open Classical Finset Function Shared.Games Common
open Rime.Model.Adaptive (Act)
variable {ρ : Row} {W : World ρ.n} {α O : Type}

/-- The state of Rime.Model.AdaptiveGame. -/
abbrev State (ρ : Row) (W : World ρ.n) := Model.Adaptive.State ρ W
/-- The reply of the adaptive game, and a reason. -/
abbrev Told (y : Act ρ W) : Type := y.Reply × Option Why
/-- The reply is a refusal. A corruption is never refused. -/
def refused : (y : Act ρ W) → y.Reply → Bool | .move y, r => refuses y r | .corrupt _, _ => false
/-- The reason, with the parties that are corrupt so far as the corrupt set. A corruption has none. -/
def reason : Act ρ W → State ρ W → Y (signer ρ W) Why | .move y, s => why s.2.bad y s.1 | .corrupt _, _ => failure
/-- The move runs as in Rime.Model.AdaptiveGame. If it is refused, the reason is computed on the state before the move. -/
def answer (x : Tests) (y : Act ρ W) (s : State ρ W) : X (signer ρ W) (Told y × State ρ W) := do
  let r ← Model.Adaptive.answer x y s
  (fun w => ((r.1, w), r.2)) <$> if refused y r.1 then (reason y s).run else pure none
/-- The answers Rep to oracle calls, and the reply with a reason to a move or a corruption. -/
abbrev Upper (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Two Rep (Told (ρ := ρ) (W := W))
variable (Φ : Face (signer ρ W))
/-- The same on a face. -/
abbrev Replies := Upper ρ W Φ.Rep
/-- An adversary that corrupts parties during the game and reads reasons. -/
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Act ρ W) (Replies Φ) α
/-- How the game answers a call: an oracle call through the face, and a move or a corruption through answer. -/
def host (x : Tests) : (y : Φ.O ⊕ Act ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The game, with the first step and the win of Rime.Model.AdaptiveGame. The released win asks that fewer than c parties
are corrupt at the end, and the weak win that fewer than c are corrupt or bound a session on the forged message. -/
def game (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W) :=
  .on Φ.ν (opening.via Φ.text) (host Φ x) fun f s => (Adaptive.final c k least weak f s).via Φ.text
/-- The chance of this win, with no cap on oracle calls. -/
def chance (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game Φ x c k least weak).chance A
/-- The chance of this win with at most qH oracle calls of the adversary. -/
def printed (x : Tests) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (opening.via Φ.text) (host Φ x) fun (f : Output ρ W × ℕ) s =>
    (· && decide (f.2 ≤ k.qH)) <$> (Adaptive.final c k least weak f.1 s).via Φ.text).chance fun vk =>
    (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
end Rime.Reasons.Adaptive
