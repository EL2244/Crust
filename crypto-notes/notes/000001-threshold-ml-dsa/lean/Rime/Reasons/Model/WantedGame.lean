import Rime.Model.WantedGame
import Rime.Reasons.Statement.Reductions
/-! # Rime: wanted attempts, with reasons

The game is that of Rime.Model.WantedGame, with the same moves, states, records and win. Each reply has a second part,
which holds the reason of the masked game's move after a step of an honest party that refuses. The layer drop goes
onto the masked game with reasons and passes each reason up. forget drops the second part of each reply, and raised is
the way back from the masked game with reasons. -/
open Rime.Model Rime.Model.Wanted
noncomputable section
namespace Rime.Reasons.Wanted
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}

/-- The moves of Rime.Model.WantedGame. -/
abbrev Move := Model.Wanted.Move
/-- The reply to a move, and a reason. -/
abbrev Told (y : Move ρ W) : Type := y.Reply × Option Why
variable (x : Tests)
/-- The move runs as in Rime.Model.WantedGame. If it is refused, the reason is that of the masked game's move, on the
state before it. -/
def answer (y : Move ρ W) (s : Model.State ρ W) : X (signer ρ W) (Told y × Model.State ρ W) := do
  let r ← Model.Wanted.answer x y s
  (fun d => ((r.1, d), r.2)) <$> if refuses y.plain r.1 then (why W.C y.plain s).run else pure none
variable (Φ : Face (signer ρ W))
/-- What the adversary gets: the face's answer to an oracle call, and the reply with a reason to a move. -/
abbrev Replies := Two Φ.Rep (Told (ρ := ρ) (W := W))
/-- An adversary of this game, which reads reasons. -/
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
/-- How the game answers a call: an oracle call through the face, and a move through answer. -/
def host : (y : Φ.O ⊕ Move ρ W) → Model.State ρ W → Prog Φ.Z Φ.V (Replies Φ y × Model.State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The game, for an adversary that also reports a number of oracle calls, with the first step and the win of the masked
game. -/
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) :=
  .on Φ.ν (setup.via Φ.text) (host x Φ) fun f s => (final k least weak f s).via Φ.text
/-- The adversary with the count of its oracle calls. -/
def tallied {Φ : Face (signer ρ W)} (A : Player Φ α) : Player Φ (α × ℕ) := fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
/-- The chance of a win with at most qH oracle calls of the adversary. -/
def printed (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance (tallied A)
/-- The chance of the win with no cap on oracle calls. -/
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance fun vk => (·, 0) <$> A vk

section
variable {O : Type} {Rep : O → Type}
/-- The answer to a call, from the answer below. The responses that were not wanted are dropped, and the reason stays. -/
def up : (y : O ⊕ Move ρ W) → Upper ρ W (Option Why) Rep (Wanted.down y) → Two Rep (Told (ρ := ρ) (W := W)) y
  | .inl _, r => r | .inr y, r => (y.back r.1, r.2)
variable (ρ W Rep) in
/-- The layer onto the masked game with reasons. It sends Sign down without the list of wanted attempts. It passes the
adversary's oracle calls on and makes none of its own. -/
def drop (α : Type) : Layer (Keys ρ W) (Two Rep (Told (ρ := ρ) (W := W))) α (Keys ρ W) (Upper ρ W (Option Why) Rep) α :=
  rename _ Wanted.down up
end
variable {Φ}
/-- The adversary under this layer, on a face. -/
abbrev dropped (A : Player Φ α) : Reasons.Player Φ (Option Why) α := (drop ρ W Φ.Rep α).run A
/-- An adversary of Rime.Model.WantedGame, as an adversary of this game. It reads the first part of each reply alone. -/
def forget (A : Model.Wanted.Player Φ α) : Player Φ α := fun vk => (A vk).via fun
  | .inl o => call (Sum.inl o)
  | .inr y => Prod.fst <$> call (Sum.inr y)
/-- A call or move of the masked game with reasons, made in this game, where each Sign wants all attempts. -/
def wanting (Φ : Face (signer ρ W)) :
    (y : Φ.O ⊕ Model.Move ρ W) → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) (Reasons.Replies Φ (Option Why) y)
  | .inl o => call (Sum.inl o)
  | .inr y => (fun r => (same y r.1, r.2)) <$> call (Sum.inr (Wanted.all y))
/-- An adversary of the masked game with reasons, as an adversary of this game. -/
def raised (B : Reasons.Player Φ (Option Why) α) : Player Φ α := fun vk => (B vk).via (wanting Φ)
end Rime.Reasons.Wanted
