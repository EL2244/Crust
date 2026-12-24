import Rime.Reasons.Model.Reasons
/-! # Rime: the forgery game in which a refused step says why

The game is that of Rime.Model.Game, with the same moves, states, records and win. Each reply has a second part. After
a move that is refused, it holds what the tell τ gives for this move at the state before it. The game with reasons
takes the tell reasons, which gives the reason of Rime.Reasons.Model.Reasons if a step of an honest party ran and
failed. -/
open Rime.Model
noncomputable section
namespace Rime.Reasons
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α D O : Type}

/-- What the game shows beside a reply: quiet after a move that is answered, and tell after one that is refused. -/
structure Tell (ρ : Row) (W : World ρ.n) (D : Type) where
  /-- The value beside a reply that is no refusal. -/
  (quiet : D)
  /-- The program that gives the value beside a refusal, from the move and the state before it. -/
  (tell : Move ρ W → Model.State ρ W → X (signer ρ W) D)
/-- The reasons of honest parties. -/
def reasons (W : World ρ.n) : Tell ρ W (Option Why) := ⟨none, fun y s => (why W.C y s).run⟩
/-- The reply is a refusal: Recover fails, or another move but name gets nothing. -/
def refuses : (y : Move ρ W) → y.Reply → Bool
  | .name _, _ => false | .recover .., b => !b | .start _, r | .deliver .., r | .ack .., r | .request .., r => r.isNone
/-- The reply to a move, with its second part. -/
abbrev Told (D : Type) (y : Move ρ W) : Type := y.Reply × D
variable (τ : Tell ρ W D) (x : Tests)
/-- The move runs as in Rime.Model.Game. If it is refused, the tell runs on the state before the move. -/
def answer (y : Move ρ W) (s : Model.State ρ W) : X (signer ρ W) (Told D y × Model.State ρ W) := do
  let r ← Model.answer x y s
  (fun d => ((r.1, d), r.2)) <$> if refuses y r.1 then τ.tell y s else pure τ.quiet
variable (Φ : Face (signer ρ W))
/-- What the adversary gets: the face's answer to an oracle call, and the reply with its second part to a move. -/
abbrev Replies (D : Type) := Two Φ.Rep (Told (ρ := ρ) (W := W) D)
/-- An adversary: given the honest identity keys, a program that calls the oracles of a face, makes moves and reads both
parts of each reply. -/
abbrev Player (D α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ D) α
/-- How the game answers a call: an oracle call through the face, and a move through answer. -/
def host : (y : Φ.O ⊕ Move ρ W) → Model.State ρ W → Prog Φ.Z Φ.V (Replies Φ D y × Model.State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer τ x y s).via Φ.text
/-- The game, for an adversary that also reports a number of oracle calls. -/
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ D) (Output ρ W × ℕ) :=
  .on Φ.ν (setup.via Φ.text) (host τ x Φ) fun f s => (final k least weak f s).via Φ.text
/-- The adversary with the count of its oracle calls. -/
def tallied {Φ : Face (signer ρ W)} (A : Player Φ D α) : Player Φ D (α × ℕ) := fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
/-- The chance of a win with at most qH oracle calls of the adversary. -/
def printed (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ D (Output ρ W)) : ℝ :=
  (game τ x Φ k least weak).chance (tallied A)
/-- The chance of the win with no cap on oracle calls. -/
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ D (Output ρ W)) : ℝ :=
  (game τ x Φ k least weak).chance fun vk => (·, 0) <$> A vk
end Rime.Reasons
