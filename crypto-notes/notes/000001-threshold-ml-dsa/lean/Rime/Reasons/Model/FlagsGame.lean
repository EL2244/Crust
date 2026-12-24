import Rime.Model.FlagsGame
import Rime.Reasons.Statement.Reductions
/-! # Rime: accept bits first, with reasons

The game is that of Rime.Model.FlagsGame, with the same moves, states, records and win. Each reply has a second part,
which holds the reason after a step of an honest party that refuses. Respond refuses with the reason refused if it
finds its state and names more than four attempts. If it finds no state, it refuses with no reason. Each other move
has the reason of the same move of the masked game. The layer lift goes onto the masked game with reasons. It passes
each reason up, and gives the reason of Respond from the responses that it keeps. forget drops the second part of each
reply. -/
open Rime.Model
noncomputable section
namespace Rime.Reasons.Flags
open Classical Finset Function Shared.Games Common
open Rime.Model.Flags (Kept)
variable {ρ : Row} {W : World ρ.n} {α : Type}

/-- The moves of Rime.Model.FlagsGame. -/
abbrev Move := Model.Flags.Move
/-- The state of Rime.Model.FlagsGame. -/
abbrev State := Model.Flags.State
/-- The reply is a refusal. -/
def refuses : (y : Move ρ W) → y.Reply → Bool
  | .name _, _ => false | .recover .., b => !b | .start _, r | .deliver .., r | .ack .., r | .request .., r => r.isNone
/-- Why a move fails at the state s. Each move but Respond has the reason of the masked game, and Respond gives refused if
it finds its state. It fails itself if no step of an honest party runs. -/
def why : Move ρ W → State ρ W → Y (signer ρ W) Why
  | .name p, s => Reasons.why W.C (.name p) s.base
  | .start j, s => Reasons.why W.C (.start j) s.base
  | .deliver m r, s => Reasons.why W.C (.deliver m r) s.base
  | .recover j r, s => Reasons.why W.C (.recover j r) s.base
  | .ack j gid, s => Reasons.why W.C (.ack j gid) s.base
  | .request m .offer, s => Reasons.why W.C (.request m .offer) s.base
  | .request m (.commit hd salt), s => Reasons.why W.C (.request m (.commit hd salt)) s.base
  | .request m (.reveal hd S cms sum ctx msg), s => Reasons.why W.C (.request m (.reveal hd S cms sum ctx msg)) s.base
  | .request m (.sign hd sd), s => Reasons.why W.C (.request m (.sign hd sd)) s.base
  | .request m (.respond hd _), s => do test (s.base.processes[m]?.isSome ∧ (s.flagged m hd).isSome); pure .refused
/-- The reply to a move, and a reason. -/
abbrev Told (y : Move ρ W) : Type := y.Reply × Option Why
variable (x : Tests)
/-- The move runs as in Rime.Model.FlagsGame. If it is refused, the reason is computed on the state before the move. -/
def answer (y : Move ρ W) (s : State ρ W) : X (signer ρ W) (Told y × State ρ W) := do
  let r ← Model.Flags.answer x y s
  (fun d => ((r.1, d), r.2)) <$> if refuses y r.1 then (why y s).run else pure none
variable (Φ : Face (signer ρ W))
/-- What the adversary gets: the face's answer to an oracle call, and the reply with a reason to a move. -/
abbrev Replies := Two Φ.Rep (Told (ρ := ρ) (W := W))
/-- An adversary of this game, which reads reasons. -/
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
/-- How the game answers a call: an oracle call through the face, and a move through answer. -/
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The game, for an adversary that also reports a number of oracle calls. The win is that of the masked game on its part
of the state. Respond leaves no record. -/
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) :=
  .on Φ.ν (Flags.opening.via Φ.text) (host x Φ) fun f s => (final k least weak f s.base).via Φ.text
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
/-- Programs on the calls and moves of the masked game with reasons, with no private oracle. -/
abbrev Below (ρ : Row) (W : World ρ.n) (Rep : O → Type) :=
  Prog ((O ⊕ Model.Move ρ W) ⊕ _root_.Empty) (Two (Upper ρ W (Option Why) Rep) Nothing)
/-- A move, sent to the masked game with reasons. -/
def send (y : Model.Move ρ W) : Below ρ W Rep (y.Reply × Option Why) := call (Sum.inl (Sum.inr y))
/-- How lift answers a move. Each move but Sign and Respond goes down as it is. Sign goes down, its responses are kept and
its flags are sent. Respond takes the kept responses and sends those that it names, or refuses if it names more than
four. -/
def relay : (y : Move ρ W) → Kept ρ → Below ρ W Rep (Told y × Kept ρ)
  | .name p, s => (·, s) <$> send (.name p)
  | .start j, s => (·, s) <$> send (.start j)
  | .deliver m r, s => (·, s) <$> send (.deliver m r)
  | .recover j r, s => (·, s) <$> send (.recover j r)
  | .ack j gid, s => (·, s) <$> send (.ack j gid)
  | .request m .offer, s => (·, s) <$> send (.request m .offer)
  | .request m (.commit hd salt), s => (·, s) <$> send (.request m (.commit hd salt))
  | .request m (.reveal hd S cms sum ctx msg), s => (·, s) <$> send (.request m (.reveal hd S cms sum ctx msg))
  | .request m (.sign hd sd), s => (fun r : Option (Fin ρ.K → Option (Vec 5 Fq)) × Option Why =>
      ((r.1.map fun z k => (z k).isSome, r.2), r.1.elim s fun z => update s (m, hd) (some z))) <$> send (.request m (.sign hd sd))
  | .request m (.respond hd want), s => pure (((s (m, hd)).bind fun z =>
      if #{k | want k} ≤ 4 then some fun k => if want k then z k else none else none,
      if (s (m, hd)).isSome ∧ 4 < #{k | want k} then some .refused else none), update s (m, hd) none)
variable (ρ W Rep) in
/-- The layer onto the masked game with reasons. It passes the adversary's oracle calls on and makes none of its own. -/
def lift (α : Type) : Layer (Keys ρ W) (Two Rep (Told (ρ := ρ) (W := W))) α (Keys ρ W) (Upper ρ W (Option Why) Rep) α where
  σ := Kept ρ
  Z := _root_.Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, fun _ => none)
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure f
end
variable {Φ}
/-- The adversary under this layer, on a face. -/
abbrev lifted (A : Player Φ α) : Reasons.Player Φ (Option Why) α := (lift ρ W Φ.Rep α).run A
/-- An adversary of Rime.Model.FlagsGame, as an adversary of this game. It reads the first part of each reply alone. -/
def forget (A : Model.Flags.Player Φ α) : Player Φ α := fun vk => (A vk).via fun
  | .inl o => call (Sum.inl o)
  | .inr y => Prod.fst <$> call (Sum.inr y)
end Rime.Reasons.Flags
