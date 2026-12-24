import Rime.Mldsa87.Proof.Game.Down
/-! # Rime at ML-DSA-87: the forgery game with wanted attempts

This module defines the game for the option of the masked form in which the Sign request names the wanted attempts
(V23). A party runs the accept test and sends a response only for these, and does not compute its coins for the
others. The layer drop sends Sign to the masked game with no such field and drops the responses that are not wanted. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Wanted
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}

/-- The session requests. Offer, Commit and Reveal are those of the masked form, and Sign also names the wanted attempts. -/
inductive Req (ρ : Row) (W : World ρ.n)
  | offer | commit (hd : Dig) (salt : Key)
  | reveal (hd : Dig) (S : SignerSet (setting ρ W)) (cms : Fin ρ.n → Dig) (sum : Masked.Wraps ρ) (ctx msg : Bytes)
  | sign (hd : Dig) (sd : Fin ρ.n → Seed) (want : Fin ρ.K → Bool)
/-- The request of the masked form, with the wanted attempts left out. -/
abbrev Req.plain : Req ρ W → Masked.Req ρ W
  | offer => .offer | commit hd salt => .commit hd salt | reveal hd S cms sum ctx msg => .reveal hd S cms sum ctx msg
  | sign hd sd _ => .sign hd sd
/-- Sign. The picks and the label of the challenges read all attempts. Only wanted attempts get the accept test and a
response, and the record lists those that were answered. -/
def signStep (g : Group (setting ρ W)) (a : Share (setting ρ W)) (hd : Dig) (sd : Fin ρ.n → Seed) (want : Fin ρ.K → Bool) (s : Store ρ W) :
    Masked.Z ρ W (Option (Fin ρ.K → Option (Vec 7 Fq)) × Store ρ W × List (Note (setting ρ W))) :=
  match s.revealed hd with
  | some (v, c) => do
    let s' := { s with revealed := update s.revealed hd none }
    let o ← each ρ.n fun j => if j ∈ c.S.1 then Masked.H (.commit g.gid j (sd j)) else pure (c.commits j, 0)
    if ∀ j, (o j).1 = c.commits j then do
      let pk ← Masked.picks g Masked.fips c (∑ j, (o j).2)
      if ∃ k, (pk k).isSome then do
        let lb ← Masked.H (.challenges c.ssid fun k => (pk k).elim (List.replicate 64 0) (·.ctilde))
        let z ← each ρ.K fun k => ((pk k).filter fun _ => want k).elim (pure none) fun y => Masked.share a c.S v lb k y.c
        pure (some z, s', [.answer c.ssid ((List.finRange ρ.K).filterMap fun k => (z k).bind fun _ => (pk k).map (k, ·.point))])
      else pure (none, s', [])
    else pure (none, s', [])
  | none => pure (none, s, [])
/-- The steps of a session: this Sign, and the other steps of the masked form. -/
def session (g : Group (setting ρ W)) (a : Share (setting ρ W)) :
    (y : Req ρ W) → Store ρ W → Masked.Z ρ W (Option y.plain.Rep × Store ρ W × List (Note (setting ρ W)))
  | .sign hd sd want => signStep g a hd sd want
  | .offer => Model.session g a .offer
  | .commit hd salt => Model.session g a (.commit hd salt)
  | .reveal hd S cms sum ctx msg => Model.session g a (.reveal hd S cms sum ctx msg)

/-- The adversary's moves: those of the masked game, with the requests above. -/
inductive Move (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Req ρ W)
/-- The move of the masked game, with the wanted attempts left out. -/
abbrev Move.plain : Move ρ W → Model.Move ρ W
  | name p => .name p | start i => .start i | deliver m r => .deliver m r | recover i r => .recover i r
  | ack i gid => .ack i gid | request m y => .request m y.plain
/-- A move has the type of reply of its plain move. -/
abbrev Move.Reply (y : Move ρ W) : Type := y.plain.Reply
variable (x : Tests)
/-- A request runs the session above on a process. The other moves are answered as in the masked game. -/
def answer : (y : Move ρ W) → State ρ W → X (signer ρ W) (y.Reply × State ρ W)
  | .request m y, s => match s.processes[m]? with
    | some (g, a) => (fun r => (r.1, { s with kept := update s.kept m r.2.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.log }))
        <$> (session g a.toShare y (s.kept m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
  | .name p, s => Model.answer x (.name p) s
  | .start j, s => Model.answer x (.start j) s
  | .deliver m r, s => Model.answer x (.deliver m r) s
  | .recover j r, s => Model.answer x (.recover j r) s
  | .ack j gid, s => Model.answer x (.ack j gid) s
variable (Φ : Face (signer ρ W))
/-- The replies to oracle calls and to moves. -/
abbrev Replies := Two Φ.Rep (Move.Reply (ρ := ρ) (W := W))
/-- An adversary: given the honest identity keys, a program that calls the oracles of a face and makes moves. -/
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
/-- How the game answers a call: an oracle call through the face, and a move through answer. -/
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The game on a face, with the first step and the win of the masked game. -/
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) :=
  .on Φ.ν (setup.via Φ.text) (host x Φ) fun f s => (final k least weak f s).via Φ.text
/-- The adversary with a count of its own oracle calls. -/
def tallied {Φ : Face (signer ρ W)} (A : Player Φ α) : Player Φ (α × ℕ) := fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
/-- The chance of a win with at most qH oracle calls by the adversary. -/
def printed (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance (tallied A)
/-- The chance of a win with no cap on the adversary's calls. -/
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance fun vk => (·, 0) <$> A vk

/-- The reply to a move, from the reply to its plain move: at Sign the responses that are not wanted are dropped. -/
def Move.back : (y : Move ρ W) → y.Reply → y.Reply
  | .request _ (.sign _ _ want), r => Option.map (fun z k => if want k then z k else none) r
  | _, r => r
section
variable {O : Type} {Rep : O → Type}
/-- A call of this game as a call of the masked game. -/
def down : O ⊕ Move ρ W → O ⊕ Model.Move ρ W | .inl o => .inl o | .inr y => .inr y.plain
/-- The reply to a call, from the reply below. -/
def up : (y : O ⊕ Move ρ W) → Upper ρ W Rep (down y) → Two Rep (Move.Reply (ρ := ρ) (W := W)) y
  | .inl _, r => r | .inr y, r => y.back r
variable (ρ W Rep) in
/-- The adversary of the masked game that runs an adversary of this game once. It renames calls, and makes no call and no
draw of its own. -/
def drop (α : Type) : Layer (Keys ρ W) (Two Rep (Move.Reply (ρ := ρ) (W := W))) α (Keys ρ W) (Upper ρ W Rep) α :=
  rename _ down up
end
/-- The adversary A under the layer drop, on a face. -/
abbrev dropped {Φ : Face (signer ρ W)} (A : Player Φ α) : Model.Player Φ α := (drop ρ W Φ.Rep α).run A

/-- The move of this game that wants all attempts. -/
def all : Model.Move ρ W → Move ρ W
  | .name p => .name p | .start i => .start i | .deliver m r => .deliver m r | .recover i r => .recover i r
  | .ack i gid => .ack i gid | .request m .offer => .request m .offer | .request m (.commit hd salt) => .request m (.commit hd salt)
  | .request m (.reveal hd S cms sum ctx msg) => .request m (.reveal hd S cms sum ctx msg)
  | .request m (.sign hd sd) => .request m (.sign hd sd fun _ => true)
/-- The reply to that move, as a reply of the masked game. -/
def same : (y : Model.Move ρ W) → (all y).Reply → y.Reply
  | .name _, r | .start _, r | .deliver .., r | .recover .., r | .ack .., r | .request _ .offer, r | .request _ (.commit ..), r
  | .request _ (.reveal ..), r | .request _ (.sign ..), r => r
/-- A call of the masked game, made in this game. -/
def wanting (Φ : Face (signer ρ W)) : (y : Φ.O ⊕ Model.Move ρ W) → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) (Model.Replies Φ y)
  | .inl o => call (Sum.inl o)
  | .inr y => same y <$> call (Sum.inr (all y))
/-- An adversary of the masked game as an adversary of this game. -/
def raised {Φ : Face (signer ρ W)} (B : Model.Player Φ α) : Player Φ α := fun vk => (B vk).via (wanting Φ)
end Rime.Mldsa87.MaskedForm.Model.Wanted
