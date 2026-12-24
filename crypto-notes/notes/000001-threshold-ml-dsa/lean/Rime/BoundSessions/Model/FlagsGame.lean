import Rime.BoundSessions.Model.FlagsSigning
import Rime.BoundSessions.Statement.Down
/-! # Bound sessions with accept bits first: the forgery game -/
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests setting Keys Output)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Flags

end Rime.BoundSessions.Model.Flags
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {α : Type}

/-- The moves of the game with bound sessions, with the requests of accept bits first. -/
inductive Move (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) | start (i : Fin ρ.n) | deliver (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) | request (m : ℕ) (y : Req ρ W)
abbrev Move.Reply : Move ρ W → Type
  | name _ => Unit | start _ | deliver .. => Option (_root_.Rime.BoundSessions.Model.Message ρ W) | recover .. => Bool | ack .. => Option W.identity.Sig
  | request _ y => Option y.Rep
/-- The state of the game with bound sessions, and what Sign keeps for Respond under each process and handle. -/
structure State (ρ : Row) (W : World ρ.n) where (base : Model.State ρ W) (flagged : ℕ → Dig → Option (Flagged ρ W))
def onBase {β : Type} (t : Model.State ρ W → X (signer ρ W) (β × Model.State ρ W)) (s : State ρ W) :
    X (signer ρ W) (β × State ρ W) :=
  (fun r => (r.1, { s with base := r.2 })) <$> t s.base
def opening : X (signer ρ W) (Keys ρ W × State ρ W) := (fun r => (r.1, ⟨r.2, fun _ _ => none⟩)) <$> setup
variable (x : Tests)
/-- Sign and Respond run the steps of Rime.BoundSessions.Model.FlagsSigning. The other moves are those of the game with
bound sessions. -/
def answer : (y : Move ρ W) → State ρ W → X (signer ρ W) (y.Reply × State ρ W)
  | .name p, s => onBase (Model.answer x (.name p)) s
  | .start j, s => onBase (Model.answer x (.start j)) s
  | .deliver m r, s => onBase (Model.answer x (.deliver m r)) s
  | .recover j r, s => onBase (Model.answer x (.recover j r)) s
  | .ack j gid, s => onBase (Model.answer x (.ack j gid)) s
  | .request m .offer, s => onBase (Model.answer x (.request m .offer)) s
  | .request m (.commit hd salt S hds), s => onBase (Model.answer x (.request m (.commit hd salt S hds))) s
  | .request m (.reveal hd S cms sum ctx msg), s =>
    onBase (Model.answer x (.request m (.reveal hd S cms sum ctx msg))) s
  | .request m (.sign hd sd t), s => match s.base.processes[m]? with
    | some (g, a) => (fun r => (r.1,
        ⟨{ s.base with kept := update s.base.kept m r.2.1.1, log := r.2.2.map (g.gid, a.i, ·) ++ s.base.log },
          update s.flagged m r.2.1.2⟩)) <$>
        (signStep g a.toShare hd sd t (s.base.kept m) (s.flagged m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
  | .request m (.answer hd want), s => match s.base.processes[m]? with
    | some (_, a) => (fun r => (r.1, { s with flagged := update s.flagged m r.2 })) <$>
        (answerStep a.toShare hd want (s.flagged m)).via (a.answer (T := signer ρ W))
    | none => pure (none, s)
variable (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W))
abbrev Replies := Two Φ.Rep (Move.Reply (ρ := ρ) (W := W))
abbrev Player (α : Type) := Keys ρ W → Prog (Φ.O ⊕ Move ρ W) (Replies Φ) α
def host : (y : Φ.O ⊕ Move ρ W) → State ρ W → Prog Φ.Z Φ.V (Replies Φ y × State ρ W)
  | .inl o, s => (·, s) <$> Φ.shown o
  | .inr y, s => (answer x y s).via Φ.text
/-- The game. The win is that of the game with bound sessions, on the records that Reveal and Sign leave. -/
def game (k : Counts) (least : Prop) (weak : Bool) : Game (Keys ρ W) (Replies Φ) (Output ρ W × ℕ) :=
  .on Φ.ν (opening.via Φ.text) (host x Φ) fun f s => (final k least weak f s.base).via Φ.text
def tallied {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (A : Player Φ α) : Player Φ (α × ℕ) := fun vk =>
  (A vk).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) 0
/-- The chance of a win with at most qH oracle calls by the adversary. -/
def printed (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance (tallied A)
/-- The chance of a win with no cap on the adversary's calls. -/
def chance (k : Counts) (least : Prop) (weak : Bool) (A : Player Φ (Output ρ W)) : ℝ :=
  (game x Φ k least weak).chance fun vk => (·, 0) <$> A vk

section
variable {O : Type} {Rep : O → Type}
abbrev Below (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Prog ((O ⊕ Model.Move ρ W) ⊕ Empty) (Two (Upper ρ W Rep) Nothing)
def send (y : Model.Move ρ W) : Below ρ W Rep y.Reply := call (Sum.inl (Sum.inr y))
/-- Each move but Respond goes down as it is. The responses of a Sign are held back, and Respond hands out those that it
names. -/
def relay : (y : Move ρ W) → Kept ρ → Below ρ W Rep (y.Reply × Kept ρ)
  | .name p, s => (·, s) <$> send (.name p)
  | .start j, s => (·, s) <$> send (.start j)
  | .deliver m r, s => (·, s) <$> send (.deliver m r)
  | .recover j r, s => (·, s) <$> send (.recover j r)
  | .ack j gid, s => (·, s) <$> send (.ack j gid)
  | .request m .offer, s => (·, s) <$> send (.request m .offer)
  | .request m (.commit hd salt S hds), s => (·, s) <$> send (.request m (.commit hd salt S hds))
  | .request m (.reveal hd S cms sum ctx msg), s => (·, s) <$> send (.request m (.reveal hd S cms sum ctx msg))
  | .request m (.sign hd sd t), s => (fun r : Option (Fin ρ.K → Option (Vec 5 Fq)) =>
      (r.map fun z k => (z k).isSome, r.elim s fun z => update s (m, hd) (some z))) <$> send (.request m (.sign hd sd t))
  | .request m (.answer hd want), s => pure ((s (m, hd)).bind fun z =>
      if #{k | want k} ≤ 4 then some fun k => if want k then z k else none else none, update s (m, hd) none)
variable (ρ W Rep) in
/-- The adversary of the game with bound sessions that runs an adversary of this game. It makes no oracle call and no draw
of its own. -/
def lift (α : Type) : Layer (Keys ρ W) (Two Rep (Move.Reply (ρ := ρ) (W := W))) α (Keys ρ W) (Upper ρ W Rep) α where
  σ := Kept ρ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, fun _ => none)
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure f
end
abbrev lifted {Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)} (A : Player Φ α) : Model.Player Φ α := (lift ρ W Φ.Rep α).run A
end Rime.BoundSessions.Model.Flags
