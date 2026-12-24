import Rime.BoundSessions.Model.Game
import Rime.BoundSessions.Proof.Game.Base.Down
import Rime.BoundSessions.Proof.Game.Sessions.Down
/-! # Bound sessions: from the forgery game to the inner game

The layer down sends at most one message of the inner game for each move and calls no oracle of its own accord. -/
open Common.Hop
namespace Rime.BoundSessions.Model
export Rime.Model (setting Keys Output claim moveRec moveThird rename counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Whole
export Rime.Whole (short)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.Reply of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}

export Rime.Model (claim rename counting moveThird moveRec)

/-- The messages of the inner game that the layer down sends. -/
inductive Send (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) (short : p.name.length < 256) | start (i : Fin ρ.n) | step (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) (rnd : Key)
  | request (m link : ℕ) (y : Masked.Req ρ W)
abbrev Send.call : Send ρ W → Call (signer ρ W)
  | name p _ => .name p | start i => .start i | step m r => .step m r | recover i r => .recover i r
  | ack i gid rnd => .away i (.ack gid rnd) | request m l y => .request m l y
abbrev Send.Reply (y : Send ρ W) : Type := y.call.Reply
abbrev Lower (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Two Rep (Send.Reply (ρ := ρ) (W := W))
abbrev Upper (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Two Rep (Move.Reply (ρ := ρ) (W := W))
/-- The inner game on a face, for these messages alone. -/
def below (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (c : Win) : Game (Keys ρ W) (Lower ρ W Φ.Rep) (Forgery (setting ρ W)) :=
  .on Φ.ν ((raise ((BoundSessions.game (signer ρ W) c).first ())).via Φ.text)
    (fun | .inl o, s => (·, s) <$> Φ.shown o | .inr y, s => (BoundSessions.answer y.call s).via Φ.text)
    fun f s => (raise ((BoundSessions.game (signer ρ W) c).last f s)).via Φ.text

abbrev Below (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Prog ((O ⊕ Send ρ W) ⊕ Empty) (Two (Lower ρ W Rep) Nothing)
def send (y : Send ρ W) : Below ρ W Rep y.Reply := call (Sum.inl (Sum.inr y))
/-- One message for each move, but none for a name of 256 bytes or more. An acknowledgement gets a fresh rnd, and what a failed step shows is dropped. -/
def relay : (y : Move ρ W) → Links → Below ρ W Rep (y.Reply × Links)
  | .name p, s => if h : p.name.length < 256 then (fun _ => ((), s)) <$> send (.name p h) else pure ((), s)
  | .start j, s => (fun r : Option (BoundSessions.Message (setting ρ W)) => (r.bind _root_.Rime.BoundSessions.Model.seen, s)) <$> send (.start j)
  | .deliver m r, s => (fun r : Option (BoundSessions.Message (setting ρ W)) => (r.bind _root_.Rime.BoundSessions.Model.seen, s)) <$> send (.step m r)
  | .recover j r, s => (fun r : Bool × Bytes => (r.1, s)) <$> send (.recover j r)
  | .ack j gid, s => do let rnd ← sample (unif Key); (·, s) <$> send (.ack j gid rnd)
  | .request m y, s => (·, s) <$> send (.request m 0 y)
/-- The layer from the forgery game to the inner game. -/
def down (ρ : Row) (W : World ρ.n) (Rep : O → Type) : Layer (Keys ρ W) (Upper ρ W Rep) (Output ρ W)
    (Keys ρ W) (Lower ρ W Rep) (Forgery (setting ρ W)) where
  σ := Links
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ())
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩

theorem Send.fair (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : C.Fair y.call := by
  cases y <;> first | assumption | trivial
theorem Send.bare (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : Wide.Bare C (.send y.call (y.fair C)) := fun _ h => by cases h
/-- The renaming of calls and messages into the inner game on typed oracles. -/
def toTyped (ρ : Row) (W : World ρ.n) : Layer (Keys ρ W) (Lower ρ W (_root_.Rime.BoundSessions.Model.typed (signer ρ W)).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Call.Reply (T := signer ρ W)) (Forgery (setting ρ W)) :=
  rename _ (fun | .inl z => .ora z | .inr y => y.call) fun | .inl _, r => r | .inr _, r => r
/-- The same for the inner game on bytes. -/
def toBytes (C : Whole.Coding (signer ρ W)) (whole : Bool) : Layer (Keys ρ W) (Lower ρ W (_root_.Rime.BoundSessions.Model.bytes C whole).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Whole.Ask.Reply (C := C)) (Forgery (setting ρ W)) :=
  rename _ (fun | .inl z => .hash z | .inr y => .send y.call (y.fair C)) fun | .inl _, r => r | .inr _, r => r
/-- The same for the inner game on both functions. -/
def toBoth (C : Whole.Coding (signer ρ W)) : Layer (Keys ρ W) (Lower ρ W (_root_.Rime.BoundSessions.Model.both C).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Wide.Ask.Reply Whole.Ask.Reply (ok := Wide.Bare C)) (Forgery (setting ρ W)) :=
  rename _ (fun
      | .inl (.inl p) => .x p
      | .inl (.inr y) => .send (.hash (.o y)) fun _ h => by cases h
      | .inr y => .send (.send y.call (y.fair C)) (y.bare C))
    fun | .inl (.inl _), r => r | .inl (.inr _), r => r | .inr _, r => r

variable (h : Fin ρ.n)
def moveMove : Move ρ W → Move ρ (counting W h)
  | .name p => .name ⟨p.name, p.keys⟩ | .start i => .start i | .deliver m r => .deliver m (_root_.Rime.BoundSessions.Model.moveReply h r)
  | .recover i r => .recover i (moveRec h r) | .ack i gid => .ack i gid | .request m y => .request m (moveReq h y)
def backReply : (y : Move ρ W) → (moveMove h y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r => r
  | .start _, r | .deliver .., r => Option.map (_root_.Rime.BoundSessions.Model.backSent h) r
  | .request _ .offer, r | .request _ (.commit ..), r | .request _ (.reveal ..), r | .request _ (.sign ..), r => r
/-- The adversary in the world that counts the runs of the party h. -/
def move (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) :
    Keys ρ (counting W h) → Prog (O ⊕ Move ρ (counting W h)) (Upper ρ (counting W h) Rep) (Output ρ (counting W h)) := fun vk =>
  (fun f => ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl o => call (Sum.inl o)
    | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
end Rime.BoundSessions.Model
