import Rime.Estimates.Repair.Model.Forgery
import Rime.Proof.Game.Down
/-! # Keys from seeds and repair: the layers under the forgery game

below is the inner game with the specification's checks, on a face of the oracles. down makes an adversary of it from
one of the forgery game, and calls no oracle of its own. move carries an adversary to the world that counts the runs
of another party. -/
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Estimates.Repair.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}

/-- The messages that down sends to the inner game. They leave out oracle calls, the calls other and bare, and each call
away that is not an acknowledgement. -/
inductive Send (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) (short : p.name.length < 256) | start (i : Fin ρ.n) | step (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) (rnd : Key)
  | request (m link : ℕ) (y : Masked.Req ρ W)
  | publish (k : ℕ) (r : RecoveryData (setting ρ W)) (q : Fin ρ.n) | give (m : ℕ) (q : Fin ρ.n) (ek : W.kem.EK)
  | take (k : ℕ) (r : RecoveryData (setting ρ W)) (q : Fin ρ.n) (l : List (Fin ρ.n × Parcel (setting ρ W)))
  | reload (k : ℕ) (r : RecoveryData (setting ρ W)) (q : Fin ρ.n) (b : Box)
/-- The message as a call of the inner game. -/
abbrev Send.call : Send ρ W → Call (signer ρ W)
  | name p _ => .name p | start i => .start i | step m r => .step m r | recover i r => .recover i r
  | ack i gid rnd => .away i (.ack gid rnd) | request m l y => .request m l y | publish k r q => .publish k r q
  | give m q ek => .give m q ek | take k r q l => .take k r q l | reload k r q b => .reload k r q b
/-- The reply of the inner game to the message. -/
abbrev Send.Reply (y : Send ρ W) : Type := y.call.Reply
/-- The replies below the layer: those of the oracles and those of the inner game. -/
abbrev Lower (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Two Rep (Send.Reply (ρ := ρ) (W := W))
/-- The replies above the layer: those of the oracles and those of the forgery game. -/
abbrev Upper (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Two Rep (Move.Reply (ρ := ρ) (W := W))
/-- The inner game with the specification's checks, on a face, for the messages that down sends. -/
def below [Caps] (Φ : Face (signer ρ W)) (c : Win) : Game (Keys ρ W) (Lower ρ W Φ.Rep) (Forgery (setting ρ W)) :=
  .on Φ.ν ((raise ((Repair.game (signer ρ W) c).first ())).via Φ.text)
    (fun | .inl o, s => (·, s) <$> Φ.shown o | .inr y, s => (Plain.answer y.call s).via Φ.text)
    fun f s => (raise ((Repair.game (signer ρ W) c).last f s)).via Φ.text

/-- The state of down: the next unused link, for each process and handle the link of its state at each of four stages, and
the place of each process. -/
structure Links (n : ℕ) where
  (next : ℕ) (offered committed revealed flagged : ℕ × Dig → Option ℕ) (places : List (Fin n))
/-- No link is used and no process exists. -/
def Links.first (n : ℕ) : Links n := ⟨0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, []⟩
/-- Programs of the layer, which call the oracles and send messages to the inner game. -/
abbrev Below (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Prog ((O ⊕ Send ρ W) ⊕ Empty) (Two (Lower ρ W Rep) Nothing)
/-- One message to the inner game. -/
def send (y : Send ρ W) : Below ρ W Rep y.Reply := call (Sum.inl (Sum.inr y))
/-- An Offer on a new link. The handle that it returns is kept with this link. -/
def fresh (m : ℕ) (s : Links ρ.n) : Below ρ W Rep (Option Dig × Links ρ.n) := do
  let r : Option Dig ← send (.request m s.next .offer); let s' : Links ρ.n := { s with next := s.next + 1 }
  pure (r, r.elim s' fun hd => { s' with offered := update s.offered (m, hd) s.next })
/-- If a process was made, its place q is noted. -/
def Links.placed (s : Links ρ.n) (q : Fin ρ.n) (made : Bool) : Links ρ.n := if made then { s with places := s.places ++ [q] } else s
/-- How down answers a move. Each step of a session goes to the link that holds the state under its handle, and is refused
if there is none. The state then moves to the next stage or is forgotten. A Commit that answers is followed by an
Offer on a new link, whose handle the reply carries. The layer refuses a name of 256 bytes or more, Help for the
helper's own place and Restore on more than N messages, and it drops the messages that name the repaired place as
sender. It draws rnd for an acknowledgement, and it drops the numbers of draws and what a failed step shows. -/
def relay : (y : Move ρ W) → Links ρ.n → Below ρ W Rep (y.Reply × Links ρ.n)
  | .name p, s => if h : p.name.length < 256 then (fun _ => ((), s)) <$> send (.name p h) else pure ((), s)
  | .start j, s => (fun r : Option (Message (setting ρ W)) => (r.bind seen, s)) <$> send (.start j)
  | .deliver m r, s => (fun r : Option (Message (setting ρ W)) => (r.bind seen, s)) <$> send (.step m r)
  | .recover j r, s => (fun r : Bool × Bytes => (r.1, s.placed j r.1)) <$> send (.recover j r)
  | .ack j gid, s => do let rnd ← sample (unif Key); (·, s) <$> send (.ack j gid rnd)
  | .request m .offer, s => fresh m s
  | .request m (.commit hd salt), s => match s.offered (m, hd) with
    | some l => do
      let s' := { s with offered := update s.offered (m, hd) none }
      let r : Option (Dig × Masked.Wraps ρ × Dig) ← send (.request m l (.commit hd salt))
      match r with
      | some y => do
        let o ← fresh m { s' with committed := update s.committed (m, hd) l }; pure (o.1.map fun hd' => (y.1, y.2.1, hd'), o.2)
      | none => pure (none, s')
    | none => pure (none, s)
  | .request m (.reveal hd S cms sum ctx msg), s => match s.committed (m, hd) with
    | some l => let s' := { s with committed := update s.committed (m, hd) none }
      (fun r : Option Seed => (r, if r.isSome then { s' with revealed := update s.revealed (m, hd) l } else s')) <$>
        send (.request m l (.reveal hd S cms sum ctx msg))
    | none => pure (none, s)
  | .request m (.sign hd sd), s => match s.revealed (m, hd) with
    | some l => let s' := { s with revealed := update s.revealed (m, hd) none }
      (fun r : Option (Fin ρ.K → Bool) => (r, if r.isSome then { s' with flagged := update s.flagged (m, hd) l } else s')) <$>
        send (.request m l (.sign hd sd))
    | none => pure (none, s)
  | .request m (.answer hd want), s => match s.flagged (m, hd) with
    | some l => (·, { s with flagged := update s.flagged (m, hd) none }) <$> send (.request m l (.answer hd want))
    | none => pure (none, s)
  | .requestRepair k r q, s => (·, s) <$> send (.publish k r q)
  | .help m q ek, s => if s.places[m]? = some q then pure (none, s) else (·, s) <$> send (.give m q ek)
  | .restore k r q l, s => if l.length ≤ ρ.n then
      (fun r : Option Box × List Bool × List Key => (r.1, s)) <$> send (.take k r q (l.filter (·.1 ≠ q))) else pure (none, s)
  | .recoverDevice k r q b, s => (fun r : Bool × Bytes => (r.1, s.placed q r.1)) <$> send (.reload k r q b)
/-- The layer to the inner game. It gives each offer a link of its own, asks for a new offer after a Commit, forgets a
link once a step has used its state, draws the randomness of an acknowledgement, refuses what the specification
refuses and the inner game serves, and drops what a failed step shows. -/
def down (ρ : Row) (W : World ρ.n) (Rep : O → Type) : Layer (Keys ρ W) (Upper ρ W Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Lower ρ W Rep) (Forgery (setting ρ W)) where
  σ := Links ρ.n
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, .first _)
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure f

theorem Send.fair (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : C.Fair y.call := by
  cases y <;> first | assumption | trivial
theorem Send.bare (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : Wide.Bare C (.send y.call (y.fair C)) := fun _ h => by cases h
/-- The layer that renames oracle calls and messages to calls of the inner game on typed oracles. -/
def toTyped (ρ : Row) (W : World ρ.n) : Layer (Keys ρ W) (Lower ρ W (typed (signer ρ W)).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Call.Reply (T := signer ρ W)) (Forgery (setting ρ W)) :=
  Model.rename _ (fun | .inl z => .ora z | .inr y => y.call) fun | .inl _, r => r | .inr _, r => r
/-- The same for the inner game on bytes. -/
def toBytes (C : Whole.Coding (signer ρ W)) (whole : Bool) : Layer (Keys ρ W) (Lower ρ W (bytes C whole).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Whole.Ask.Reply (C := C)) (Forgery (setting ρ W)) :=
  Model.rename _ (fun | .inl z => .hash z | .inr y => .send y.call (y.fair C)) fun | .inl _, r => r | .inr _, r => r
/-- The same for the inner game on both hashes. -/
def toBoth (C : Whole.Coding (signer ρ W)) : Layer (Keys ρ W) (Lower ρ W (both C).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Wide.Ask.Reply Whole.Ask.Reply (ok := Wide.Bare C)) (Forgery (setting ρ W)) :=
  Model.rename _ (fun
      | .inl (.inl p) => .x p
      | .inl (.inr y) => .send (.hash (.o y)) fun _ h => by cases h
      | .inr y => .send (.send y.call (y.fair C)) (y.bare C))
    fun | .inl (.inl _), r => r | .inl (.inr _), r => r | .inr _, r => r

/-- The world that counts the runs of the party h. -/
abbrev counting (W : World ρ.n) (h : Fin ρ.n) : World ρ.n := { W with h := h }
variable (h : Fin ρ.n)
/-- An entry of round 3, as a value of the world that counts the runs of h. The values of the two worlds differ in their
types alone. -/
def moveThird (e : ThirdEntry (setting ρ W)) : ThirdEntry (setting ρ (counting W h)) := ⟨e.tags, e.pairIds, e.images⟩
/-- A reply to a run, carried to that world. -/
def moveReply : Reply (setting ρ W) → Reply (setting ρ (counting W h))
  | .one e => .one e | .two e => .two fun j => (⟨(e j).1.ek, (e j).1.coin⟩, (e j).2)
  | .three e l => .three (fun j => moveThird h (e j)) l | .four e => .four e
/-- Recovery data, carried to that world. -/
def moveRec (r : RecoveryData (setting ρ W)) : RecoveryData (setting ρ (counting W h)) := ⟨r.view, ⟨r.publicValues.rho, r.publicValues.sid, r.publicValues.ids, r.publicValues.img⟩, r.certifications⟩
/-- A request in a session, carried to that world. -/
def moveReq : Masked.Req ρ W → Masked.Req ρ (counting W h)
  | .offer => .offer | .commit u salt => .commit u salt | .reveal u S cms sum ctx msg => .reveal u S cms sum ctx msg
  | .sign u sd => .sign u sd | .answer u want => .answer u want
/-- A message of a run, carried back. -/
def backSent : Sent ρ (counting W h) → Sent ρ W
  | .one e => .one e | .two e => .two (⟨e.1.ek, e.1.coin⟩, e.2)
  | .three e l => .three ⟨e.tags, e.pairIds, e.images⟩ l | .four op => .four op
  | .certification vw pub s => .certification vw ⟨pub.rho, pub.sid, pub.ids, pub.img⟩ s
/-- A move, carried to that world. -/
def moveMove : Move ρ W → Move ρ (counting W h)
  | .name p => .name ⟨p.name, p.keys⟩ | .start i => .start i | .deliver m r => .deliver m (moveReply h r)
  | .recover i r => .recover i (moveRec h r) | .ack i gid => .ack i gid | .request m y => .request m (moveReq h y)
  | .requestRepair k r q => .requestRepair k (moveRec h r) q | .help m q ek => .help m q ek | .restore k r q l => .restore k (moveRec h r) q l
  | .recoverDevice k r q b => .recoverDevice k (moveRec h r) q b
/-- The reply to a move, carried back. -/
def backReply : (y : Move ρ W) → (moveMove h y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r | .requestRepair .., r | .help .., r | .restore .., r | .recoverDevice .., r => r
  | .start _, r | .deliver .., r => Option.map (backSent h) r
  | .request _ .offer, r | .request _ (.commit ..), r | .request _ (.reveal ..), r | .request _ (.sign ..), r
  | .request _ (.answer ..), r => r
/-- A forgery, carried to that world. -/
def moveOut (f : Forgery (setting ρ W)) : Forgery (setting ρ (counting W h)) := ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.first, f.second⟩
/-- The adversary in the world that counts the runs of the party h. -/
def move (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Forgery (setting ρ W))) :
    Keys ρ (counting W h) → Prog (O ⊕ Move ρ (counting W h)) (Upper ρ (counting W h) Rep) (Forgery (setting ρ (counting W h))) := fun vk =>
  moveOut h <$> (A vk).via fun
    | .inl o => call (Sum.inl o)
    | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
end Rime.Estimates.Repair.Model
