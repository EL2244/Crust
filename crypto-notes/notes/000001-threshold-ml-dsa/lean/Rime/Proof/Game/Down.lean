import Rime.Model.Game
/-! # Rime: the layers under the forgery game

below is the inner game on a face of the oracles. down makes an adversary of it from one of the forgery game, and
calls no oracle of its own. move carries an adversary to the world that counts the runs of another party. -/
open Common.Hop
noncomputable section
namespace Rime.Model
open Classical Finset Function Shared.Games Common
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}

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
def below (Φ : Face (signer ρ W)) (c : Win) : Game (Keys ρ W) (Lower ρ W Φ.Rep) (Forgery (setting ρ W)) :=
  .on Φ.ν ((raise ((Rime.game (signer ρ W) c).first ())).via Φ.text)
    (fun | .inl o, s => (·, s) <$> Φ.shown o | .inr y, s => (Rime.answer y.call s).via Φ.text)
    fun f s => (raise ((Rime.game (signer ρ W) c).last f s)).via Φ.text
/-- The win of the inner game that stands for the weak or the released win. -/
def claim (weak : Bool) : Win := if weak then .weak else .released

def seen : Rime.Message (setting ρ W) → Option (Message ρ W)
  | .one e => some (.one e) | .two e => some (.two e) | .three e l _ => some (.three e l) | .four op => some (.four op)
  | .certification vw pub s => some (.certification vw pub s) | .failed .. => none
structure Links where (next : ℕ) (offered committed revealed : ℕ × Dig → Option ℕ)
abbrev Below (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Prog ((O ⊕ Send ρ W) ⊕ Empty) (Two (Lower ρ W Rep) Nothing)
def send (y : Send ρ W) : Below ρ W Rep y.Reply := call (Sum.inl (Sum.inr y))
def fresh (m : ℕ) (s : Links) : Below ρ W Rep (Option Dig × Links) := do
  let r : Option Dig ← send (.request m s.next .offer); let s' : Links := { s with next := s.next + 1 }
  pure (r, r.elim s' fun hd => { s' with offered := update s.offered (m, hd) s.next })
def relay : (y : Move ρ W) → Links → Below ρ W Rep (y.Reply × Links)
  | .name p, s => if h : p.name.length < 256 then (fun _ => ((), s)) <$> send (.name p h) else pure ((), s)
  | .start j, s => (fun r : Option (Rime.Message (setting ρ W)) => (r.bind seen, s)) <$> send (.start j)
  | .deliver m r, s => (fun r : Option (Rime.Message (setting ρ W)) => (r.bind seen, s)) <$> send (.step m r)
  | .recover j r, s => (fun r : Bool × Bytes => (r.1, s)) <$> send (.recover j r)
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
    | some l => (fun r : Option Seed => (r, if r.isSome then { s with revealed := update s.revealed (m, hd) l } else s)) <$>
        send (.request m l (.reveal hd S cms sum ctx msg))
    | none => pure (none, s)
  | .request m (.sign hd sd), s => match s.revealed (m, hd) with
    | some l => (·, s) <$> send (.request m l (.sign hd sd))
    | none => pure (none, s)
def down (ρ : Row) (W : World ρ.n) (Rep : O → Type) : Layer (Keys ρ W) (Upper ρ W Rep) (Output ρ W)
    (Keys ρ W) (Lower ρ W Rep) (Forgery (setting ρ W)) where
  σ := Links
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩)
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩

/-- A layer that renames each call by e and passes the reply back. -/
def rename {I Q Q' α : Type} {R : Q → Type} (R' : Q' → Type) (e : Q → Q') (back : (x : Q) → R' (e x) → R x) :
    Layer I R α I R' α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first i := pure (i, ())
  host x s := .ask (.inl (e x)) fun r => .ret (back x r, s)
  last a _ := pure a
theorem Send.fair (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : C.Fair y.call := by
  cases y <;> first | assumption | trivial
theorem Send.bare (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : Wide.Bare C (.send y.call (y.fair C)) := fun _ h => by cases h
def toTyped (ρ : Row) (W : World ρ.n) : Layer (Keys ρ W) (Lower ρ W (typed (signer ρ W)).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Call.Reply (T := signer ρ W)) (Forgery (setting ρ W)) :=
  rename _ (fun | .inl z => .ora z | .inr y => y.call) fun | .inl _, r => r | .inr _, r => r
def toBytes (C : Whole.Coding (signer ρ W)) (whole : Bool) : Layer (Keys ρ W) (Lower ρ W (bytes C whole).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Whole.Ask.Reply (C := C)) (Forgery (setting ρ W)) :=
  rename _ (fun | .inl z => .hash z | .inr y => .send y.call (y.fair C)) fun | .inl _, r => r | .inr _, r => r
def toBoth (C : Whole.Coding (signer ρ W)) : Layer (Keys ρ W) (Lower ρ W (both C).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Wide.Ask.Reply Whole.Ask.Reply (ok := Wide.Bare C)) (Forgery (setting ρ W)) :=
  rename _ (fun
      | .inl (.inl p) => .x p
      | .inl (.inr y) => .send (.hash (.o y)) fun _ h => by cases h
      | .inr y => .send (.send y.call (y.fair C)) (y.bare C))
    fun | .inl (.inl _), r => r | .inl (.inr _), r => r | .inr _, r => r

/-- The world that counts the runs of the party h. -/
abbrev counting (W : World ρ.n) (h : Fin ρ.n) : World ρ.n := { W with h := h }
variable (h : Fin ρ.n)
def moveThird (e : ThirdEntry (setting ρ W)) : ThirdEntry (setting ρ (counting W h)) := ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩
def moveReply : Reply (setting ρ W) → Reply (setting ρ (counting W h))
  | .one e => .one e | .two e => .two fun j => (⟨(e j).1.ek, (e j).1.coin⟩, (e j).2)
  | .three e l => .three (fun j => moveThird h (e j)) l | .four e => .four e
def moveRec (r : RecoveryData (setting ρ W)) : RecoveryData (setting ρ (counting W h)) := ⟨r.view, ⟨r.publicValues.rho, r.publicValues.sid, r.publicValues.ids, r.publicValues.img⟩, r.certifications⟩
def moveReq : Masked.Req ρ W → Masked.Req ρ (counting W h)
  | .offer => .offer | .commit u salt => .commit u salt | .reveal u S cms sum ctx msg => .reveal u S cms sum ctx msg
  | .sign u sd => .sign u sd
def backSent : Message ρ (counting W h) → Message ρ W
  | .one e => .one e | .two e => .two (⟨e.1.ek, e.1.coin⟩, e.2)
  | .three e l => .three ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩ l | .four op => .four op
  | .certification vw pub s => .certification vw ⟨pub.rho, pub.sid, pub.ids, pub.img⟩ s
def moveMove : Move ρ W → Move ρ (counting W h)
  | .name p => .name ⟨p.name, p.keys⟩ | .start i => .start i | .deliver m r => .deliver m (moveReply h r)
  | .recover i r => .recover i (moveRec h r) | .ack i gid => .ack i gid | .request m y => .request m (moveReq h y)
def backReply : (y : Move ρ W) → (moveMove h y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r => r
  | .start _, r | .deliver .., r => Option.map (backSent h) r
  | .request _ .offer, r | .request _ (.commit ..), r | .request _ (.reveal ..), r | .request _ (.sign ..), r => r
def move (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) :
    Keys ρ (counting W h) → Prog (O ⊕ Move ρ (counting W h)) (Upper ρ (counting W h) Rep) (Output ρ (counting W h)) := fun vk =>
  (fun f => ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl o => call (Sum.inl o)
    | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
end Rime.Model
