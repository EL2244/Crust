import Rime.OpenForm.Model.Game
import Rime.Proof.Claims
/-! # The bound on forgery in the open form

The layer down makes of an adversary of the game of Rime/OpenForm/Model/Game.lean an adversary of the proof's inner game. It opens a new
link for each offer, and answers Commit with the handle of a further offer, so the inner game counts two offers and two
messages for one. The right side is that of Rime/Proof/ExpandA/Spec.lean for this adversary, with one more term for zero
outputs of the hash, which the inner game refuses and the code does not test. -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Common Common.Hop Rime.Bound Rime.Keygen Rime.Encoding
open Rime.Open (setting signer Req Digests Index)
open Model (Face both Links)
variable {ℓ : Line} {W : World ℓ.n} {O : Type} {Rep : O → Type}

/-! ## The layers -/
inductive Send (ℓ : Line) (W : World ℓ.n)
  | name (p : Description (setting ℓ W)) (short : p.name.length < 256) | start (i : Fin ℓ.n) | step (m : ℕ) (r : Reply (setting ℓ W))
  | recover (i : Fin ℓ.n) (r : RecoveryData (setting ℓ W)) | ack (i : Fin ℓ.n) (gid : Dig) (rnd : Key) | request (m link : ℕ) (y : Req ℓ W)
abbrev Send.call : Send ℓ W → Call (signer ℓ W)
  | name p _ => .name p | start i => .start i | step m r => .step m r | recover i r => .recover i r
  | ack i gid rnd => .away i (.ack gid rnd) | request m l y => .request m l y
abbrev Send.Reply (y : Send ℓ W) : Type := y.call.Reply
abbrev Lower (ℓ : Line) (W : World ℓ.n) (Rep : O → Type) := Two Rep (Send.Reply (ℓ := ℓ) (W := W))
abbrev Upper (ℓ : Line) (W : World ℓ.n) (Rep : O → Type) := Two Rep (Move.Reply (ℓ := ℓ) (W := W))
abbrev Below (ℓ : Line) (W : World ℓ.n) (Rep : O → Type) := Prog ((O ⊕ Send ℓ W) ⊕ Empty) (Two (Lower ℓ W Rep) Nothing)
def send (y : Send ℓ W) : Below ℓ W Rep y.Reply := call (Sum.inl (Sum.inr y))
/-- The inner game shows secrets where a run fails; the layer drops them. -/
def seen : Message (setting ℓ W) → Option (Message (setting ℓ W)) | .failed .. => none | y => some y
def fresh (m : ℕ) (s : Links) : Below ℓ W Rep (Option Dig × Links) := do
  let r : Option Dig ← send (.request m s.next .offer); let s' : Links := { s with next := s.next + 1 }
  pure (r, r.elim s' fun u => { s' with offered := update s.offered (m, u) s.next })
def relay : (y : Move ℓ W) → Links → Below ℓ W Rep (y.Reply × Links)
  | .name p, s => if h : p.name.length < 256 then (fun _ => ((), s)) <$> send (.name p h) else pure ((), s)
  | .start j, s => (fun r : Option (Message (setting ℓ W)) => (r.bind seen, s)) <$> send (.start j)
  | .deliver m r, s => (fun r : Option (Message (setting ℓ W)) => (r.bind seen, s)) <$> send (.step m r)
  | .recover j r, s => (fun r : Bool × Bytes => (r.1, s)) <$> send (.recover j r)
  | .ack j gid, s => do let rnd ← sample (unif Key); (·, s) <$> send (.ack j gid rnd)
  | .request m .offer, s => fresh m s
  | .request m (.commit u salt S), s => match s.offered (m, u) with
    | some l => do
      let r : Option (Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ × Dig) ← send (.request m l (.commit u salt S))
      match r with
      | some y => do
        let o ← fresh m { s with offered := update s.offered (m, u) none, committed := update s.committed (m, u) l }
        pure (o.1.map fun u' => (y.1, y.2.1, y.2.2.1, u'), o.2)
      | none => pure (none, s)
    | none => pure (none, s)
  | .request m (.reveal u pick cms padded ctx M), s => match s.committed (m, u) with
    | some l => (fun r : Option (Seed × List Seed × W.identity.Sig) => (r, if r.isSome then
        { s with committed := update s.committed (m, u) none, revealed := update s.revealed (m, u) l } else s)) <$>
        send (.request m l (.reveal u pick cms padded ctx M))
    | none => pure (none, s)
  | .request m (.sign u sd sig), s => match s.revealed (m, u) with
    | some l => (·, s) <$> send (.request m l (.sign u sd sig))
    | none => pure (none, s)
  | .drop m step u, s => pure ((), match step with
    | 0 => { s with offered := update s.offered (m, u) none } | 1 => { s with committed := update s.committed (m, u) none }
    | _ => { s with revealed := update s.revealed (m, u) none })
def down (ℓ : Line) (W : World ℓ.n) (Rep : O → Type) : Layer (Keys ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W))
    (Keys ℓ W) (Lower ℓ W Rep) (Forgery (setting ℓ W)) where
  σ := Links
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ⟨0, fun _ => none, fun _ => none, fun _ => none⟩)
  host
    | .inl o, s => .ask (.inl (.inl o)) fun r => .ret (r, s)
    | .inr y, s => relay y s
  last f _ := pure f
theorem Send.fair (C : Whole.Coding (signer ℓ W)) (y : Send ℓ W) : C.Fair y.call := by
  cases y <;> first | assumption | trivial
theorem Send.bare (C : Whole.Coding (signer ℓ W)) (y : Send ℓ W) : Wide.Bare C (.send y.call (y.fair C)) := fun _ h => by cases h
/-- The calls under the names of the inner game on both hashes. -/
def toBoth (C : Whole.Coding (signer ℓ W)) : Layer (Keys ℓ W) (Lower ℓ W (both C).Rep) (Forgery (setting ℓ W))
    (Keys ℓ W) (Wide.Ask.Reply Whole.Ask.Reply (ok := Wide.Bare C)) (Forgery (setting ℓ W)) :=
  Model.rename _ (fun
      | .inl (.inl p) => .x p
      | .inl (.inr y) => .send (.hash (.o y)) fun _ h => by cases h
      | .inr y => .send (.send y.call (y.fair C)) (y.bare C))
    fun | .inl (.inl _), r => r | .inl (.inr _), r => r | .inr _, r => r

/-! ## The move to the world that counts the runs of the party h -/
abbrev counting (W : World ℓ.n) (h : Fin ℓ.n) : World ℓ.n := { W with h := h }
section
variable (h : Fin ℓ.n)
def moveReply : Reply (setting ℓ W) → Reply (setting ℓ (counting W h))
  | .one e => .one e | .two e => .two fun j => (⟨(e j).1.ek, (e j).1.coin⟩, (e j).2)
  | .three e l => .three (fun j => ⟨(e j).tags, (e j).rootId, (e j).pairIds, (e j).sessionKey, (e j).images⟩) l | .four e => .four e
def moveRec (r : RecoveryData (setting ℓ W)) : RecoveryData (setting ℓ (counting W h)) :=
  ⟨r.view, ⟨r.publicValues.rho, r.publicValues.sid, r.publicValues.ids, r.publicValues.img⟩, r.certifications⟩
def moveReq : Req ℓ W → Req ℓ (counting W h)
  | .offer => .offer | .commit u salt S => .commit u salt S | .reveal u pick cms padded ctx M => .reveal u pick cms padded ctx M
  | .sign u sd sig => .sign u sd sig
def backSent : Message (setting ℓ (counting W h)) → Message (setting ℓ W)
  | .one e => .one e | .two e => .two (⟨e.1.ek, e.1.coin⟩, e.2)
  | .three e l n => .three ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩ l n | .four op => .four op
  | .certification vw pub s => .certification vw ⟨pub.rho, pub.sid, pub.ids, pub.img⟩ s | .failed a b c => .failed a b c
def moveMove : Move ℓ W → Move ℓ (counting W h)
  | .name p => .name ⟨p.name, p.keys⟩ | .start i => .start i | .deliver m r => .deliver m (moveReply h r)
  | .recover i r => .recover i (moveRec h r) | .ack i gid => .ack i gid | .request m y => .request m (moveReq h y)
  | .drop m step u => .drop m step u
def backReply : (y : Move ℓ W) → (moveMove h y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r | .drop .., r => r
  | .start _, r | .deliver .., r => Option.map (backSent h) r
  | .request _ .offer, r | .request _ (.commit ..), r | .request _ (.reveal ..), r | .request _ (.sign ..), r => r
def move (A : Keys ℓ W → Prog (O ⊕ Move ℓ W) (Upper ℓ W Rep) (Forgery (setting ℓ W))) : Keys ℓ (counting W h) →
    Prog (O ⊕ Move ℓ (counting W h)) (Upper ℓ (counting W h) Rep) (Forgery (setting ℓ (counting W h))) := fun vk =>
  (fun f => ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.first, f.second⟩) <$> (A vk).via fun
    | .inl o => call (Sum.inl o)
    | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
def moveWire (w : Wire (setting ℓ W)) : Wire (setting ℓ (counting W h)) := ⟨w.suite, w.pre, w.vk, w.ek, w.ct, w.attempts⟩
end

/-! ## The right sides and the claims -/
/-- SHAKE256 and SHAKE128 as two random oracles, read as the open form reads them. -/
abbrev shakes (w : Wire (setting ℓ W)) : Face (signer ℓ W) := both (Whole.codeOpen w)
abbrev Adversary (w : Wire (setting ℓ W)) := Player (shakes w) (Forgery (setting ℓ W))
def moved {w : Wire (setting ℓ W)} (h : Fin ℓ.n) (A : Adversary w) : Adversary (moveWire h w) := move h A
/-- The world's counts cover those of the win, with two offers for one. -/
def Covers (W : World ℓ.n) (k : Model.Counts) : Prop := k.qRun ≤ W.qRun ∧ k.qG ≤ W.qG ∧ 2 * k.qOff + 1 ≤ W.qOff ∧ k.qC ≤ W.qC ∧ k.qS ≤ W.qS
def zero (W : World ℓ.n) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 1 (calls (setting ℓ W) (Sess.work ℓ) N) (1 / 2 ^ 256))
section
variable (U : PieceSet (setting ℓ W)) (i : Fin ℓ.n) (y : Choice) (c : Win) {w : Wire (setting ℓ W)}
/-- The right side for the party h of the world: zero outputs, streams of SHAKE128 that run out, the terms of key generation,
sessions and the ideal box, and inputs of FIPS 204's hash that begin like Rime's prefixes. -/
def atParty (A : Adversary w) (v : Gains) (N : ℕ) : ℝ :=
  let B := (Wide.toWide (Whole.codeOpen w)).run ((toBoth (Whole.codeOpen w)).run ((down ℓ W _).run A))
  let n := calls (setting ℓ W) (Sess.work ℓ) (2 * N)
  zero W v N + Wide.hidden v (30 * n) (Wide.whole _ (Sess.work ℓ) U i (opened U y) c B v (2 * N) +
    Whole.heading ((Wide.toMat _).run B) (v.under (· + 1) 0) (2 * n))
/-- The sum of these right sides over the honest parties. -/
def atFewest (A : Adversary w) (v : Gains) (N : ℕ) : ℝ := ∑ h ∈ univ \ W.C, atParty (W := counting W h) U i y c (moved h A) v N
end
/-- For adversaries with N messages and gains that P relates: the bound where the party h made at most Q_g runs, and the bound
where some honest party did. -/
def Each (P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop) : Prop :=
  EachOpen fun _ W U i y => ∀ (k : Model.Counts) c (v : Gains) N, Covers W k → ∀ w, Whole.Wired w "rime/open-65/" →
    ∀ A : Adversary w, P Sum.isLeft A v → Sends Sum.isLeft A N →
      chance (shakes w) k False c A ≤ atParty U i y c A v N ∧ chance (shakes w) k True c A ≤ atFewest U i y c A v N
def Bound : Prop := Each fun o A v => Pos v ∧ v.Bounds o A
def Counted : Prop := Each fun o A v => ∃ q, v = Gains.counted q ∧ ∀ i, Law.Calls o (A i) q
def Quantum : Prop := Each fun {I Q α R} o A v =>
  ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = Gains.quantum q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- The layers L run the adversary once and answer its calls by a host that is pointwise on calls of the hashes. They make of a
quantum adversary the one whose tree is its tree under that host, with the same registers, counts and codes of answers. -/
def Lifted {Φ : Face (signer ℓ W)} {I Q α : Type} {R : Q → Type} (o : Q → Bool) (e : Φ.O → Q) (back : (z : Φ.O) → R (e z) → Φ.Rep z)
    (L : Player Φ (Forgery (setting ℓ W)) → I → Prog Q R α) : Prop :=
  ∃ (σ : Type) (inp : I → Keys ℓ W) (s₀ : σ) (host : (x : Φ.O ⊕ Move ℓ W) → σ → Prog Q R (Replies Φ x × σ))
    (fin : Forgery (setting ℓ W) → σ → Prog Q R α), (∀ A i, L A i = (A (inp i)).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft o 1 host ∧
  ∀ (F : _root_.Quantum.Attacker (Keys ℓ W) (Φ.O ⊕ Move ℓ W) (Replies Φ) (Forgery (setting ℓ W))) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : _root_.Quantum.Attacker I Q R α := ⟨F.S, F.start, fun i => Model.Hosted.tree host fin (F.tree (inp i)) s₀⟩
    F'.shadow = L F.shadow ∧ F'.Caps o 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (e z) r = enc (.inl z) (back z r)) →
      F.Usual Sum.isLeft enc q d h → F'.Usual o enc' q d h
/-- The layers down to the inner game, and the move to the party h, meet Lifted. The first send two messages at most for one,
and the move sends one. -/
def Lifts : Prop := ∀ (ℓ : Line) (W : World ℓ.n) (w : Wire (setting ℓ W)),
  Lifted (Φ := shakes w) (Wide.Ask.isOra Whole.Ask.isOra)
    (fun | .inl p => .x p | .inr y => .send (.hash (.o y)) fun _ h => by cases h) (fun | .inl _, r => r | .inr _, r => r)
    (fun A => (toBoth _).run ((down ℓ W _).run A)) ∧ (∀ h, Lifted (Φ := shakes w) Sum.isLeft .inl (fun _ r => r) (moved h)) ∧
  ∀ (A : Adversary w) N, Sends Sum.isLeft A N →
    Sends (Wide.Ask.isOra Whole.Ask.isOra) ((toBoth _).run ((down ℓ W _).run A)) (2 * N) ∧ ∀ h, Sends Sum.isLeft (moved h A) N
def Claims : Prop := Bound ∧ Counted ∧ Quantum ∧ Lifts
end Rime.Tie.OpenTie.Outer
