import Refine.RimeStamped.Statement.Outer
import Rime.Mldsa87.Proof.Game.Down
import Rime.Mldsa87.Proof.HashBytes.WitSpec
import Rime.Statement.LiftTrees
/-! # The bound on forgery in the stamped form

The layer down makes of an adversary of the game of Statement/Outer an adversary of the proof's inner game. It opens a new
link for each offer, and answers Commit with the handle of a further offer, so the inner game counts two offers and two
messages for one. The right side is that of Rime/Mldsa87/Proof/HashBytes/Spec.lean for this adversary, with one more term for
zero outputs of the hash, which the inner game refuses and the code does not test. -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Model
open Classical Finset Function Shared.Games Common Common.Hop Rime.Mldsa87.Keygen Rime.Mldsa87.Encoding
open Stamped (Req)
open MaskedForm.Model (Links)
open Bound (Choice)
variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}

/-! ## The layers -/
inductive Send (ρ : Row) (W : World ρ.n)
  | name (p : Description (setting ρ W)) (short : p.name.length < 256) | start (i : Fin ρ.n) | step (m : ℕ) (r : Reply (setting ρ W))
  | recover (i : Fin ρ.n) (r : RecoveryData (setting ρ W)) | ack (i : Fin ρ.n) (gid : Dig) (rnd : Key)
  | request (m link : ℕ) (y : Req ρ W)
abbrev Send.call : Send ρ W → Call (signer ρ W)
  | name p _ => .name p | start i => .start i | step m r => .step m r | recover i r => .recover i r
  | ack i gid rnd => .away i (.ack gid rnd) | request m l y => .request m l y
abbrev Send.Reply (y : Send ρ W) : Type := y.call.Reply
abbrev Lower (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Two Rep (Send.Reply (ρ := ρ) (W := W))
abbrev Upper (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Two Rep (Move.Reply (ρ := ρ) (W := W))
/-- The inner game shows secrets where a run fails, and the tries of pieces; the layer drops them. -/
def seen : Mldsa87.Message (setting ρ W) → Option (Message ρ W)
  | .one e => some (.one e) | .two e => some (.two e) | .three e l _ => some (.three e l) | .four op => some (.four op)
  | .certification vw pub s => some (.certification vw pub s) | .failed .. => none
abbrev Below (ρ : Row) (W : World ρ.n) (Rep : O → Type) := Prog ((O ⊕ Send ρ W) ⊕ Empty) (Two (Lower ρ W Rep) Nothing)
def send (y : Send ρ W) : Below ρ W Rep y.Reply := call (Sum.inl (Sum.inr y))
def fresh (m : ℕ) (s : Links) : Below ρ W Rep (Option Dig × Links) := do
  let r : Option Dig ← send (.request m s.next .offer); let s' : Links := { s with next := s.next + 1 }
  pure (r, r.elim s' fun hd => { s' with offered := update s.offered (m, hd) s.next })
def relay : (y : Move ρ W) → Links → Below ρ W Rep (y.Reply × Links)
  | .name p, s => if h : p.name.length < 256 then (fun _ => ((), s)) <$> send (.name p h) else pure ((), s)
  | .start j, s => (fun r : Option (Mldsa87.Message (setting ρ W)) => (r.bind seen, s)) <$> send (.start j)
  | .deliver m r, s => (fun r : Option (Mldsa87.Message (setting ρ W)) => (r.bind seen, s)) <$> send (.step m r)
  | .recover j r, s => (fun r : Bool × Bytes => (r.1, s)) <$> send (.recover j r)
  | .ack j gid, s => do let rnd ← sample (unif Key); (·, s) <$> send (.ack j gid rnd)
  | .request m .offer, s => fresh m s
  | .request m (.commit u salt S), s => match s.offered (m, u) with
    | some l => do
      let r : Option (Dig × Wh ρ × Dig) ← send (.request m l (.commit u salt S))
      match r with
      | some y => do
        let o ← fresh m { s with offered := update s.offered (m, u) none, committed := update s.committed (m, u) l }
        pure (o.1.map fun u' => (y.1, y.2.1, u'), o.2)
      | none => pure (none, s)
    | none => pure (none, s)
  | .request m (.bind u cms total), s => match s.committed (m, u) with
    | some l => (fun r : Option Seed => (r, if r.isSome then
        { s with committed := update s.committed (m, u) none, revealed := update s.revealed (m, u) l } else s)) <$>
        send (.request m l (.bind u cms total))
    | none => pure (none, s)
  | .request m (.sign u sd ctr ctx M), s => match s.revealed (m, u) with
    | some l => (·, s) <$> send (.request m l (.sign u sd ctr ctx M))
    | none => pure (none, s)
  | .drop m step u, s => pure ((), match step with
    | 0 => { s with offered := update s.offered (m, u) none } | 1 => { s with committed := update s.committed (m, u) none }
    | _ => { s with revealed := update s.revealed (m, u) none })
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
theorem Send.fair (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : C.Fair y.call := by
  cases y <;> first | assumption | trivial
theorem Send.bare (C : Whole.Coding (signer ρ W)) (y : Send ρ W) : Wide.Bare C (.send y.call (y.fair C)) := fun _ h => by cases h
/-- The calls under the names of the inner game on both hashes. -/
def toBoth (C : Whole.Coding (signer ρ W)) (whole : Bool) : Layer (Keys ρ W) (Lower ρ W (both C whole).Rep) (Forgery (setting ρ W))
    (Keys ρ W) (Wide.Ask.Reply Whole.Ask.Reply (ok := Wide.Bare C)) (Forgery (setting ρ W)) :=
  MaskedForm.Model.rename _ (fun
      | .inl (.inl p) => .x p
      | .inl (.inr y) => .send (.hash (.o y)) fun _ h => by cases h
      | .inr y => .send (.send y.call (y.fair C)) (y.bare C))
    fun | .inl (.inl _), r => r | .inl (.inr _), r => r | .inr _, r => r

/-! ## The move to the world that counts the runs of the party h -/
abbrev counting (W : World ρ.n) (h : Fin ρ.n) : World ρ.n := { W with h := h }
section
variable (h : Fin ρ.n)
def moveThird (e : ThirdEntry (setting ρ W)) : ThirdEntry (setting ρ (counting W h)) := ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩
def moveReply : Reply (setting ρ W) → Reply (setting ρ (counting W h))
  | .one e => .one e | .two e => .two fun j => (⟨(e j).1.ek, (e j).1.coin⟩, (e j).2)
  | .three e l => .three (fun j => moveThird h (e j)) l | .four e => .four e
def moveRec (r : RecoveryData (setting ρ W)) : RecoveryData (setting ρ (counting W h)) :=
  ⟨r.view, ⟨r.publicValues.rho, r.publicValues.sid, r.publicValues.ids, r.publicValues.img⟩, r.certifications⟩
def moveReq : Req ρ W → Req ρ (counting W h)
  | .offer => .offer | .commit u salt S => .commit u salt S | .bind u cms total => .bind u cms total
  | .sign u sd ctr ctx M => .sign u sd ctr ctx M
def backSent : Message ρ (counting W h) → Message ρ W
  | .one e => .one e | .two e => .two (⟨e.1.ek, e.1.coin⟩, e.2)
  | .three e l => .three ⟨e.tags, e.rootId, e.pairIds, e.sessionKey, e.images⟩ l | .four op => .four op
  | .certification vw pub s => .certification vw ⟨pub.rho, pub.sid, pub.ids, pub.img⟩ s
def moveMove : Move ρ W → Move ρ (counting W h)
  | .name p => .name ⟨p.name, p.keys⟩ | .start i => .start i | .deliver m r => .deliver m (moveReply h r)
  | .recover i r => .recover i (moveRec h r) | .ack i gid => .ack i gid | .request m y => .request m (moveReq h y)
  | .drop m step u => .drop m step u
def backReply : (y : Move ρ W) → (moveMove h y).Reply → y.Reply
  | .name _, r | .recover .., r | .ack .., r | .drop .., r => r
  | .start _, r | .deliver .., r => Option.map (backSent h) r
  | .request _ .offer, r | .request _ (.commit ..), r | .request _ (.bind ..), r | .request _ (.sign ..), r => r
def move (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W)) :
    Keys ρ (counting W h) → Prog (O ⊕ Move ρ (counting W h)) (Upper ρ (counting W h) Rep) (Output ρ (counting W h)) := fun vk =>
  (fun f => ⟨moveRec h f.recoveryData, f.ctx, f.msg, f.sig⟩) <$> (A vk).via fun
    | .inl o => call (Sum.inl o)
    | .inr y => backReply h y <$> call (Sum.inr (moveMove h y))
def moveWire (w : Wire (setting ρ W)) : Wire (setting ρ (counting W h)) := ⟨w.suite, w.pre, w.vk, w.ek, w.ct, w.attempts⟩
end

/-! ## The right sides and the claims -/
/-- SHAKE256 and SHAKE128 as two random oracles, read as the stamped form reads them. -/
abbrev shakes (w : Wire (setting ρ W)) (whole : Bool) : Face (signer ρ W) := both (Joined.code w) whole
abbrev Adversary (w : Wire (setting ρ W)) (whole : Bool) := Player (shakes w whole) (Output ρ W)
variable {w : Wire (setting ρ W)} {whole : Bool}
def moved (h : Fin ρ.n) (A : Adversary w whole) : Adversary (moveWire h w) whole := move h A
/-- The adversary of the inner game. -/
def inner (A : Adversary w whole) : Wide.Both (Joined.code w) := (toBoth _ whole).run ((down ρ W _).run A)
/-- The world's counts cover those of the win, with two offers for one, and with room for a session that the coin ends. -/
def Covers (W : World ρ.n) (k : Counts) : Prop := k.qRun ≤ W.qRun ∧ k.qG ≤ W.qG ∧ 2 * k.qOff + 1 ≤ W.qOff ∧ k.qC ≤ W.qC ∧ k.qS < W.qS
/-- The term for zero outputs of the hash. -/
def zero (W : World ρ.n) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 1 (calls (setting ρ W) (signerWork ρ) N) (1 / 2 ^ 256))
section
variable {Cn : Type} [Fintype Cn] [Nonempty Cn] (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (y : Choice ρ Cn)
/-- The right side for the party h of the world, and the sum of these right sides over the honest parties. -/
def atParty (A : Adversary w whole) (v : Gains) (g : More) (N : ℕ) : ℝ := zero W v N + Joined.terms w whole U i y (inner A) v g (2 * N)
def atFewest (A : Adversary w whole) (v : Gains) (g : More) (N : ℕ) : ℝ :=
  ∑ h ∈ univ \ W.C, atParty (W := counting W h) U i y (moved h A) v g N
end
/-- Gains v and g that bound A, those of q classical calls, or those of a quantum adversary whose shadow is A. -/
def Gained {I Q α : Type} {R : Q → Type} (o : Q → Bool) (A : I → Prog Q R α) (v : Gains) (g : More) : Prop :=
  (Pos v ∧ v.Plus ∧ v.Bounds o A ∧ g.Bounds o A ∧ g.Marks o A) ∨ (∃ q, v = .counted q ∧ g = .counted q ∧ ∀ i, Law.Calls o (A i) q) ∨
    ∃ (F : _root_.Quantum.Attacker I Q R α) (q d h : ℕ), v = looks q d h ∧ g = .looks q d h ∧ A = F.shadow ∧ F.Caps o 1 q d h
/-- For adversaries with N messages and both wins, with the code's checks: the bound where the party h made at most Q_g runs,
and the bound where some honest party did. -/
def Bounded : Prop := Joined.Each fun _ W _ _ _ w whole U i y => ∀ k pair (A : Adversary w whole) v g N, Covers W k →
  Gained Sum.isLeft A v g → Sends Sum.isLeft A N → Joined.growth W whole g (2 * N) ≤ 8 * y.s ^ 2 →
    chance ⟨false, true⟩ _ k False pair A ≤ atParty U i y A v g N ∧ chance ⟨false, true⟩ _ k True pair A ≤ atFewest U i y A v g N
/-- The layers L run the adversary once and answer its calls by a host that is pointwise on calls of the hashes. They make of a
quantum adversary the one whose tree is its tree under that host, with the same registers, counts and codes of answers. -/
def Lifted {Φ : Face (signer ρ W)} {I Q α : Type} {R : Q → Type} (o : Q → Bool) (e : Φ.O → Q) (back : (z : Φ.O) → R (e z) → Φ.Rep z)
    (L : Player Φ (Output ρ W) → I → Prog Q R α) : Prop :=
  ∃ (σ : Type) (inp : I → Keys ρ W) (s₀ : σ) (host : (x : Φ.O ⊕ Move ρ W) → σ → Prog Q R (Replies Φ x × σ))
    (fin : Output ρ W → σ → Prog Q R α), (∀ A i, L A i = (A (inp i)).serve host s₀ >>= fun r => fin r.1 r.2) ∧
  Law.Pointwise Sum.isLeft o 1 host ∧
  ∀ (F : _root_.Quantum.Attacker (Keys ρ W) (Φ.O ⊕ Move ρ W) (Replies Φ) (Output ρ W)) q d h, F.Caps Sum.isLeft 1 q d h →
    let F' : _root_.Quantum.Attacker I Q R α := ⟨F.S, F.start, fun i => Rime.Model.Hosted.tree host fin (F.tree (inp i)) s₀⟩
    F'.shadow = L F.shadow ∧ F'.Caps o 1 q d h ∧ ∀ enc enc', (∀ z r, enc' (e z) r = enc (.inl z) (back z r)) →
      F.Usual Sum.isLeft enc q d h → F'.Usual o enc' q d h
/-- The layers down to the inner game, and the move to the party h, meet Lifted. The first send two messages at most for one,
and the move sends one. -/
def Lifts : Prop := ∀ (ρ : Row) (W : World ρ.n) (w : Wire (setting ρ W)) whole,
  Lifted (Φ := shakes w whole) (Wide.hashes (Joined.code w))
    (fun | .inl p => .x p | .inr y => .send (.hash (.o y)) fun _ h => by cases h) (fun | .inl _, r => r | .inr _, r => r) inner ∧
  (∀ h, Lifted (Φ := shakes w whole) Sum.isLeft .inl (fun _ r => r) (moved h)) ∧ ∀ (A : Adversary w whole) N, Sends Sum.isLeft A N →
    Sends (Wide.hashes (Joined.code w)) (inner A) (2 * N) ∧ ∀ h, Sends Sum.isLeft (moved h A) N
/-- The solvers made of the inner adversary have advantages of at most 2^-102, 2^-80, 2^-250, 2^-210 and 2^-155, as in Joined.Small,
whose file sets them beside the estimated prices. -/
def Hard {e : Num.Sheet} {W : World e.row.n} {w : Wire (setting e.row W)} {whole : Bool} {Cn : Type} [Fintype Cn] [Nonempty Cn]
    (U : PieceSet (setting e.row W)) (i : Fin e.row.n) (O : Opener e.row Cn) (v : Lemmas.OneRound.Tok.Widths e.row) (A : Adversary w whole) : Prop :=
  Joined.Hard w whole U i (Bound.chosen e.high O v) (inner A) (1 / 2 ^ 102) (1 / 2 ^ 80) (1 / 2 ^ 250) (1 / 2 ^ 210) (1 / 2 ^ 155)
/-- At each of the nine rows, under Wired and Fit, if Hard holds for an opener that is Close and for some widths, the rate of the key check is at
least 1/2, q ≤ 2^119, d q ≤ 2^149 for the depth d, at most 2^89 calls are classical, N ≤ 2^92, Q_run ≤ 2^24, Q_off < 2^91,
Q_c ≤ 2^68 and Q_s < 2^64, then both wins are at most 2^-62 where the party h made one run at most, and at most 2^-59 where
some honest party did and Hard holds with each honest party in the place of h. The opener and the widths are free, and the only known case is an idle adversary. -/
def Small : Prop := ∀ e, Num.Listed e → ∀ (W : World e.row.n) (w : Wire (setting e.row W)) whole U i (Cn : Type) [Fintype Cn] [Nonempty Cn]
  (O : Opener e.row Cn) v k pair (F : _root_.Quantum.Attacker _ _ (Replies (shakes w whole)) (Output e.row W)) q d h N,
  Whole.Wired w 10 "rime/stamped-87/" → Bound.Fit U i → Bound.Capped W → Covers W k → Bound.Close O →
  1 / 2 ≤ Box.passRate (setting e.row W) → Bound.Inside (2 * q) d (2 * h) (2 * N) → F.Caps Sum.isLeft 1 q d h → Sends Sum.isLeft F.shadow N →
    (Hard U i O v F.shadow → chance ⟨false, true⟩ _ k False pair F.shadow ≤ 1 / 2 ^ 62) ∧
    ((∀ j ∉ W.C, Hard (W := counting W j) U i O v (moved j F.shadow)) → chance ⟨false, true⟩ _ k True pair F.shadow ≤ 1 / 2 ^ 59)
def Claims : Prop := Bounded ∧ Lifts ∧ Small
end Rime.Mldsa87.StampedTie.Model
