import Graupel.Turns.Crew.Statement.Outer
/-! # Graupel by turns: the reduction to Graupel

The layer toGraupel runs an adversary against the scheme by turns as an adversary against Graupel at threshold f + 1. It
passes each step of a member on to the same party of Graupel's game, with the crew as the signers. It holds no share and
no key of an honest pair. It does four things of its own.

* It draws the gate values and approval values of honest pairs from private oracles, and answers the oracle for masks. A
  session is open once each of these values toward its member has been sent. A masked opener of a session that is not yet
  open is a uniform string. Once the session is open, the layer removes Graupel's own mask from the opener and answers
  the oracle so that the string opens to it.
* A list of openers for a session that is not open goes on as an empty list, so Graupel's party drops the batch.
* Graupel's views do not hold the signer set, so the pads toward corrupt parties differ. The layer follows each party on a
  copy of its state with no secret. It runs each step on this copy twice, on Graupel's view and on the view by turns, and
  adds the difference of the two messages.
* For each μ it sends only the first message that it has seen. If it has seen another message with the μ of the forgery,
  it moves the forgery to a message that Graupel's parties never saw.

A step makes under 2 ^ 15 calls of oracles and sends one message or none. The layer runs the evaluator twice on each
block as it is written, and lists all that its copies hash. -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α : Type}

/-! ## Values of honest pairs, and sessions -/
/-- A gate value or an approval value of an honest pair. -/
inductive Piece | gate (lo hi : Party) (view : Digest) (towards : Party) | approval (x : Approval)
/-- The private oracles: the pieces, the masks at all points but the true keys of an honest member's open session, and one string for each session and attempt. -/
inductive Private | piece (c : Piece) | base (q : Mask) | own (x : Session) (a : Attempt)
abbrev Private.Ans : Private → Type | piece _ => Key | base _ | own .. => Opener
def Private.dist : (z : Private) → PMF z.Ans | piece _ => unif Key | base _ | own .. => unif Opener
/-- The pieces that honest parties send toward the member of a session. -/
def needs (handle : Digest) (x : Session) : Set Piece := let i := x.party
  {c | ∃ j ∉ C, j ∈ x.crew.erase i ∧ c = .gate (min i j) (max i j) x.view i ∨
    j ∈ x.signers \ x.crew ∧ c = .approval ⟨⟨min i j, max i j, handle, i⟩, x.rid, x.signers, x.μ⟩}
/-- What the layer keeps beside the log and the copies. For each run it keeps the signer set and the view by turns. sent
lists the pieces that were sent. A string is touched once it was read, and flipped if it was sent as a masked opener.
below holds Graupel's first online messages, by party and view by turns. seen lists each μ with its message. -/
structure Side (E : Evaluator) where
  (signers : Party → ℕ → Finset Party) (view : Party → ℕ → Digest) (sent : List Piece)
  (touched flipped : List (Session × Attempt)) (below : Party → Digest → Digest × ByAttempt Opener × ByParty Key)
  (seen : List (Bytes × Bytes)) (hashed : List (HashInput E))
def Side.start : Side E := ⟨fun _ _ => ∅, fun _ _ => 0, [], [], [], fun _ _ => (0, fun _ => none, fun _ => none), [], []⟩
/-- Each piece toward the member of the session has been sent. -/
def Side.Open (u : Side E) (handle : Digest) (x : Session) : Prop := ∀ c ∈ needs C handle x, c ∈ u.sent
/-- The first message seen with the value μ, or msg if there is none. -/
def Side.first (u : Side E) (μ msg : Bytes) : Bytes := ((u.seen.find? (·.1 = μ)).map (·.2)).getD msg

/-! ## Copies with no secret -/
def blank (k : Kept E) : Kept E := ⟨0, k.block, 0, 0⟩
/-- The state of run r with no secret, and with the public values that the message y shows. -/
def settle (s : State E) (r : ℕ) (y : Graupel.Output) : State E := match s.run r, y with
  | .coinCommitted t _ tid .., .coinCommitment c => s.put r (.coinCommitted t 0 tid 0 c)
  | .coinOpened t _ tid _ L, .coinOpener o => s.put r (.coinOpened t 0 tid o L)
  | .bound rid, .commitments _ x => match s.batch rid with
    | some (.committed t kept) => s.store rid (.committed t fun a => (kept a).map fun k => (blank k.1, ((x a).map (·.1)).getD 0))
    | _ => s
  | .told t rid view live, _ => s.put r (.told t rid view fun a => (live a).map fun k => (blank k.1, k.2))
  | _, _ => s
/-- The state after a failed test. -/
def halt (s : State E) (r : ℕ) : State E := match s.run r with
  | .bound rid | .opened _ rid .. | .told _ rid .. => (s.put r .idle).store rid .dropped
  | _ => s.put r .idle
/-- The state with the view v in run r, if v is given, and with the party's own openers from the list x. -/
def dressed (s : State E) (r : ℕ) (v : Option Digest) (x : Graupel.Input) : State E := match s.run r, x with
  | .opened t rid view μ b kept, .openers o => s.put r (.opened t rid (v.getD view) μ b fun a =>
      (kept a).map fun k => { k with opener := (o a s.secrets.id).getD 0 })
  | .told t rid view live, _ => s.put r (.told t rid (v.getD view) live)
  | _, _ => s
def viewOf : Run E → Digest | .told _ _ view _ => view | _ => 0
/-- The message y, plus the difference of the copy's messages on the two views. -/
def mend : (y turns graupel : Graupel.Output) → Graupel.Output
  | .valueShares y, .valueShares a, .valueShares b => .valueShares fun k => (y k).map (· + (a k).getD 0 - (b k).getD 0)
  | .responseShares y, .responseShares a, .responseShares b =>
      .responseShares fun k => (y k).map (· + (a k).getD 0 - (b k).getD 0)
  | y, _, _ => y
/-- The value 0 of each kind. -/
def zero : (x : PrfInput) → x.Ans
  | .pad _ _ m _ => (0 : m.Pad) | .gate .. => (0 : Key)
  | .coins _ _ .coinOpener _ | .coins _ _ .wOpener _ | .coins _ _ .unlock _ | .coins _ _ .wideNoise _ | .coins _ _ .responseNoise _
  | .coins _ _ .narrowNoise _ | .coins _ _ .valueNoise _ | .coins _ _ .lockNoise _ => fun _ => 0

/-! ## The layer -/
/-- Programs that make moves in Graupel's game and read the private oracles. -/
abbrev Below (α : Type) := Prog (Move (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) ⊕ Private) (Two Move.Reply Private.Ans) α
variable {F Z}
def ask (z : Graupel.Oracle) : Below F Z z.Ans := call (Sum.inl (Move.oracle z))
def read (z : Private) : Below F Z z.Ans := call (Sum.inr z)
/-- One step of party i in Graupel's game. -/
def pass (i : Party) (r : ℕ) (x : Command Graupel.types ⊕ Graupel.Input) : Below F Z Graupel.Output :=
  (fun y => (y.map (·.1)).getD .refused) <$> call (R := Two Move.Reply Private.Ans) (Sum.inl (Move.step i r x))
/-- Runs code on gate values and approval values, which come from a corrupt party's key or from the pieces. -/
def valued (p : Secrets) (c : Code E α) : Below F Z α := c.via (routed F C (fun | .inl z => ask z | .inr q => read (.base q))
  (fun | (_, .gate lo hi view towards) => read (.piece (.gate lo hi view towards)) | (_, x) => pure (zero x))
  (fun x => read (.piece (.approval x))) p)
/-- Runs Graupel's code on a copy: values under keys of honest parties are 0, and the inputs of the hash are listed. -/
def copied (p : Secrets) (c : Graupel.Code E α) (l : List (HashInput E)) : Below F Z (α × List (HashInput E)) :=
  c.serve (listing F.toPrimitives C ask (fun c => pure (zero c.2)) p) l
/-- The opener of attempt a in session x, from Graupel's messages. -/
def unmasked (p : Secrets) (u : Side E) (x : Session) (a : Attempt) : Below F Z Opener :=
  let y := u.below x.party x.view
  let κ := xorAll fun j => if j ∉ x.crew.erase x.party then none else if j ∉ C then (u.below j x.view).2.2 x.party else
    some (F.prf (p.keys j) (.gate (min x.party j) (max x.party j) y.1 x.party))
  xor ((y.2.1 a).getD 0) <$> ask (.gate y.1 x.party κ a)
/-- The answers to the adversary's calls of oracles. -/
def answer : (z : Oracle) → (Party → State E) → Side E → Below F Z (z.Ans × Side E)
  | .inl z, _, u => (·, u) <$> ask z
  | .inr q, copy, u => let x := q.session; let p := (copy x.party).secrets
    if x.party ∉ C ∧ u.Open C p.handle x then valued C p (maskKeys p x) >>= fun keys => if keys = q.keys then do
        let y ← read (.own x q.attempt)
        let o ← if (x, q.attempt) ∈ u.flipped then unmasked C p u x q.attempt else pure 0
        pure (xor y o, { u with touched := (x, q.attempt) :: u.touched })
      else (·, u) <$> read (.base q)
    else (·, u) <$> read (.base q)
/-- The steps, on the copy s. -/
def act (r : ℕ) : Input → State E → Side E → Below F Z ((Output × State E) × Side E)
  | .opening S rid I msg, s, u => match s.run r, s.batch rid with
    | .idle, some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
        let p := s.secrets; let i := p.id; let A := t.signers
        let μ ← digest (fun y => ask (.H y)) p.table.pk msg
        let y ← pass i r (.inl (.sign ⟨⟨p.table.pk, committee (Z.f + 1) Z.N⟩, A, u.first μ msg, .inr (rid, I)⟩))
        let h : HashInput E := .request view I μ; let h' : HashInput E := .request view I (code S ++ μ)
        let session : Session := ⟨F.hash h', i, rid, A, S, μ⟩
        let others ← valued C p (among (A.erase i) fun j => gateValue p session.view j j)
        let u := { u with
          below := update u.below i (update (u.below i) session.view
            (match y with | .openers v masked gates => (v, masked, gates) | _ => (0, fun _ => none, fun _ => none)))
          sent := ((A.erase i \ C).toList.map fun j => .gate (min i j) (max i j) session.view j) ++ u.sent
          signers := update u.signers i (update (u.signers i) r S), view := update u.view i (update (u.view i) r session.view)
          seen := u.seen ++ [(μ, msg)], hashed := h :: h' :: u.hashed }
        let masked ← each 56 fun a => if a ∉ I then pure none else do
          let y ← read (.own session a)
          (fun o => some (xor o y)) <$> if (session, a) ∈ u.touched then unmasked C p u session a else pure 0
        let new := I.toList.map (session, ·)
        pure ((.openers session.view A masked others,
          (s.put r (.opened t rid (F.hash h) μ x fun a => if a ∈ I then kept a else none)).store rid
            (.ready t view x fun a => if a ∈ I then none else kept a)),
          { u with touched := new ++ u.touched, flipped := new.filter (· ∉ u.touched) ++ u.flipped })
      else pure ((.other .refused, s), u)
    | _, _ => pure ((.other .refused, s), u)
  | .approval S rid D msg, s, u => if Z.Approves s.secrets.id S D then do
      let p := s.secrets; let i := p.id
      let μ ← digest (fun y => ask (.H y)) p.table.pk msg
      let v ← valued C p (among D fun j => approvalValue p rid S μ j j)
      pure ((.approvals v, s), { u with
        sent := ((D \ C).toList.map fun j => .approval ⟨⟨min i j, max i j, p.handle, j⟩, rid, S, μ⟩) ++ u.sent
        seen := u.seen ++ [(μ, msg)] })
    else pure ((.other .refused, s), u)
  | .other x, s, u => do
      let p := s.secrets; let i := p.id
      let x : Graupel.Input := match s.run r, x with
        | .opened t rid _ μ .., .openers o =>
          if u.Open C p.handle ⟨u.view i r, i, rid, t.signers, u.signers i r, μ⟩ then .openers o else .openers fun _ _ => none
        | _, x => x
      match ← pass i r (match x with | .start t => .inl (.other (.inl t)) | x => .inr x) with
      | .refused => pure ((.other .refused, s), u)
      | .dropped => pure ((.other .dropped, halt s r), u)
      | y => do
        let (a, l) ← copied C p (Graupel.step (dressed s r (some (u.view i r)) x) r x) u.hashed
        let (b, l) ← copied C p (Graupel.step (dressed s r none x) r x) l
        pure ((.other (mend y a.1 b.1), settle b.2 r y),
          { u with view := update u.view i (update (u.view i) r (viewOf (a.2.run r))), hashed := l })
variable (F Z)
/-- The layer, with any last step. It gets Graupel's table and corrupt states, which are those of the scheme by turns. -/
def wrapping {β : Type} (last : α → Table → Side E → Below F Z β) :
    Layer (Given E) (Moves F Z) α (Given E) (Graupel.Moves F.toPrimitives (Z.f + 1) Z.N) β where
  σ := Config (scheme F Z) × Side E
  Z := Private
  V := Private.Ans
  ν := Private.dist
  first y := pure (y, ⟨⟨y.1, C.toList.map .corrupt⟩, fun i => ⟨⟨i, Z.f + 1, Z.N, y.1,
    F.hash (.sharing y.1.toPublished (Z.f + 1) Z.N), 0, fun j => ((y.2 j).map (·.secrets.keys i)).getD 0⟩,
    fun _ => .idle, fun _ => none⟩, ()⟩, .start)
  host := hosting F Z (answer C) fun r x s _ => act C r x s
  last a g := last a g.1.log.pub g.2
/-- The forger against Graupel. It outputs the signature on a message with the same μ that is not the first one seen, if
there is one. -/
def toGraupel := wrapping F Z C fun (f : Forgery types) table u =>
  (fun μ => let other := (u.seen.find? fun e => e.1 = μ ∧ e.2 ≠ u.first μ f.msg).map (·.2)
    (⟨⟨f.origin.key, committee (Z.f + 1) Z.N⟩, if f.msg = u.first μ f.msg then other.getD f.msg else f.msg, f.sig⟩ :
      Forgery Graupel.types)) <$> digest (fun y => ask (.H y)) table.pk f.msg
/-- Graupel's game with random functions in place of the PRF under keys that no corrupt party holds. It returns the
caller's output. -/
def random (β : Type) : Layer (Given E) (Graupel.Moves F.toPrimitives (Z.f + 1) Z.N) β Unit Nothing β :=
  let ora (z : Graupel.Oracle) : Prog (Empty ⊕ Cell) (Two Nothing Cell.Ans) z.Ans := call (Sum.inr (Sum.inl z))
  { σ := Config (Graupel.scheme F.toPrimitives (Z.f + 1) Z.N) × List (HashInput E), Z := Cell, V := Cell.Ans, ν := Cell.dist
    first _ := (fun y => (y.1, y.2, [])) <$> Graupel.opening F.toPrimitives (Z.f + 1) Z.N C ora
    host := Graupel.hosting F.toPrimitives (Z.f + 1) Z.N ora (listing F.toPrimitives C ora fun c => call (Sum.inr (Sum.inr c)))
    last a _ := pure a }
/-- The chance that the layer's list holds a collision of the hash, in that game. The search tests all pairs as it is
written, and sorting by the hash finds such a pair as well. -/
def advCollision (A : Adversary F Z α) : ℝ := collision F.toPrimitives ((random F Z C _).run ((wrapping F Z C fun _ _ u =>
  pure ((u.hashed ×ˢ u.hashed).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)).run A) ())
end Graupel.Turns.Crew
