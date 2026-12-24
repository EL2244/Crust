import RimeCapped.Statement.Laws
/-! # The forgery game at one honest party

All T parties sign, and the win is read at one honest party i. The adversary is the network, each coordinator and all other parties.
It can run honest ones by their code, since it draws their pieces itself.

*The key is ideal.* It has the properties that Lemma 1 of Rime's proof gives to a key generation: the matrix is uniform, the sum of the other
images is fixed before the image of i shows, the piece of i is read by this image and by signing alone, and F under the key of i is a random
function. The adversary sees the samples of all key checks, and names the group's identifier at any time after the images.

*The hashes are random oracles with typed inputs and answers,* one for each label, beside the hash H of FIPS 204. An answer holds the values
that a party reads from its stream. A host can turn byte streams into these answers by drawing the bytes given the values. What failed draws, refused bytes and failed key
checks show is independent of all kept values, so an adversary can draw it itself. Neither step is a claim here. Calls are classical. Fresh bytes are uniform and unseen, no state is copied, and each step runs whole.

*Requests are typed values,* and messages are the formatted strings M' of FIPS 204. Three rules are looser than in the specification, which
only helps the adversary. A request names a state by its number. Respond takes one attempt at a time, with no cap of four for a state,
and sends z whether or not it fits into 19 bits. The counts are the true ones of Statement/Row. -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Common Row
variable {ρ : Row}

/-! ## Oracles -/
/-- The inputs of the hash with labels. The use of a draw is 0 for a nonce, 1 for a refinement and 2 for the test. -/
inductive Cell (ρ : Row)
  | token (gid : Dig) (l : Fin ρ.T) (fresh : Seed) | seeds (tk : Dig) | low (gid : Dig) (l : Fin ρ.T) (sd : Seed)
  | high (gid : Dig) (l : Fin ρ.T) (sd : Seed) | view (gid : Dig) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index)
  | order (vw : Dig) (sds : Fin ρ.T → Seed) (j : Fin ρ.K) | draw (tk : Dig) (use : Fin 3) (j : Fin ρ.K)
/-- The pads p, and the pads p' and p'', of all attempts of a session. -/
abbrev LowPads (ρ : Row) := Fin ρ.K → ρ.Low
abbrev HighPads (ρ : Row) := Fin ρ.K → Top × ρ.Fine
variable (D : Draws ρ)
abbrev Cell.Ans : Cell ρ → Type
  | token .. | view .. => Dig | seeds _ => Seed × Seed | low .. => Dig × Option (LowPads ρ) | high .. => Dig × Option (HighPads ρ)
  | order .. => ρ.Keys | draw .. => D.Coins
/-- A digest, and uniform pads unless the stream runs out. -/
def padded (short : PMF Bool) (α : Type) [Fintype α] [Nonempty α] : PMF (Dig × Option α) := do
  let cm ← unif Dig; let out ← short; let v ← unif α
  pure (cm, if out then none else some v)
def Cell.law : (c : Cell ρ) → PMF (c.Ans D)
  | token .. | view .. | seeds _ | order .. => unif _ | low .. => padded D.short _ | high .. => padded D.short' _ | draw .. => D.coins

/-! ## The steps of the party -/
structure Committed (ρ : Row) where (tk : Dig) (sd sd' : Seed) (cm cm' : Dig) (fine : Fin ρ.K → ρ.Fine) (y : Fin ρ.K → Pair)
/-- first is the number of the session's first slot. -/
structure Opened (ρ : Row) extends Committed ρ where (first : ℕ) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) (vw : Dig)
/-- A kept attempt: its offset, its places and its refined nonce. -/
structure Kept (ρ : Row) where (e : Fin ρ.J) (I : Places ρ.m) (y : Pair)
structure Refined (ρ : Row) extends Opened ρ where (lows : Fin ρ.T → LowPads ρ) (kept : Fin ρ.K → Option (Kept ρ))
/-- live holds the sum S' of each live attempt. -/
structure Revealed (ρ : Row) extends Refined ρ where (mu : Bytes) (live : Fin ρ.K → Option ρ.Fine)
/-- An attempt whose flag is set, with its challenge input. -/
structure Ready (ρ : Row) where (I : Places ρ.m) (y : Pair) (input : Bytes) (c : Challenge)
inductive Session (ρ : Row)
  | committed (s : Committed ρ) | opened (s : Opened ρ) | refined (s : Refined ρ) | revealed (s : Revealed ρ)
  | flagged (first : ℕ) (ready : Fin ρ.K → Option (Ready ρ)) | gone
/-- The slots of a session. -/
def Session.slots : Session ρ → Finset ℕ
  | opened s => Ico s.first (s.first + ρ.ns) | refined s => Ico s.first (s.first + ρ.ns) | revealed s => Ico s.first (s.first + ρ.ns)
  | flagged f _ => Ico f (f + ρ.ns) | _ => ∅

/-- Code that calls H, the hash with labels, and F under the party's key. A step may fail. -/
abbrev Code := Prog (Bytes ⊕ Cell ρ ⊕ Dig) (Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig))
abbrev Step := OptionT (Code D)
def Code.hash (y : Bytes) : Code D Out := call (Sum.inl y)
def Code.ask (c : Cell ρ) : Code D (c.Ans D) := call (R := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)) (.inr (.inl c))
def Code.own (label : Dig) : Code D Dig := call (R := Two (fun _ => Out) (Two (Cell.Ans D) fun _ => Dig)) (.inr (.inr label))
section Steps
variable {M : Type → Type 1} [Monad M] {α : Type}
def need (o : Option α) : OptionT M α := OptionT.mk (pure o)
def test (p : Prop) : OptionT M Unit := need (if p then some () else none)
variable (i : Fin ρ.T) (A : Mat) (gid : Dig)

def commit : Step D ((Dig × Dig × (Fin ρ.K → ρ.Index)) × Committed ρ) := do
  let tk ← Code.own D (← Code.ask D (.token gid i (← (sample (unif Seed) : Code D _))))
  let y ← need (every (← (each _ fun j => D.nonce A <$> Code.ask D (.draw tk 0 j) : Code D _)))
  let (sd, sd') ← Code.ask D (.seeds tk)
  let (cm, p) ← Code.ask D (.low gid i sd); let (cm', p') ← Code.ask D (.high gid i sd')
  let p ← need p; let p' ← need p'
  pure ((cm, cm', fun j => index (image A (y j)) + pad (p j) (p' j).1), ⟨tk, sd, sd', cm, cm', fun j => (p' j).2, y⟩)
/-- (C1) and (C2). -/
def «open» (b : Books ρ) (s : Committed ρ) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index) : Step D (Opened ρ) := do
  test (list i = (s.cm, s.cm') ∧ b.att + ρ.K ≤ ρ.Qa ∧ b.Holds ρ.ns)
  pure ⟨s, b.next, list, S, ← Code.ask D (.view gid list S)⟩
/-- (C3) and (C4). The reply has a padded refinement for each kept attempt. -/
def refine (s : Opened ρ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J)) :
    Step D ((Fin ρ.K → Option ρ.Fine) × Refined ρ) := do
  let lows ← each _ fun l => do let x ← Code.ask D (.low gid l (sds l)); test (x.1 = (s.list l).1); need x.2
  let r ← (each _ fun j => OptionT.run do
    let e ← need (es j)
    let I ← need (places A (low (s.S j) - ∑ l, lows l j) (← Code.ask D (.order s.vw sds j)) e)
    let r ← need (D.finer A (s.y j) I (← Code.ask D (.draw s.tk 1 j)))
    pure (steps I r + s.fine j, (⟨e, I, (s.y j).1, (s.y j).2 + r⟩ : Kept ρ)) : Code D _)
  pure (fun j => (r j).map (·.1), ⟨s, lows, fun j => (r j).map (·.2)⟩)
/-- (C5). The request is the approval (C6). -/
def reveal (k : PK) (s : Refined ρ) (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine) : Step D (Revealed ρ) := do
  test (∀ j, (live j).isSome → (s.kept j).isSome)
  pure ⟨s, ← (digest (Code.hash D) k msg : Code D _), live⟩
/-- (C7), the challenges and the flags, for the piece x. -/
def sign (x : Pair) (s : Revealed ρ) (sds : Fin ρ.T → Seed) : Step D (Fin ρ.K → Option (Ready ρ)) := do
  let pads ← each _ fun l => do let x ← Code.ask D (.high gid l (sds l)); test (x.1 = (s.list l).2); need x.2
  (each _ fun j => OptionT.run do
    let S' ← need (s.live j); let a ← need (s.kept j)
    let w := highs A a.e a.I (s.S j - ∑ l, pad (s.lows l j) (pads l j).1) (S' - ∑ l, (pads l j).2)
    let (_, c) ← (challengeOf (Code.hash D) s.mu w : Code D _)
    test (ρ.admits a.I c ∧ D.accept (theta a.I c (real x) a.y) (← Code.ask D (.draw s.tk 2 j)))
    pure (⟨a.I, a.y, s.mu ++ w1Encode w, c⟩ : Ready ρ) : Code D _)
end Steps

/-! ## The game -/
inductive Move (ρ : Row)
  | hash (y : Bytes) | ask (c : Cell ρ) | deal (rest : Vec 6 Fq) | name (gid : Dig) | commit
  | «open» (h : ℕ) (list : Fin ρ.T → Dig × Dig) (S : Fin ρ.K → ρ.Index)
  | refine (h : ℕ) (sds : Fin ρ.T → Seed) (es : Fin ρ.K → Option (Fin ρ.J))
  | reveal (h : ℕ) (msg : Bytes) (live : Fin ρ.K → Option ρ.Fine) | sign (h : ℕ) (sds : Fin ρ.T → Seed)
  | respond (h : ℕ) (j : Fin ρ.K) | expire (h : ℕ)
abbrev Move.Reply : Move ρ → Type
  | hash _ => Out | ask c => c.Ans D | deal _ => Option (Vec 6 Fq) | name _ | expire _ => Unit
  | commit => Option (Dig × Dig × (Fin ρ.K → ρ.Index)) | «open» .. | reveal .. => Option Seed
  | refine .. => Option (Fin ρ.K → Option ρ.Fine) | sign .. => Option (Fin ρ.K → Bool) | respond .. => Option (Vec 5 ℤ)
def Move.isOracle : Move ρ → Bool | hash _ | ask _ => true | _ => false
/-- A formatted message and a signature on it. -/
abbrev Forgery := Bytes × Sig
/-- The adversary gets the seed ρ with its matrix and the samples of the key checks. -/
abbrev Adversary := (Rho × Mat) × List ρ.Samples → Prog (Move ρ) (Move.Reply D) Forgery
/-- The group's vector t, its identifier, the sessions, the books, the approved messages, and the inputs whose flag was sent set. -/
structure State (ρ : Row) where
  (key : Option (Vec 6 Fq)) (gid : Option Dig) (sessions : List (Session ρ)) (books : Books ρ) (approved flagged : List Bytes)
/-- The state of a session is taken. If the step fails, the state is gone and its slots close. -/
def State.take {β : Type} (s : State ρ) (h : ℕ) (step : Session ρ → Step D (β × State ρ)) : Code D (Option β × State ρ) :=
  let u := s.sessions.getD h .gone
  (fun r => r.elim (none, { s with sessions := s.sessions.set h .gone, books := s.books.closed u.slots }) fun r => (some r.1, r.2)) <$>
    (step u).run
variable (i : Fin ρ.T) (a : Rho × Mat) (x : Pair)
def answer : (m : Move ρ) → State ρ → Code D (m.Reply D × State ρ)
  | .hash y, s => (·, s) <$> Code.hash D y
  | .ask c, s => (·, s) <$> Code.ask D c
  | .deal rest, s => let t := image a.2 (whole x)
    pure (if s.key.isSome then (none, s) else (some t, { s with key := some (t + rest) }))
  | .name gid, s => pure ((), if s.key.isSome ∧ s.gid = none then { s with gid := gid } else s)
  | .commit, s => s.gid.elim (pure (none, s)) fun gid =>
    (fun r => (r.map (·.1), { s with sessions := s.sessions ++ (r.map (.committed ·.2)).toList })) <$> (commit D i a.2 gid).run
  | .open h list S, s => s.take D h fun
    | .committed u => do
      let v ← «open» D i (← need s.gid) s.books u list S
      pure (u.sd, { s with sessions := s.sessions.set h (.opened v), books := (s.books.opened ρ.ns).drawn ρ.K })
    | _ => failure
  | .refine h sds es, s => s.take D h fun
    | .opened u => do let r ← refine D a.2 (← need s.gid) u sds es; pure (r.1, { s with sessions := s.sessions.set h (.refined r.2) })
    | _ => failure
  | .reveal h msg live, s => s.take D h fun
    | .refined u => do
      let v ← reveal D (.of a (← need s.key)) u msg live
      pure (u.sd', { s with sessions := s.sessions.set h (.revealed v), approved := msg :: s.approved })
    | _ => failure
  | .sign h sds, s => s.take D h fun
    | .revealed u => do
      let r ← sign D a.2 (← need s.gid) x u sds
      pure (fun j => (r j).isSome, { s with
        sessions := s.sessions.set h (.flagged u.first r), flagged := (List.ofFn r).filterMap (·.map (·.input)) ++ s.flagged })
    | _ => failure
  | .respond h j, s => s.take D h fun
    | .flagged first ready => do
      let r ← need (ready j); test (s.books.MayAnswer (first + j % ρ.ns))
      pure (r.y.1 + scale r.c (whole x).1, { s with books := s.books.answered (first + j % ρ.ns) r.I r.c })
    | _ => failure
  | .expire h, s => (fun r => ((), r.2)) <$> s.take (β := Unit) D h fun _ => failure

/-- The two wins. -/
inductive Win | approval | released deriving DecidableEq
/-- The verifier accepts, even with no limit on hints, and new holds of μ and of the challenge input μ ‖ w₁. -/
def forged {M : Type → Type 1} [Monad M] (hash : Bytes → M Out) (k : PK) (o : Forgery) (new : (mu input : Bytes) → Prop) : M Prop := do
  let r ← recompute hash k o.1 o.2
  pure ((← verify hash k o.1 o.2) ∧ new r.1 (r.1 ++ w1Encode r.2.1))
/-- In an approval win the party passed Reveal on no session for the forged message. In a released win the forged challenge input is
that of no attempt whose flag it sent set. -/
def play (w : Win) (𝒜 : Adversary D) : Code D Prop := do
  let a ← sample (unif (Rho × Mat))
  (← sample (D.search 64)).elim (pure False) fun (x, checks) => do
    let (o, s) ← (𝒜 (a, checks)).serve (answer D i a x) ⟨none, none, [], .empty, [], []⟩
    s.key.elim (pure False) fun t => forged (Code.hash D) (.of a t) o fun _ input =>
      if w = .approval then o.1 ∉ s.approved else input ∉ s.flagged
/-- The chance of a win at the party i. -/
def chance (w : Win) (𝒜 : Adversary D) : ℝ :=
  Pr (aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) (play D i w 𝒜))
end RimeCapped
