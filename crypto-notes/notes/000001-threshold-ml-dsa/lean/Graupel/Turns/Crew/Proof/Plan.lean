import Graupel.Turns.Crew.Proof.BoxPlan
import Graupel.Turns.Crew.Statement.Claim
/-! # Graupel by turns: the games between the real game and Graupel's, and the hops -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β : Type}

/-- A verdict that reads the output, the log and the hash H. -/
abbrev Aim (α : Type) := α → Log (scheme F Z) → Prog Bytes (fun _ => Out) Prop
def Aim.goal {F : Primitives E} {Z : Sizes} (aim : Aim F Z α) : Goal (scheme F Z) α :=
  fun a g => (aim a g.log).via fun y => call (Sum.inl (Graupel.Oracle.H y))
/-- The name of an opener: the party, the batch and the attempt. -/
abbrev Name := Party × Digest × Attempt
/-- Graupel's oracles and random functions, the wrapper's private oracles, and openers by name. -/
abbrev Cells := Cell ⊕ Private ⊕ Name
abbrev Cells.Ans : Cells → Type := Two Cell.Ans (Two Private.Ans fun _ => Opener)
def Cells.dist : (c : Cells) → PMF c.Ans | .inl c => c.dist | .inr (.inl z) => z.dist | .inr (.inr _) => unif Opener
abbrev Here := Prog Cells Cells.Ans
def oraCell (z : Graupel.Oracle) : Here z.Ans := call (Sum.inl (Sum.inl z))
def prfCell (c : PrfCall) : Here c.Ans := call (Sum.inl (Sum.inr c))
def ownCell (z : Private) : Here z.Ans := call (Sum.inr (Sum.inl z))
def nameCell (n : Name) : Here Opener := call (R := Cells.Ans) (Sum.inr (Sum.inr n))
def oracles : (z : Oracle) → Here z.Ans | .inl z => oraCell z | .inr q => ownCell (.base q)
/-- The values under keys of honest parties. Gate values are pieces. If named holds, an opener is read by its name. -/
def hiddenAt (named : Bool) : (c : PrfCall) → Here c.Ans
  | (_, .gate lo hi view towards) => ownCell (.piece (.gate lo hi view towards))
  | (k, .coins i s .wOpener x) => if named then nameCell (i, x.view, x.attempt) else prfCell (k, .coins i s .wOpener x)
  | c => prfCell c
def answers (named : Bool) := routed F C oracles (hiddenAt named) fun x => ownCell (.piece (.approval x))
/-- A game on these cells from its first side state, its answers to oracle calls, its steps and its verdict. -/
def gameOf {σ : Type} (u : σ) (ora : (z : Oracle) → (Party → State E) → σ → Here (z.Ans × σ))
    (act : ℕ → Input → State E → (Party → State E) → σ → Here ((Output × State E) × σ))
    (last : α → Config (scheme F Z) × σ → Here Bool) : Game (Given E) (Moves F Z) α :=
  .on Cells.dist ((fun y => (y.1, y.2, u)) <$> opening F Z C oraCell) (hosting F Z ora act) last
variable (aim : Aim F Z α)
def verdict (a : α) (w : Log (scheme F Z)) : Here Bool := (fun b => decide b) <$> (aim a w).via fun y => oraCell (.H y)
/-- The real steps on random functions. -/
def tabled (named : Bool) : Game (Given E) (Moves F Z) α := gameOf F Z C () (fun z _ u => (·, u) <$> oracles z)
  (fun r x s _ u => (·, u) <$> (step Z s r x).via (answers F C named s.secrets)) fun a g => verdict F Z aim a g.1.log

/-! ## Masks that are drawn first -/
/-- The signer set of each run, the pieces that were sent, the strings that were read, and the opener that a string hides
if it was sent as a masked opener. -/
structure Late where
  (signers : Party → ℕ → Finset Party) (sent : List Piece) (touched : List (Session × Attempt))
  (hides : Session → Attempt → Opener)
def Late.start : Late := ⟨fun _ _ => ∅, [], [], fun _ _ => 0⟩
def Late.Open (u : Late) (handle : Digest) (x : Session) : Prop := ∀ c ∈ needs C handle x, c ∈ u.sent
def Late.answer : (z : Oracle) → (Party → State E) → Late → Here (z.Ans × Late)
  | .inl z, _, u => (·, u) <$> oraCell z
  | .inr q, state, u => let x := q.session; let p := (state x.party).secrets
    if x.party ∉ C ∧ u.Open C p.handle x then (maskKeys p x).via (answers F C true p) >>= fun keys => if keys = q.keys then
        (fun y => (xor y (u.hides x q.attempt), { u with touched := (x, q.attempt) :: u.touched })) <$> ownCell (.own x q.attempt)
      else (·, u) <$> ownCell (.base q)
    else (·, u) <$> ownCell (.base q)
/-- The first online round, which also gives the session, the first view and μ. -/
def Late.opening (r : ℕ) (S : Finset Party) (rid : Digest) (I : Finset Attempt) (msg : Bytes) (s : State E) (u : Late) :
    Here ((Output × State E) × Late × Option (Session × Digest)) := match s.run r, s.batch rid with
  | .idle, some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
      let p := s.secrets; let i := p.id; let A := t.signers
      let μ ← digest (fun y => oraCell (.H y)) p.table.pk msg
      let session : Session := ⟨F.hash (.request view I (code S ++ μ)), i, rid, A, S, μ⟩
      let others ← (among (A.erase i) fun j => gateValue p session.view j j).via (answers F C true p)
      let taken a := if a ∈ I then kept a else none
      let masked ← each 56 fun a => (taken a).elim (pure none) fun k =>
        (fun y => some (if (session, a) ∈ u.touched then xor k.opener (xor y (u.hides session a)) else y)) <$> ownCell (.own session a)
      pure ((.openers session.view A masked others, (s.put r (.opened t rid session.view μ x taken)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a)),
        { signers := update u.signers i (update (u.signers i) r S)
          sent := ((A.erase i \ C).toList.map fun j => .gate (min i j) (max i j) session.view j) ++ u.sent
          touched := I.toList.map (session, ·) ++ u.touched
          hides := update u.hides session fun a => if (session, a) ∈ u.touched then u.hides session a else
            (taken a).elim (u.hides session a) (·.opener) }, some (session, view))
    else pure ((.other .refused, s), u, none)
  | _, _ => pure ((.other .refused, s), u, none)
/-- The approval, which also gives μ. -/
def Late.approval (S : Finset Party) (rid : Digest) (D : Finset Party) (msg : Bytes) (s : State E) (u : Late) :
    Here ((Output × State E) × Late × Option Bytes) := if Z.Approves s.secrets.id S D then do
    let p := s.secrets; let i := p.id
    let μ ← digest (fun y => oraCell (.H y)) p.table.pk msg
    let v ← (among D fun j => approvalValue p rid S μ j j).via (answers F C true p)
    pure ((.approvals v, s), { u with
      sent := ((D \ C).toList.map fun j => .approval ⟨⟨min i j, max i j, p.handle, j⟩, rid, S, μ⟩) ++ u.sent }, some μ)
  else pure ((.other .refused, s), u, none)
/-- The input that goes to Graupel's step: an empty list in place of the openers for a session that is not open. -/
def Late.guarded (u : Late) (s : State E) (r : ℕ) (x : Graupel.Input) : Graupel.Input := match s.run r, x with
  | .opened t rid view μ .., .openers o => let p := s.secrets
    if u.Open C p.handle ⟨view, p.id, rid, t.signers, u.signers p.id r, μ⟩ then .openers o else .openers fun _ _ => none
  | _, x => x
def Late.act (guard : Bool) (r : ℕ) : Input → State E → Late → Here ((Output × State E) × Late)
  | .opening S rid I msg, s, u => (fun y => (y.1, y.2.1)) <$> Late.opening F Z C r S rid I msg s u
  | .approval S rid D msg, s, u => (fun y => (y.1, y.2.1)) <$> Late.approval F Z C S rid D msg s u
  | .other x, s, u => (·, u) <$> (step Z s r (.other (if guard then u.guarded C s r x else x))).via (answers F C true s.secrets)
def late (guard : Bool) : Game (Given E) (Moves F Z) α := gameOf F Z C Late.start (Late.answer F C)
  (fun r x s _ => Late.act F Z C guard r x s) fun a g => verdict F Z aim a g.1.log

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (_ : Finset Party) (α : Type),
    Aim F Z α → Adversary F Z α → Prop) : Prop := ∀ E F Z C α aim A, p E F Z C α aim A
/-- Random functions in place of the PRF, in two steps. -/
def Random : Prop := Always fun _ F Z C _ aim A =>
  chance F Z aim.goal C A ≤ (tabled F Z C aim false).chance A + advPrfs F Z C aim.goal A
/-- A party reads one opener for each batch and attempt. -/
def Named : Prop := Always fun _ F Z C _ aim A => (tabled F Z C aim false).chance A ≤ (tabled F Z C aim true).chance A
/-- The keys of the masks stay hidden until all pieces were sent. -/
def Masks : Prop := Sealed.Near → Always fun _ F Z C _ aim A => ∀ qH M, Bounded F Z A qH M →
  (tabled F Z C aim true).chance A ≤ (late F Z C aim false).chance A + qH / 2 ^ 256
/-- The openers of a session stay hidden until it is open. -/
def Openers : Prop := Sealed.Near → Always fun _ F Z C _ aim A => ∀ qH M, Bounded F Z A qH M →
  (late F Z C aim false).chance A ≤ (late F Z C aim true).chance A + (qH + 2 ^ 13 * M) / 2 ^ 383
/-- The goals read the log and H alone. -/
def forging (moment : Moment) : Aim F Z (Forgery types) := fun f w => do
  pure ((← accepts call 55 f.origin.key f.msg f.sig) ∧ (model F Z).Protects w (strictAt 4) f.origin ∧ Unsigned F Z moment w f)
/-- With the guard, no member goes on with an approval missing. -/
def Never : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C, ∃ aim : Aim F Z Unit, aim.goal = barred F Z ∧
  ∀ A, (late F Z C aim true).chance A = 0
/-- The wrapper's calls. -/
def Counted : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C A qH M, Bounded F Z A qH M →
  Graupel.Bounded F.toPrimitives (Z.f + 1) Z.N (wrapped F Z C A) (qH + 2 ^ 15 * (M + 1)) M
/-- The game with the guard is Graupel's game on random functions around the wrapper, but for collisions of the hash. -/
def Wraps : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C moment A, Z.f + 1 ≤ Z.T →
  (late F Z C (forging F Z moment) true).chance A ≤ advCollision F Z C A +
    (prf F.toPrimitives false).chance fun _ => (toPrf F.toPrimitives (Z.f + 1) Z.N .answered C).run (wrapped F Z C A) ()
end Graupel.Turns.Crew
