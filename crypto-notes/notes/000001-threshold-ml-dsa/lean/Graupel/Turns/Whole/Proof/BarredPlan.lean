import Graupel.Turns.Whole.Proof.Real
import Graupel.Turns.Whole.Proof.Walk
import Graupel.Turns.Whole.Statement.Claim
/-! # Graupel with tokens: the games on approvals, and their hops -/
noncomputable section
namespace Graupel.Turns.Whole.Barred
export Crew (Direction Approval Session Mask xorAll Piece Private Private.Ans Private.dist needs Name Late Late.start Late.Open)
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β : Type}

/-! ## The three kinds of step -/
/-- A request of the first online round, a request to approve, or another input. -/
inductive Kind
  | opening (signers : Finset Party) (rid : Digest) (attempts : Finset Attempt) (msg : Bytes)
  | approval (signers : Finset Party) (rid : Digest) (members : Finset Party) (msg : Bytes)
  | other (x : Input)
def kind : Input → Kind | .opening S rid I msg => .opening S rid I msg | .approval S rid D msg => .approval S rid D msg | x => .other x
/-- The step, by the kind of its input. -/
def turn (s : State E) (r : ℕ) : Kind → Code E (Output × State E)
  | .opening S rid I msg => match s.run r, s.batch rid with
    | .idle, some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
        let p := s.secrets; let A := t.signers
        let μ ← old (digest shake p.table.pk msg); let view' ← new (.hash (.request view I S μ))
        let session : Session := ⟨view', p.id, rid, A, S, μ⟩
        let keys ← maskKeys p session; let others ← among (A.erase p.id) fun j => gateValue p view' j j
        let taken a := if a ∈ I then kept a else none
        let masked ← each 56 fun a => (taken a).elim (pure none) fun k =>
          (fun y => some (xor k.opener y)) <$> new (.mask ⟨session, a, keys⟩)
        pure (.openers view' A masked others, (s.put r (.opened t rid view' μ x taken)).store rid
          (.ready t view x fun a => if a ∈ I then none else kept a))
      else pure (.refused, s)
    | _, _ => pure (.refused, s)
  | .approval S rid members msg => if Z.Approves s.secrets.id S members then do
      let μ ← old (digest shake s.secrets.table.pk msg)
      (fun v => (.approvals v, s)) <$> among members fun j => approvalValue s.secrets rid S μ j j
    else pure (.refused, s)
  | .other x => step Z s r x

/-! ## The games -/
/-- A verdict that reads the output, the log and the hash H. -/
abbrev Aim (α : Type) := α → Log (scheme F Z) → Prog Bytes (fun _ => Out) Prop
def Aim.goal {F : Primitives E} {Z : Sizes} (aim : Aim F Z α) : Goal (scheme F Z) α :=
  fun a g => (aim a g.log).via fun y => call (Sum.inl (Graupel.Oracle.H y))
/-- Graupel's oracles and the random functions. -/
abbrev Cell := Graupel.Oracle ⊕ PairCall
abbrev Cell.Ans : Cell → Type := Two Graupel.Oracle.Ans PairCall.Ans
def Cell.dist : (c : Cell) → PMF c.Ans | .inl z => z.dist | .inr c => c.dist
/-- These cells, the private oracles, and openers by name. -/
abbrev Cells := Cell ⊕ Private ⊕ Name
abbrev Cells.Ans : Cells → Type := Two Cell.Ans (Two Private.Ans fun _ => Opener)
def Cells.dist : (c : Cells) → PMF c.Ans | .inl c => c.dist | .inr (.inl z) => z.dist | .inr (.inr _) => unif Opener
abbrev Here := Prog Cells Cells.Ans
def oraCell (z : Graupel.Oracle) : Here z.Ans := call (Sum.inl (Sum.inl z))
def prfCell (c : PairCall) : Here c.Ans := call (Sum.inl (Sum.inr c))
def ownCell (z : Private) : Here z.Ans := call (Sum.inr (Sum.inl z))
def nameCell (n : Name) : Here Opener := call (R := Cells.Ans) (Sum.inr (Sum.inr n))
def oracles : (z : Oracle) → Here z.Ans | .inl z => oraCell z | .inr q => ownCell (.base q)
/-- The values under keys of honest parties. Gate values are pieces. If named holds, an opener is read by its name. -/
def hiddenAt (named : Bool) : (c : PairCall) → Here c.Ans
  | (_, .inl (.gate lo hi view towards)) => ownCell (.piece (.gate lo hi view towards))
  | (k, .inl (.coins i s .wOpener x)) =>
    if named then nameCell (i, x.view, x.attempt) else prfCell (k, .inl (.coins i s .wOpener x))
  | c => prfCell c
def answers (named : Bool) := routed F C oracles (hiddenAt named) fun _ _ x => ownCell (.piece (.approval x))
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
namespace Late
def answer : (z : Oracle) → (Party → State E) → Late → Here (z.Ans × Late)
  | .inl z, _, u => (·, u) <$> oraCell z
  | .inr q, state, u => let x := q.session; let p := (state x.party).secrets
    if x.party ∉ C ∧ u.Open C p.handle x then (maskKeys p x).via (answers F C true p) >>= fun keys => if keys = q.keys then
        (fun y => (xor y (u.hides x q.attempt), { u with touched := (x, q.attempt) :: u.touched })) <$> ownCell (.own x q.attempt)
      else (·, u) <$> ownCell (.base q)
    else (·, u) <$> ownCell (.base q)
/-- The first online round, which also gives the session, the first view and μ. -/
def opening (r : ℕ) (S : Finset Party) (rid : Digest) (I : Finset Attempt) (msg : Bytes) (s : State E) (u : Late) :
    Here ((Output × State E) × Late × Option (Session × Digest)) := match s.run r, s.batch rid with
  | .idle, some (.ready t view x kept) => if Z.Opens S t.signers I kept then do
      let p := s.secrets; let i := p.id; let A := t.signers
      let μ ← digest (fun y => oraCell (.H y)) p.table.pk msg
      let session : Session := ⟨F.hash (.inr (.request view I S μ)), i, rid, A, S, μ⟩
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
    else pure ((.refused, s), u, none)
  | _, _ => pure ((.refused, s), u, none)
/-- The approval, which also gives μ. -/
def approval (S : Finset Party) (rid : Digest) (D : Finset Party) (msg : Bytes) (s : State E) (u : Late) :
    Here ((Output × State E) × Late × Option Bytes) := if Z.Approves s.secrets.id S D then do
    let p := s.secrets; let i := p.id
    let μ ← digest (fun y => oraCell (.H y)) p.table.pk msg
    let v ← (among D fun j => approvalValue p rid S μ j j).via (answers F C true p)
    pure ((.approvals v, s), { u with
      sent := ((D \ C).toList.map fun j => .approval ⟨⟨min i j, max i j, p.handle, j⟩, rid, S, μ⟩) ++ u.sent }, some μ)
  else pure ((.refused, s), u, none)
/-- An empty list in place of the openers for a session that is not open. -/
def guarded (u : Late) (s : State E) (r : ℕ) (x : Input) : Input := match s.run r, x with
  | .opened t rid view μ .., .openers o => let p := s.secrets
    if u.Open C p.handle ⟨view, p.id, rid, t.signers, u.signers p.id r, μ⟩ then .openers o else .openers fun _ _ => none
  | _, x => x
def act (guard : Bool) (r : ℕ) : Kind → State E → Late → Here ((Output × State E) × Late)
  | .opening S rid I msg, s, u => (fun y => (y.1, y.2.1)) <$> opening F Z C r S rid I msg s u
  | .approval S rid D msg, s, u => (fun y => (y.1, y.2.1)) <$> approval F Z C S rid D msg s u
  | .other x, s, u => (·, u) <$> (step Z s r (if guard then guarded C u s r x else x)).via (answers F C true s.secrets)
end Late
def late (guard : Bool) : Game (Given E) (Moves F Z) α := gameOf F Z C Late.start (Late.answer F C)
  (fun r x s _ => Late.act F Z C guard r (kind x) s) fun a g => verdict F Z aim a g.1.log

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (F : Primitives E) (Z : Sizes) (_ : Finset Party) (α : Type),
    Aim F Z α → Adversary F Z α → Prop) : Prop := ∀ E F Z C α aim A, p E F Z C α aim A
/-- Random functions in place of the PRF, in two steps. -/
def Random : Prop := Always fun _ F Z C _ aim A => chance F Z aim.goal C A ≤
  (tabled F Z C aim false).chance A + (advPairPrf F Z C aim.goal A + advApprovalPrf F Z C aim.goal A)
/-- A party reads one opener for each batch and attempt. -/
def ByName : Prop := Always fun _ F Z C _ aim A => (tabled F Z C aim false).chance A ≤ (tabled F Z C aim true).chance A
/-- The keys of the masks stay hidden until all pieces were sent. -/
def Masks : Prop := Crew.Sealed.Near → Always fun _ F Z C _ aim A => ∀ qH M, Bounded F Z A qH M →
  (tabled F Z C aim true).chance A ≤ (late F Z C aim false).chance A + qH / 2 ^ 256
/-- The openers of a session stay hidden until it is open. -/
def Openers : Prop := Crew.Sealed.Near → Always fun _ F Z C _ aim A => ∀ qH M, Bounded F Z A qH M →
  (late F Z C aim false).chance A ≤ (late F Z C aim true).chance A + (qH + 2 ^ 13 * M) / 2 ^ 383
/-- With the guard, no member goes on with an approval missing. -/
def Never : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C α, ∃ aim : Aim F Z α, aim.goal = barred F Z ∧
  ∀ A, (late F Z C aim true).chance A = 0
theorem approvals_of (near : Crew.Sealed.Near) (random : Random) (named : ByName) (masks : Masks) (openers : Openers)
    (never : Never) : Approvals := fun E F Z C α A qH M h => by
  obtain ⟨aim, e, zero⟩ := never E F Z C α
  have a := random E F Z C α aim A
  have b := named E F Z C α aim A
  have c := masks near E F Z C α aim A qH M h
  have d := openers near E F Z C α aim A qH M h
  rw [zero A] at d
  dsimp only at a b
  rw [e] at a
  unfold search
  generalize ((qH : ℝ) + 2 ^ 13 * M) / 2 ^ 383 = e at d ⊢
  linarith

/-! ## Steps by kind -/
theorem step_kind (s : State E) (r x) : step Z s r x = turn Z s r (kind x) := by
  cases x
  case opening S rid I msg =>
    unfold step kind turn; dsimp only
    cases s.run r
    case idle => dsimp only; rcases s.batch rid with _ | _ | _ | _ <;> rfl
    all_goals rfl
  case approval =>
    unfold step kind turn; dsimp only
    cases s.run r <;> rfl
  all_goals rfl
theorem kind_noSign {x y} (h : kind x = .other y) : Other y := by cases x <;> cases h <;> trivial
theorem kind_other {x y} (h : kind x = .other y) : x = y := by cases x <;> cases h <;> rfl
instance : ∀ c : Cell, Countable c.Ans := by rintro (_ | _) <;> infer_instance
instance : ∀ c : Cells, Countable c.Ans := by rintro (_ | _ | _) <;> infer_instance
end Graupel.Turns.Whole.Barred
