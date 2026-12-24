import Graupel.Proof.Top.Plan
import Graupel.Turns.Crew.Proof.Plan
/-! # Graupel by turns: the game whose pads and coins are read at Graupel's views, and what holds of its states -/
noncomputable section
namespace Graupel.Turns.Crew
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (Z : Sizes) (C : Finset Party) {α β Q : Type} {R : Q → Type}

/-- A first online round that passed its tests. -/
structure Record where
  (party : Party) (run : ℕ) (crew : Finset Party) (rid first : Digest) (attempts : Finset Attempt) (signers : Finset Party)
  (μ msg : Bytes)
/-- What Graupel hashes for its view, and what the scheme by turns hashes. -/
def Record.low (e : Record) : HashInput E := .request e.first e.attempts e.μ
def Record.high (e : Record) : HashInput E := .request e.first e.attempts (code e.signers ++ e.μ)
def Record.session (e : Record) : Session := ⟨F.hash e.high, e.party, e.rid, e.crew, e.signers, e.μ⟩
/-- Graupel's view of each run, the hashed inputs, the records, and each μ with its message. -/
structure Ghost (E : Evaluator) where
  (under : Party → ℕ → Digest) (hashed : List (HashInput E)) (opened : List Record) (seen : List (Bytes × Bytes))
def Ghost.start : Ghost E := ⟨fun _ _ => 0, [], [], []⟩
/-- The inputs of views among y and the input that Graupel hashes in its place, where v is its view of the run. -/
def twins (v : Digest) : HashInput E → List (HashInput E)
  | .bodies w x => [.bodies w x] | .openers w o => [.openers w o, .openers v o] | .values w x => [.values w x, .values v x] | _ => []
/-- Graupel's view in place of the view w of a context, in a step on the input x. -/
def lowView (v : Digest) : Graupel.Input → Digest → Digest
  | .openers o, _ => F.hash (.openers v o) | .values x, _ => F.hash (.values v x) | _, w => w
def viewIn : PrfInput → Digest | .pad _ _ _ x | .coins _ _ _ x => x.view | .gate _ _ v _ => v
/-- The cell of Graupel's random function at the view v. -/
def lowCell : (c : PrfCall) → Digest → Here c.Ans
  | (k, .pad lo hi m x), v => prfCell (k, .pad lo hi m { x with view := v })
  | (k, .coins i s u x), v => prfCell (k, .coins i s u { x with view := v })
  | (k, .gate lo hi _ towards), v => prfCell (k, .gate lo hi v towards)
variable (route : (c : Cells) → Prog Q R c.Ans) (hidden : (c : PrfCall) → Digest → Prog Q R c.Ans)
/-- The answers in one of Graupel's steps. Both forms of the input of a view are listed. Once two listed inputs collide, no cell
under a key of honest parties is read. -/
def placing (p : Secrets) (v : Digest) (x : Graupel.Input) :
    (c : Call E) → List (HashInput E) → Prog Q R (c.Ans × List (HashInput E))
  | .oracle z, l => (·, l) <$> (oraCell z).via route
  | .hash y, l => pure (F.hash y, twins v y ++ l)
  | .prf j y, l => (·, l) <$> if j ∈ C then pure (F.prf (p.keys j) y) else if Apart F.toPrimitives l then
      hidden ((min p.id j, max p.id j), y) (lowView F v x (viewIn y)) else pure (zero y)
def Ghost.answer (z : Oracle) (state : Party → State E) (u : Late × Ghost E) : Prog Q R (z.Ans × Late × Ghost E) :=
  (fun y => (y.1, y.2, u.2)) <$> (Late.answer F C z state u.1).via route
def Ghost.act (r : ℕ) : Input → State E → Late × Ghost E → Prog Q R ((Output × State E) × Late × Ghost E)
  | .opening S rid I msg, s, (u, γ) => (fun y => (y.1, y.2.1, y.2.2.elim γ fun d =>
      let i := s.secrets.id; let e : Record := ⟨i, r, d.1.crew, rid, d.2, I, S, d.1.μ, msg⟩
      ⟨update γ.under i (update (γ.under i) r (F.hash e.low)), e.low :: e.high :: γ.hashed, e :: γ.opened,
        γ.seen ++ [(e.μ, msg)]⟩)) <$> (Late.opening F Z C r S rid I msg s u).via route
  | .approval S rid D msg, s, (u, γ) => (fun y => (y.1, y.2.1, y.2.2.elim γ fun μ => { γ with seen := γ.seen ++ [(μ, msg)] })) <$>
      (Late.approval F Z C S rid D msg s u).via route
  | .other x, s, (u, γ) => let x := u.guarded C s r x; let i := s.secrets.id; let v := γ.under i r
      (fun y => ((.other y.1.1, y.1.2), u, { γ with
        hashed := y.2, under := update γ.under i (update (γ.under i) r (match y.1.1 with | .valueShares _ => lowView F v x 0 | _ => v)) })) <$>
      (Graupel.step s r x).serve (placing F C route hidden s.secrets v x) γ.hashed
/-- The verdict, which is true once two listed inputs collide. -/
def Ghost.last (aim : Aim F Z α) (a : α) (g : Config (scheme F Z) × Late × Ghost E) : Prog Q R Bool :=
  if Apart F.toPrimitives g.2.2.hashed then (verdict F Z aim a g.1.log).via route else pure true
def placed (aim : Aim F Z α) : Game (Given E) (Moves F Z) α := gameOf F Z C (Late.start, Ghost.start)
  (Ghost.answer F C call) (fun r x s _ => Ghost.act F Z C call lowCell r x s) (Ghost.last F Z call aim)

/-! ## What holds of the states -/
variable (handle : Digest) (state : Party → State E) (u : Late) (γ : Ghost E)
/-- The run r of party i stands for the record e. -/
def Record.Runs (e : Record) (i : Party) (r : ℕ) (t : Task) (rid : Digest) : Prop :=
  e ∈ γ.opened ∧ e.party = i ∧ e.run = r ∧ e.crew = t.signers ∧ e.rid = rid ∧ u.signers i r = e.signers
def RunFits (i : Party) (r : ℕ) : Run E → Prop
  | .coinCommitted t .. | .coinOpened t .. => i ∈ t.signers
  | .opened t rid v μ _ kept => ∃ e : Record, e.Runs u γ i r t rid ∧ e.μ = μ ∧ v = F.hash e.high ∧ γ.under i r = F.hash e.low ∧
      On (· ∈ e.attempts) kept
  | .told t rid v _ => ∃ e : Record, e.Runs u γ i r t rid ∧ u.Open C handle (e.session F) ∧ ∃ o,
      v = F.hash (.openers (F.hash e.high) o) ∧ γ.under i r = F.hash (.openers (F.hash e.low) o) ∧
      .openers (F.hash e.high) o ∈ γ.hashed ∧ .openers (F.hash e.low) o ∈ γ.hashed
  | _ => True
def BatchFits (i : Party) (rid : Digest) : Batch E → Prop
  | .committed t _ => i ∈ t.signers
  | .ready t v x _ => i ∈ t.signers ∧ v = F.hash (.bodies rid x) ∧ .bodies rid x ∈ γ.hashed
  | .dropped => True
/-- The attempts of the record are gone from the batch. -/
def Record.Spent (e : Record) : Option (Batch E) → Prop
  | some (.ready _ _ _ kept) => ∀ a ∈ e.attempts, kept a = none
  | some .dropped => True
  | _ => False
structure Sound : Prop where
  secrets : ∀ i ∉ C, (state i).secrets.id = i ∧ (state i).secrets.handle = handle
  runs : ∀ i ∉ C, ∀ r, RunFits F C handle u γ i r ((state i).run r)
  batches : ∀ i ∉ C, ∀ rid, ∀ b ∈ (state i).batch rid, BatchFits F γ i rid b
  records : ∀ e ∈ γ.opened, e.party ∉ C ∧ e.party ∈ e.crew ∧ Z.Takes e.signers ∧ e.attempts.Nonempty ∧ e.low ∈ γ.hashed ∧
    e.high ∈ γ.hashed ∧ (∃ x, e.first = F.hash (.bodies e.rid x) ∧ .bodies e.rid x ∈ γ.hashed) ∧ (e.μ, e.msg) ∈ γ.seen ∧
    e.Spent ((state e.party).batch e.rid)
  once : ∀ e ∈ γ.opened, ∀ e' ∈ γ.opened, e.party = e'.party → e.rid = e'.rid → ¬ Disjoint e.attempts e'.attempts → e = e'
  gates : ∀ lo hi v j, .gate lo hi v j ∈ u.sent → ∃ e ∈ γ.opened, lo = min e.party j ∧ hi = max e.party j ∧
    j ∈ e.crew.erase e.party ∧ v = F.hash e.high
  touched : ∀ x a, (x, a) ∈ u.touched → u.Open C handle x ∨ ∃ e ∈ γ.opened, x = e.session F ∧ a ∈ e.attempts
  hides : ∀ x a, u.hides x a = 0 ∨ ∃ e ∈ γ.opened, x = e.session F ∧ a ∈ e.attempts
/-- What a step or an answer only adds to. -/
structure Grows (u' : Late) (γ' : Ghost E) : Prop where
  (sent : u.sent ⊆ u'.sent) (hashed : γ.hashed ⊆ γ'.hashed) (opened : γ.opened ⊆ γ'.opened) (seen : γ.seen <+: γ'.seen)

/-! ## The parts -/
/-- Steps of honest parties and answers of oracles keep Sound, whatever the cells hold. -/
def Keeps : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C (Q : Type) (R : Q → Type) (route : (c : Cells) → Prog Q R c.Ans)
  hidden handle state u γ, Sound F Z C handle state u γ →
  (∀ z, Leaves (fun y => Sound F Z C handle state y.2.1 y.2.2 ∧ Grows u γ y.2.1 y.2.2) (Ghost.answer F C route z state (u, γ))) ∧
  ∀ i ∉ C, ∀ r x, (∀ S rid I m, x ≠ .other (.sign S rid I m)) →
    Leaves (fun y => Sound F Z C handle (update state i y.1.2) y.2.1 y.2.2 ∧ Grows u γ y.2.1 y.2.2 ∧
      y.1.2.secrets = (state i).secrets) (Ghost.act F Z C route hidden r x (state i) (u, γ))
/-- With no collision, an open session fixes the signer set at each honest member that holds Graupel's view of it. -/
def OneSet : Prop := ∀ (E : Evaluator) (F : Primitives E) Z C handle state u γ, Sound F Z C handle state u γ →
  Apart F.toPrimitives γ.hashed → ∀ e ∈ γ.opened, ∀ e' ∈ γ.opened,
  (F.hash e.high = F.hash e'.high → e.first = e'.first ∧ e.rid = e'.rid ∧ e.attempts = e'.attempts ∧ e.signers = e'.signers ∧ e.μ = e'.μ) ∧
  (F.hash e.low = F.hash e'.low → e.first = e'.first ∧ e.rid = e'.rid ∧ e.attempts = e'.attempts ∧ e.μ = e'.μ ∧
    (u.Open C handle (e.session F) → e'.party ∈ e.crew → e.signers = e'.signers))
/-- Pads and coins may be read at Graupel's views. -/
def Placed : Prop := Keeps → OneSet → Always fun _ F Z C _ aim A => (late F Z C aim true).chance A ≤ (placed F Z C aim).chance A
def Follows : Prop := Keeps → OneSet → ∀ (E : Evaluator) (F : Primitives E) Z C moment A, Z.f + 1 ≤ Z.T →
  (placed F Z C (forging F Z moment)).chance A ≤ advCollision F Z C A +
    (prf F.toPrimitives false).chance fun _ => (toPrf F.toPrimitives (Z.f + 1) Z.N .answered C).run (wrapped F Z C A) ()
theorem wraps_of (k : Keeps) (o : OneSet) (p : Placed) (f : Follows) : Wraps := fun E F Z C moment A h =>
  (p k o E F Z C _ _ A).trans (f k o E F Z C moment A h)
end Graupel.Turns.Crew
