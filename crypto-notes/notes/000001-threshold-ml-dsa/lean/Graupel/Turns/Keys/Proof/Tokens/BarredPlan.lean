import Graupel.Turns.Keys.Proof.BoxPlan
import Graupel.Turns.Keys.Proof.Stages
import Graupel.Turns.Keys.Statement.Tokens.Claim
import Graupel.Turns.Whole.Proof.BarredPlan
/-! # After key generation, Graupel with tokens: the games on approvals, and their hops -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Barred
open Classical Function Common Common.Threshold Common.Hop
open Graupel.Turns.Crew (Session Mask Approval Private Late xorAll needs)
open Graupel.Turns.Whole.Barred (Cells Here Aim oracles ownCell answers kind)
open Graupel.Tamper.Release (Opens)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) {α σ : Type}

/-! ## The games -/
abbrev Conf := Config (Whole.scheme F Z)
abbrev Host (σ : Type) := (x : Move (Whole.scheme F Z)) → Conf F Z × σ → Here (x.Reply × Conf F Z × σ)
variable (aim : Aim F Z α)
def gameOf (u : σ) (h : Host F Z σ) (turn : Conf F Z → σ → σ) : Game (Whole.Given E) (Reply o (Whole.Moves F Z) Shift) α :=
  (dealt F Z C).playing o C Whole.Barred.Cells.dist (fun z => lower (oracles z)) u (fun x s => lower (h x s)) (noting F Z Opens)
    (fun a _ s => lower (Whole.Barred.verdict F Z aim a s.1.log)) false turn
/-- The two keys of a session's masks, formed from the keys in the record p alone. -/
def ownKeys (p : Secrets) (x : Session) : Key × Key :=
  (xorAll fun j => if j ∈ x.crew.erase p.id then some (F.prf (p.keys j) (.inl (.gate (min p.id j) (max p.id j) x.view p.id))) else none,
    xorAll fun j => if j ∈ x.signers \ x.crew then
      let y : Approval := ⟨⟨min p.id j, max p.id j, p.handle, p.id⟩, x.rid, x.signers, x.μ⟩
      some (F.approve (F.prf (p.keys j) (.inr (.approvalKey y.toDirection))) y) else none)
/-- The call names a session of an honest member that needs no value of an honest pair, and it holds the keys. -/
def Hits (state : Party → Whole.State E) (q : Mask) : Prop := let p := (state q.session.party).secrets
  q.session.party ∉ C ∧ needs C p.handle q.session = ∅ ∧ q.keys = ownKeys F p q.session
/-- The string of a session and an attempt is read at the point of a call in l that names them, if there is one. -/
def routed (l : List Mask) : (c : Cells) → Here c.Ans
  | .inr (.inl (.own x a)) => (l.find? fun q => q.session = x ∧ q.attempt = a).elim (ownCell (.own x a)) fun q => ownCell (.base q)
  | c => call c
variable {F Z} in
/-- The host h, which lists the calls of the oracle for masks before the change and reads the strings at listed points. -/
def aware (h : Host F Z σ) : Host F Z (σ × Bool × List Mask)
  | .oracle (.inr q), (g, u, false, l) => (·, g, u, false, q :: l) <$> ownCell (.base q)
  | x, (g, u, b, l) => (fun r => (r.1, r.2.1, r.2.2, b, l)) <$> (h x (g, u)).via (routed l)
def tabled (named : Bool) := gameOf F Z o C aim () (Whole.hosting F Z (fun z _ u => (·, u) <$> oracles z)
  fun r x s _ u => (·, u) <$> (Whole.step Z s r x).via (answers F C named s.secrets)) fun _ u => u
/-- At the change the calls that hit are kept, and their strings are marked as read. -/
def late (guard : Bool) := gameOf F Z o C aim (Crew.Late.start, false, [])
  (aware (Whole.hosting F Z (Whole.Barred.Late.answer F C) fun r x s _ => Whole.Barred.Late.act F Z C guard r (kind x) s)) fun g u =>
    let l := u.2.2.filter fun q => decide (Hits F C g.state q)
    ({ u.1 with touched := l.map fun q => (q.session, q.attempt) }, true, l)

/-! ## The hops -/
def Always (p : ∀ (E : Evaluator) (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (_ : Finset Party) (α : Type),
    Aim F Z α → Caller F Z o α → Prop) : Prop := ∀ E F Z o C α aim A, p E F Z o C α aim A
/-- Random functions in place of the PRF, in two steps. -/
def Random : Prop := Always fun _ F Z o C _ aim A => chance F Z o C Opens (fun _ => aim.goal) A ≤ (tabled F Z o C aim false).chance A +
  (advantage (Whole.pairPrf F) ((toPairPrf F Z o C fun _ => aim.goal).run A ()) +
    advantage (Whole.approvalPrf F) ((toApprovalPrf F Z o C fun _ => aim.goal).run A ()))
/-- A party reads one opener for each batch and attempt. -/
def ByName : Prop := Always fun _ F Z o C _ aim A => (tabled F Z o C aim false).chance A ≤ (tabled F Z o C aim true).chance A
/-- The keys of the masks stay hidden until all pieces were sent. -/
def Masks : Prop := Box.Near → Always fun _ F Z o C _ aim A => ∀ qH M, Bounded o A qH M →
  (tabled F Z o C aim true).chance A ≤ (late F Z o C aim false).chance A + qH / 2 ^ 256
/-- The openers of a session stay hidden until it is open. -/
def Openers : Prop := Always fun _ F Z o C _ aim A => ∀ qH M, Bounded o A qH M →
  (late F Z o C aim false).chance A ≤ (late F Z o C aim true).chance A + (qH + 2 ^ 13 * M) / 2 ^ 383
/-- With the guard, no member goes on with an approval missing. -/
def Never : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) Z o C α, ∃ aim : Aim F Z α, aim.goal = Whole.barred F Z ∧
  ∀ A, (late F Z o C aim true).chance A = 0
/-- The goal barred does not read the record, and it cannot be reached if no approver is allowed. -/
def Unread : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) Z o C α (A : Caller F Z o α) test,
  chance F Z o C test (barred F Z) A = chance F Z o C Opens (barred F Z) A ∧
  (Z.approvers = false → chance F Z o C test (barred F Z) A = 0)
theorem approvals_of (near : Box.Near) (random : Random) (named : ByName) (masks : Masks) (openers : Openers) (never : Never)
    (unread : Unread) : Approvals := fun E F Z o C α A test => by
  refine ⟨fun qH M h => ?_, (unread E F Z o C α A test).2⟩
  obtain ⟨aim, e, zero⟩ := never E F Z o C α
  have a := random E F Z o C α aim A
  have b := named E F Z o C α aim A
  have c := masks near E F Z o C α aim A qH M h
  have d := openers E F Z o C α aim A qH M h
  rw [zero A] at d
  dsimp only at a b
  rw [e] at a
  rw [(unread E F Z o C α A test).1]
  unfold approving Whole.search barred
  generalize ((qH : ℝ) + 2 ^ 13 * M) / 2 ^ 383 = e at d ⊢
  linarith
end Graupel.Turns.Keys.WithTokens.Barred
