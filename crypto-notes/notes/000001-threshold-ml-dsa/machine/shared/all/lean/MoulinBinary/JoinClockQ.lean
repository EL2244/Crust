import MoulinBinary.JoinClock
import MoulinBinary.ClockQStmt
import Moulin.TQTop
/-! Security of machine code with a clock against superposition queries, from that of the program. -/
namespace Threshold.Moulin.On
open Skel Skel.Q Classical Processor
open E2E (Y)

variable {ι : Type} (tr : ι → Entry → Processor.Place → List Nat → Tr)
def wrapTQ {G : Reg XQ Y} : QP G (TimedOn ι) Ans Forgery → QP G (Timed XQ) Ans Forgery
  | .ret o => .ret o
  | .ask c k => .ask c.1 fun a => (answerT tr c a).elim (.ret default) fun a => wrapTQ (k a)
  | .coin d k => .coin d fun b => wrapTQ (k b)
  | .meas I k => .meas I fun o => wrapTQ (k o)
  | .qry u k => .qry u (wrapTQ k)
noncomputable def reduceTQ (code : Entry → Lang.Proc) (room : E2E.Setup → E2E.Head → Nat → Nat → Prop) (G : Reg XQ Y) (W : Num → Com)
    (C : Clock) (A : QP G (TimedOn ι) Ans Forgery) : (n k r g : Nat) → QRed :=
  Moulin.reduceTQ (fun e => opened (code e)) room G W C (wrapTQ tr A)

variable {tr} {B : ι → Binary Entry} {code : Entry → Lang.Proc}
  {room : E2E.Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Lang.Store → Prop}
  {G : Reg XQ Y} {A : QP G (TimedOn ι) Ans Forgery}
theorem wrapT_born (h : XQ → Y) (A : QP G (TimedOn ι) Ans Forgery) : ∀ v, wrapT tr (A.born h v) = (wrapTQ tr A).born h v := by
  induction A with
  | ret o => exact fun _ => rfl
  | ask c k ih =>
    intro v
    simp only [QP.born, wrapT, wrapTQ]
    congr 1; funext a
    cases answerT tr c a with
    | none => rfl
    | some a => exact ih a v
  | coin d k ih => intro v; simp only [QP.born, wrapT, wrapTQ, ih]
  | meas I k ih => intro v; simp only [QP.born, wrapT, wrapTQ, ih]
  | qry u k ih => intro v; simp only [QP.born, wrapTQ, ih]
theorem wrapT_lift {α : Type} (x : ι × Caller Entry) (U : Orc α) (f : α → Prog (TimedOn ι) Ans Forgery) :
    wrapT tr (((asXof U).mapQ (.base ·, x)).bind f) = ((asXof U).mapQ .base).bind fun u => wrapT tr (f u) := by
  induction U with
  | ret a => rfl
  | ask p k ih =>
    simp only [asXof, Prog.mapQ, Prog.bind, wrapT]
    congr 1; funext a
    cases a with
    | y y => exact ih y
    | seen l => exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
  | coin d k ih => simp only [asXof, Prog.mapQ, Prog.bind, wrapT, ih]
theorem budgetQ_wrapT {c : Timed XQ → Nat} {cq n : Nat} (h : A.Budget (fun x => c x.1) cq n) : (wrapTQ tr A).Budget c cq n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapTQ]
    refine ⟨h.1, fun a => ?_⟩
    beta_goal
    cases answerT tr q a with
    | none => trivial
    | some a => exact ih a (h.2 a)
  | coin d k ih => rw [wrapTQ]; exact fun b hb => ih b (h b hb)
  | meas I k ih => rw [wrapTQ]; exact fun o => ih o (h o)
  | qry u k ih => rw [wrapTQ]; exact ⟨h.1, ih h.2⟩
theorem plain_wrapT (h : Plain A) : Plain (wrapTQ tr A) := by
  induction A with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapTQ]
    intro a
    beta_goal
    cases answerT tr q a with
    | none => trivial
    | some a => exact ih a (h a)
  | coin d k ih => rw [wrapTQ]; exact fun b => ih b (h b)
  | meas I k ih => rw [wrapTQ]; exact fun o => ih o (h o)
  | qry u k ih => rw [wrapTQ]; exact ⟨h.1, ih h.2⟩
theorem born_freeT {c : TimedOn ι → Nat} (t : XQ → Y) (h : A.Budget c 0 0) : ∀ v, (A.born t v).Budget c 0 := by
  induction A with
  | ret o => exact fun _ => trivial
  | ask q k ih => exact fun v => ⟨h.1, fun a => by have := h.2 a; rw [Nat.zero_sub] at this ⊢; exact ih a this v⟩
  | coin d k ih => exact fun v b hb => ih b (h b hb) v
  | meas I k ih => exact fun v o _ => ih o (h o) _
  | qry u k ih => exact fun v => ih h.2 _
theorem lift_freeT {α : Type} (x : ι × Caller Entry) (U : Orc α) : ((asXof U).mapQ (Timed.base ·, x)).Budget (offT B code) 0 := by
  induction U with
  | ret a => trivial
  | ask p k ih =>
    rw [asXof, Prog.mapQ]
    refine ⟨Nat.le_refl _, fun a => ?_⟩
    cases a with
    | y y => exact ih y
    | seen l => exact fun b _ => b.elim
  | coin d k ih => exact fun b _ => ih b

/-- **Security of machine code with a clock against superposition queries.** -/
theorem secure_onTQ (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hR : Refines code room Rep) (hT : Tidy code) :
    SecureOnTQ B code (reduceTQ tr code room) := by
  intro G W C A x q n k r g γ hW hC hγ hq hn hp h0 h1 h2 h3 h4 h5
  have s := secureTQ_of (refines_opened hR) G W C (wrapTQ tr A) q n k r g γ hW hC hγ hq hn (plain_wrapT hp) (budgetQ_wrapT h1)
    (budgetQ_wrapT h2) (budgetQ_wrapT h3) (budgetQ_wrapT h4) (budgetQ_wrapT h5)
  have w := wins_leT (C := C) hB hT hW (A.den fun U => (asXof U).mapQ (.base ·, x))
    ((budget_bind (lift_freeT x _) fun t => born_freeT t h0 _).mono (Nat.le_refl _))
  have e : wrapT tr (A.den fun U => (asXof U).mapQ (.base ·, x)) = (wrapTQ tr A).den fun U => (asXof U).mapQ .base := by
    unfold QP.den
    rw [wrapT_lift]
    simp only [wrapT_born]
  rw [e] at w
  obtain ⟨⟨z₀, s1⟩, s2⟩ := s
  refine ⟨⟨z₀, fun z a b => ?_⟩, s2⟩
  obtain ⟨z₁, s3⟩ := s1 z a b
  exact ⟨z₁, fun z' a' b' => Rat.le_trans w (s3 z' a' b')⟩

end Threshold.Moulin.On
