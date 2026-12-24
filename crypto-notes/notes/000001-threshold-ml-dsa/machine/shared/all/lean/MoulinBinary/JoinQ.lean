import MoulinBinary.Join
import MoulinBinary.QRed
import Moulin.QTop
/-! Security of machine code against superposition queries, from that of the program. -/
namespace Threshold.Moulin.On
open Skel Skel.Q Classical Processor
open E2E (Y)

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {tr : ι → Entry → Processor.Place → List Nat → Tr}
  {room : E2E.Setup → E2E.Head → Nat → Nat → Prop} {Rep : (Num → Com) → E2E.Setup → Spec.Ops → Option Spec.SP → Lang.Store → Prop}
  {G : Reg XQ Y} {A : QP G (CmdOn ι) Ans Forgery}
theorem wrap_born (h : XQ → Y) (A : QP G (CmdOn ι) Ans Forgery) : ∀ v, wrap tr (A.born h v) = (wrapQ tr A).born h v := by
  induction A with
  | ret o => exact fun _ => rfl
  | ask c k ih =>
    intro v
    simp only [QP.born, wrap, wrapQ]
    congr 1; funext a
    cases answer tr c a with
    | none => rfl
    | some a => exact ih a v
  | coin d k ih => intro v; simp only [QP.born, wrap, wrapQ, ih]
  | meas I k ih => intro v; simp only [QP.born, wrap, wrapQ, ih]
  | qry u k ih => intro v; simp only [QP.born, wrapQ, ih]
theorem wrap_lift {α : Type} (x : ι × Caller Entry) (U : Orc α) (f : α → Prog (CmdOn ι) Ans Forgery) :
    wrap tr (((asXof U).mapQ (·, x)).bind f) = (asXof U).bind fun u => wrap tr (f u) := by
  induction U with
  | ret a => rfl
  | ask p k ih =>
    simp only [asXof, Prog.mapQ, Prog.bind, wrap]
    congr 1; funext a
    cases a with
    | y y => exact ih y
    | seen l => exact congrArg (Prog.coin (Dist.zero : Dist Empty)) (funext fun b => b.elim)
  | coin d k ih => simp only [asXof, Prog.mapQ, Prog.bind, wrap, ih]
theorem budgetQ_wrap {c : Cmd XQ → Nat} {cq n : Nat} (h : A.Budget (fun x => c x.1) cq n) : (wrapQ tr A).Budget c cq n := by
  induction A generalizing n with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapQ]
    refine ⟨h.1, fun a => ?_⟩
    beta_goal
    cases answer tr q a with
    | none => trivial
    | some a => exact ih a (h.2 a)
  | coin d k ih => rw [wrapQ]; exact fun b hb => ih b (h b hb)
  | meas I k ih => rw [wrapQ]; exact fun o => ih o (h o)
  | qry u k ih => rw [wrapQ]; exact ⟨h.1, ih h.2⟩
theorem plain_wrap (h : Plain A) : Plain (wrapQ tr A) := by
  induction A with
  | ret o => trivial
  | ask q k ih =>
    rw [wrapQ]
    intro a
    beta_goal
    cases answer tr q a with
    | none => trivial
    | some a => exact ih a (h a)
  | coin d k ih => rw [wrapQ]; exact fun b => ih b (h b)
  | meas I k ih => rw [wrapQ]; exact fun o => ih o (h o)
  | qry u k ih => rw [wrapQ]; exact ⟨h.1, ih h.2⟩
theorem born_free {c : CmdOn ι → Nat} (t : XQ → Y) (h : A.Budget c 0 0) : ∀ v, (A.born t v).Budget c 0 := by
  induction A with
  | ret o => exact fun _ => trivial
  | ask q k ih => exact fun v => ⟨h.1, fun a => by have := h.2 a; rw [Nat.zero_sub] at this ⊢; exact ih a this v⟩
  | coin d k ih => exact fun v b hb => ih b (h b hb) v
  | meas I k ih => exact fun v o _ => ih o (h o) _
  | qry u k ih => exact fun v => ih h.2 _
theorem lift_free {α : Type} (x : ι × Caller Entry) (U : Orc α) : ((asXof U).mapQ (·, x)).Budget (off B code) 0 := by
  induction U with
  | ret a => trivial
  | ask p k ih =>
    rw [asXof, Prog.mapQ]
    refine ⟨Nat.le_refl _, fun a => ?_⟩
    cases a with
    | y y => exact ih y
    | seen l => exact fun b _ => b.elim
  | coin d k ih => exact fun b _ => ih b

/-- **Security of machine code against superposition queries.** -/
theorem secure_onQ (hB : ∀ i, InPlace (B i) code (· = .make) (tr i)) (hR : Refines code room Rep) (hT : Tidy code) :
    SecureOnQ B code (reduceQ tr code room) := by
  intro G W A x q n k r g γ hW hγ hq hn hp h0 h1 h2 h3 h4 h5
  have s := secureQ_of (refines_opened hR) G W (wrapQ tr A) q n k r g γ hW hγ hq hn (plain_wrap hp) (budgetQ_wrap h1) (budgetQ_wrap h2)
    (budgetQ_wrap h3) (budgetQ_wrap h4) (budgetQ_wrap h5)
  have w := wins_le hB hT hW Fips.verify (A.den fun U => (asXof U).mapQ (·, x))
    ((budget_bind (lift_free x _) fun t => born_free t h0 _).mono (Nat.le_refl _))
  have e : wrap tr (A.den fun U => (asXof U).mapQ (·, x)) = (wrapQ tr A).den asXof := by
    unfold QP.den
    rw [wrap_lift]
    simp only [wrap_born]
  rw [e] at w
  obtain ⟨⟨z₀, s1⟩, s2⟩ := s
  refine ⟨⟨z₀, fun z a b => ?_⟩, s2⟩
  obtain ⟨z₁, s3⟩ := s1 z a b
  exact ⟨z₁, fun z' a' b' => Rat.le_trans w (s3 z' a' b')⟩

end Threshold.Moulin.On
