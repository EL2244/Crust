import Model.QM.Up
namespace Skel.Q
open Skel Skel.Dist Skel.Prog Classical
variable {X Y Q A Q' A' Q'' A'' α β γ τ σ : Type}

variable {R : Reg X Y}
inductive Shade (q0 : Q) : QP R Q A α → Prog Q A α → Prop
  | fail (T) : Shade q0 T Prog.fail
  | ret (x) : Shade q0 (.ret x) (.ret x)
  | ask (q k p) : (∀ a, Shade q0 (k a) (p a)) → Shade q0 (.ask q k) (.ask q p)
  | coin {δ : Type} (d : Dist δ) (k p) : (∀ b, Shade q0 (k b) (p b)) → Shade q0 (.coin d k) (.coin d p)
  | meas {δ : Type} (I : Ins R δ) (k o P) : Shade q0 (k o) P → Shade q0 (.meas I k) P
  | qry (u k P) : Shade q0 k P → Shade q0 (.qry u k) (.ask q0 fun _ => P)
theorem Shade.budget {q0 : Q} {T : QP R Q A α} {P : Prog Q A α} (s : Shade q0 T P) {c : Q → Nat} {cq n : Nat} (hc : c q0 ≤ cq)
    (h : T.Budget c cq n) : Budget c P n := by
  induction s generalizing n with
  | fail T => exact budget_fail _ _
  | ret x => trivial
  | ask q k p _ ih => exact ⟨h.1, fun a => ih a (h.2 a)⟩
  | coin d k p _ ih => exact fun b hb => ih b (h b hb)
  | meas I k o P _ ih => exact ih (h o)
  | qry u k P _ ih => exact ⟨Nat.le_trans hc h.1, fun _ => (ih h.2).mono (by omega)⟩
def Ends (p : α → Prop) : Prog Q A α → Prop
  | .ret x => p x
  | .ask _ k => ∀ a, Ends p (k a)
  | .coin _ k => ∀ b, Ends p (k b)
theorem Ends.triv (P : Prog Q A α) : Ends (fun _ => True) P := by
  induction P with
  | ret x => trivial
  | ask q k ih => exact ih
  | coin d k ih => exact ih
theorem bind_all {J : Type 1} (j0 : J) {c : Q' → Nat} {cq : Nat} {p : γ → Prop} (g : J → γ → Prog Q' A' β) (f : γ → QP R Q' A' β)
    (hf : ∀ x m, p x → (∀ j, Budget c (g j x) m) → (f x).Budget c cq m) (P : Prog Q' A' γ) (hP : Ends p P) (m : Nat)
    (h : ∀ j, Budget c (P.bind (g j)) m) : ((QP.ofProg P).bind f).Budget c cq m := by
  induction P generalizing m with
  | ret x => exact hf x m hP h
  | ask q k ih => exact ⟨(h j0).1, fun a => ih a (hP a) _ fun j => (h j).2 a⟩
  | coin d k ih => exact fun b hb => ih b (hP b) m fun j => h j b hb
theorem shade_at {ι : Type} {q0 : Q} (k : ι → QP R Q A α) (a : ι) {P : Prog Q A α} (s : Shade q0 (k a) P) (b : ι) :
    Shade q0 (k b) (if b = a then P else Prog.fail) := by
  split
  · next e => exact e ▸ s
  · exact .fail _

section
variable {inj : X → Q} {prj : A → Option Y} {inj' : X → Q'} {prj' : A' → Option Y}
theorem budget_of_shades {impl : τ → Q → Prog Q' A' (A × τ)} {I : τ → Prop} (hI : ∀ s q, I s → Ends (fun r => I r.2) (impl s q))
    (hp : ∀ t, I t → Passes inj prj inj' prj' impl t) (fin : α × τ → Prog Q' A' β) {a0 : A'} {y0 : Y} (ha : prj' a0 = some y0) (x0 : X)
    {c : Q' → Nat} {cq : Nat} (hc : c (inj' x0) = cq) (T : QP R Q A α) (t : τ) (ht : I t) (m : Nat)
    (h : ∀ P, Shade (inj x0) T P → Budget c ((P.via impl t).bind fin) m) :
    ((T.via impl (fun _ => []) t).bind fun r => .ofProg (fin r)).Budget c cq m := by
  induction T generalizing t m with
  | ret x => exact QP.Budget.ofProg (h _ (.ret x))
  | ask q k ih =>
    show (((QP.ofProg (impl t q)).bind _).bind _).Budget c cq m
    rw [QP.bind_assoc]
    refine bind_all (J := {p : A → Prog Q A α // ∀ a, Shade (inj x0) (k a) (p a)}) ⟨fun _ => Prog.fail, fun _ => .fail _⟩
      (fun j r => ((j.1 r.1).via impl r.2).bind fin) _ (fun r n i hr => ih r.1 r.2 i n fun P s => ?_) _ (hI t q ht) m fun j => ?_
    · have := hr ⟨fun b => if b = r.1 then P else Prog.fail, shade_at k r.1 s⟩
      simpa only [if_true] using this
    · have := h _ (.ask q k j.1 j.2)
      rwa [show (Prog.ask q j.1).via impl t = (impl t q).bind fun r => (j.1 r.1).via impl r.2 from rfl, pbind_assoc] at this
  | coin d k ih =>
    intro b hb
    refine ih b t ht m fun P s => ?_
    have := h _ (.coin d k _ (shade_at k b s)) b hb
    simpa only [if_true] using this
  | meas I k ih => exact fun o => ih o t ht m fun P s => h P (.meas I k o P s)
  | qry u k ih =>
    obtain ⟨f, hf, hi⟩ := hp t ht
    obtain ⟨a, e⟩ : ∃ a, f a0 = some a := by
      have := hf a0
      cases e : f a0 with
      | none => rw [e, ha] at this; cases this
      | some a => exact ⟨a, rfl⟩
    have key : ∀ P, Shade (inj x0) k P → cq ≤ m ∧ Budget c ((P.via impl t).bind fin) (m - cq) := fun P s => by
      have := h _ (.qry u k P s)
      simp only [via, hi, Prog.bind] at this
      have b := this.2 a0
      simp only [e, Option.elim, Prog.bind, hc] at b
      exact ⟨hc ▸ this.1, b⟩
    exact ⟨(key _ (.fail _)).1, ih t ht _ fun P s => (key P s).2⟩

end

end Skel.Q
