import Gyre.Records.Quantum.Proof.FollowRel
/-! # The simulator's calls to the late game below it

The late game answers each read of its table from the table, but the pad of an honest pair before either end has disclosed.
So a program whose reads avoid such pads runs under the late game as it runs on the tables, and leaves the late game as it
was. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (Valid)
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}

/-- A read that the late game does not answer from its table: the pad of an honest pair that neither end has disclosed. -/
def shut (s : Late.State (kinds p π)) : Late.In (kinds p π) ⊕ Side p π → Bool
  | .inl (.pad none sid _ _ i l) => !decide ((i, sid) ∈ s.disclosed ∨ (l, sid) ∈ s.disclosed)
  | _ => false
/-- A pad read of honest code. -/
def isPad : Service p.N π ⊕ In p π → Bool
  | .inr (.pad ..) => true
  | _ => false

theorem calls_serve {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, o x = false → (h x s).Calls o' 0) {c : Prog Q R α} (hc : c.Calls o 0)
    (s : σ) : (c.serve h s).Calls o' 0 := by
  induction c generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hc b) s
  | ask x k ih =>
    have hx : o x = false := by simpa using hc.1
    exact Prog.Calls.bind (hh x s hx) fun r => ih r.1 (by simpa [hx] using hc.2 r.1) r.2

variable [Inhabited π.kem.EK] (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem lateHost_read {s : Late.State (kinds p π)} {y : Late.In (kinds p π)} (h : shut s (.inl y) = false) :
    lateHost z ω mat Γ H E (.inl (.inl y)) s = (·, s) <$> late y := by
  cases y with
  | pad k sid d u i l =>
    cases k with
    | none =>
      have h' : (i, sid) ∈ s.disclosed ∨ (l, sid) ∈ s.disclosed := by
        by_contra hc; simp [shut, hc] at h
      have e : Late.answer (format (p := p) (π := π) mat z.public) Γ H E plainHook ω (.inl (.pad none sid d u i l)) (s, ()) =
          (·, (s, ())) <$> Late.below (.pad none sid d u i l) := if_pos h'
      simp only [lateHost, e]; rfl
    | some k => rfl
  | _ => rfl
theorem lateHost_side (s : Late.State (kinds p π)) (y : Side p π) : lateHost z ω mat Γ H E (.inr y) s = (·, s) <$> side y := rfl
/-- A program whose reads the late game answers from the tables runs below the late game as it runs on the tables. -/
theorem serve_lift {s : Late.State (kinds p π)} {c : Tabs p π α} (h : c.Calls (shut s) 0) :
    (lift c).serve (lateHost z ω mat Γ H E) s = (·, s) <$> c := by
  induction c with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask x k ih =>
    have hx : shut s x = false := by simpa using h.1
    have ih' : ∀ r, (lift (k r)).serve (lateHost z ω mat Γ H E) s = (·, s) <$> k r := fun r => ih r (by simpa [hx] using h.2 r)
    rcases x with y | y
    · show ((lateHost z ω mat Γ H E (.inl (.inl y)) s).bind fun r => (lift (k r.1)).serve (lateHost z ω mat Γ H E) r.2) = _
      rw [lateHost_read z ω mat Γ H E hx]
      simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, ih']; rfl
    · show ((lateHost z ω mat Γ H E (.inr y) s).bind fun r => (lift (k r.1)).serve (lateHost z ω mat Γ H E) r.2) = _
      rw [lateHost_side]
      simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left, ih']; rfl
end Gyre.Records.Typed.Lifted
