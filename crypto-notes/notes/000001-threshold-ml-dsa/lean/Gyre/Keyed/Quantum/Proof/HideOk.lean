import Gyre.Keyed.Quantum.Proof.HideHost
import Gyre.Keyed.Quantum.Proof.Walk
/-! # The host of Hide meets the rules of the game

Reads and the test of the hidden set draw nothing. On fixed tables a program with no draw gives a single value, so when the
test says that a point is not hidden, the two worlds read the same value there. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical
variable {p : Setup} {π : Primitives}

theorem fixed_of_noDraw {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {c : Prog Z V α} (h : NoDraw c) :
    ∃ a, fixed g c = PMF.pure a := by
  induction c with
  | ret a => exact ⟨a, rfl⟩
  | draw => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem fixed_bind_of {Z α β : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (c >>= f) = (fixed g c).bind fun a => fixed g (f a) := by
  induction c with
  | ret a => exact (PMF.pure_bind a fun a => fixed g (f a)).symm
  | draw q k ih => exact (congrArg q.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
  | ask x k ih => exact ih _
theorem noDraw_hread (z : Seeds p.N π) (b : Bool) (s : HState p π) (x : In p π) : NoDraw (hread z b s x) := by
  cases x <;> (unfold hread; first | exact noDraw_look .. | trivial)
theorem noDraw_hhit (z : Seeds p.N π) (s : HState p π) (x : In p π) : NoDraw (hhit z s x) :=
  noDraw_bind (noDraw_hread ..) fun _ => noDraw_bind (noDraw_hread ..) fun _ => trivial
theorem hideHost_ok (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes)
    (mat : Rho → Vec 6 Fq → List Fq) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) :
    (hideHost z ω enc mat Γ H E).Ok := by
  refine ⟨fun b s x => noDraw_hread z b s x, fun s x => noDraw_hhit z s x, fun g s x h => ?_⟩
  obtain ⟨a, ha⟩ := fixed_of_noDraw g (noDraw_hread z true s x)
  obtain ⟨b, hb⟩ := fixed_of_noDraw g (noDraw_hread z false s x)
  change fixed g (hhit z s x) = _ at h
  change fixed g (hread z true s x) = fixed g (hread z false s x)
  rw [ha, hb]
  unfold hhit at h
  rw [fixed_bind_of, ha, PMF.pure_bind, fixed_bind_of, hb, PMF.pure_bind] at h
  by_contra hne
  have e : a ≠ b := fun e => hne (e ▸ rfl)
  have := congrArg (fun q : PMF Bool => q true) h
  simp only [e, ne_eq, not_false_eq_true, decide_true] at this
  change (PMF.pure true : PMF Bool) true = (PMF.pure false : PMF Bool) true at this
  simp at this
end Gyre.Keyed.Typed.Lifted
