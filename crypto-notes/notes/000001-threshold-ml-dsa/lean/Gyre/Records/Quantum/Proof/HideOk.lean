import Gyre.Records.Quantum.Proof.HideHost
import Gyre.Records.Quantum.Proof.Walk
import Gyre.Keyed.Quantum.Proof.HideOk
/-! # The host of Hide meets the rules of the game

Reads and the test of the hidden set draw nothing. On fixed tables a program with no draw gives a single value, so when the
test says that a point is not hidden, the two worlds read the same value there. -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay fixed_of_noDraw fixed_bind_of)
open Gyre.Engine (Valid)
variable {p : Setup} {π : Primitives}

theorem noDraw_hread (z : Seeds p.N π) (b : Bool) (s : HState p π) (x : In p π) : NoDraw (hread z b s x) := by
  cases x <;> (unfold hread; first | exact noDraw_look .. | trivial)
theorem noDraw_hhit (z : Seeds p.N π) (s : HState p π) (x : In p π) : NoDraw (hhit z s x) :=
  noDraw_bind (noDraw_hread ..) fun _ => noDraw_bind (noDraw_hread ..) fun _ => trivial
theorem hideHost_ok [Inhabited π.kem.EK] (z : Seeds p.N π) (ω : Late.Draws (kinds p π)) (enc : Use × Digest → Bytes)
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
end Gyre.Records.Typed.Lifted
