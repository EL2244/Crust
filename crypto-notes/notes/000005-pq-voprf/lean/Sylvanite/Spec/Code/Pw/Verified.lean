import Sylvanite.Spec.Code.Pw.PlayApi
import Sylvanite.Spec.Code.Pw.Harden
import Sylvanite.Spec.Lemmas.Math.Passwords.Enc
/-!
Calls of the code as jobs, and `HostSpec.Runs`: from every state of the host a call returns and does what its party
does.
-/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Final
variable {𝒪 : List Byte → Block} [Hashing 𝒪] {η K St SK α : Type} {I : host.Host η K St SK} (H : HostSpec I)
/-- A call of the code on given arguments: how its result is read, and what holds of it. -/
structure Job (η α : Type) where
  ρ : Type
  run : η → Result (ρ × η)
  view : ρ → Option α
  ok : ρ → Prop

/-- A function that takes the host, and one that does not. -/
def Job.does {ρ} (f : η → Result (Res ρ × η)) (v : ρ → α) (ok : ρ → Prop := fun _ => True) : Job η (Except Err α) :=
  ⟨_, f, resV v, fun r => ∀ a, r = .Ok a → ok a⟩
def Job.gives {ρ} (x : Result (Res ρ)) (v : ρ → α) (ok : ρ → Prop := fun _ => True) : Job η (Except Err α) :=
  .does (fun h => do let r ← x; Result.ok (r, h)) v ok

/-- From every state of the host, the call returns and does what `c` does. -/
def HostSpec.Runs (x : Job η α) (c : Hon K St SK α) : Prop := ∀ h,
  x.run h ⦃ r h' => (∃ a, x.view r = some a ∧ exec H.ans c h = some (a, h')) ∧ x.ok r ⦄

end Sylvanite.Impl.Pw
