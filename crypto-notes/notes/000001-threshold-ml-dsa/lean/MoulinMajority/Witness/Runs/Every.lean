import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type}

def Every (P : Outgoing G O → Prop) : PartySteps G O Q R β → Prop
  | .done _ => True
  | .fail => True
  | .send m k => P m ∧ ∀ r l, Every P (k r l)
  | .ask _ k => ∀ y, Every P (k y)

theorem Every.bind {P : Outgoing G O → Prop} {p : PartySteps G O Q R α} {f : α → PartySteps G O Q R β} (hp : Every P p)
    (hf : ∀ a, Every P (f a)) : Every P (p.bind f) := by
  induction p with
  | done a => exact hf a
  | fail => trivial
  | send m k ih => exact ⟨hp.1, fun r l => ih r l (hp.2 r l)⟩
  | ask x k ih => exact fun y => ih y (hp y)

theorem Every.after {P : Outgoing G O → Prop} {p : PartySteps G O Q R β} (hp : Every P p) : ∀ γ, Every P (p.after γ) := by
  intro γ
  induction γ generalizing p with
  | nil => rwa [PartySteps.after_nil]
  | cons r γ ih =>
    cases p with
    | send m k => exact ih (hp.2 r.1 r.2)
    | _ => simpa using hp

theorem Every.flight {P : Outgoing G O → Prop} {m : Outgoing G O} (h : P m) : Every P (exchange m : PartySteps G O Q R _) :=
  ⟨h, fun _ _ => trivial⟩

theorem Every.require {P : Outgoing G O → Prop} (p : Prop) : Every P (MoulinMajority.require p : PartySteps G O Q R Unit) := by
  unfold MoulinMajority.require; split <;> trivial

theorem Every.fitted {P : Outgoing G O → Prop} (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) :
    Every P (MoulinMajority.fitted s f l : PartySteps G O Q R (ℕ → Vals)) := by
  unfold MoulinMajority.fitted; cases fit G.point s f l <;> trivial

end MoulinMajority.Witness
