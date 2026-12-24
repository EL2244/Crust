import TCB.Serves
import Proof.Routine.Means
namespace PQ
open NistP.Edge

/-- The contract without the statement on leakage. -/
def Serves (P : Program) (X : Outside) (Λ : Leak) (name : String) (μ : Meaning) : Prop :=
  ServesWith P X Λ name μ fun _ _ _ _ => True

/-- `Steady` in each world, with one trace function. -/
def Steadily {ι : Type} (P : Program) (X : ι → Outside) (Λ : ι → Leak) (name : String) (μ : ι → Meaning) : Prop :=
  ∃ shown : Nat → List Val → List Bytes → List Event, ∀ w, ServesWith P (X w) (Λ w) name (μ w) fun n a s l => l = shown n a s

theorem Steadily.at {ι : Type} {P X Λ name} {μ : ι → Meaning} (h : Steadily P X Λ name μ) (w : ι) : Steady P (X w) (Λ w) name (μ w) :=
  h.imp fun _ k => k w

end PQ
