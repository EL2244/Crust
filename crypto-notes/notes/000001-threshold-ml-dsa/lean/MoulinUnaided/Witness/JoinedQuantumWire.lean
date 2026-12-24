import MoulinUnaided.Statement.JoinedQuantumWire
import MoulinUnaided.Witness.JoinedQuantum
/-! # A layer that records calls is no solver -/
noncomputable section
namespace MoulinUnaided.Joined.QuantumWire.Witness
open Common Common.Threshold Common.Channels Moulin Classical
open Joined.Quantum.Witness (noting)
attribute [local irreducible] layout handed Engine.crs

/-- **Control.** A layer that notes whether an oracle was called, as an extractor that records queries would, does not meet
`Solves`, whatever data, answers and count are offered. -/
def NotSolves : Prop := ∀ f Q Z C R n (s₀ : Joined.Quantum.Start Q Z C R) (T : Type) (data : Bool → T) fits read w,
  ¬ Solves f n (noting s₀) data fits read w
theorem leaves_state {X β σ : Type} {RX : X → Type} (p : Prog X RX β) (s : σ) : Leaves (·.2 = s) ((·, s) <$> p) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_of {X β σ : Type} {RX : X → Type} {p : Prog X RX β} {s : σ} {p' : Prog X RX (β × σ)} (e : p' = (·, s) <$> p) :
    Leaves (·.2 = s) p' := e ▸ leaves_state p s
theorem notSolves : NotSolves := fun f Q Z C R n s₀ T data fits read w u => by
  have e := u.2.1 (.init fun _ => False, (s₀.2, ⟨(), []⟩, fun _ => ∅), false) (.oracle (.hash [])) rfl
  have l := leaves_of e
  have k : true = false := congrArg (fun s : (solver f n (noting s₀)).σ => (s.2.2 : Bool)) l
  cases k
end MoulinUnaided.Joined.QuantumWire.Witness
