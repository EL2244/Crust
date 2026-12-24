import Quantum.Proof.BaseServe
/-! # Classical adversaries are quantum adversaries -/
noncomputable section
namespace Quantum
open Common

/-- Each classical adversary with h calls of oracles is the shadow of a quantum one with no call in superposition and h classical calls.
So a claim on all quantum adversaries covers each classical run. -/
def Covers : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (A : I → Prog Q R α) (j h : ℕ), (∀ i, Law.Calls o (A i) h) →
  ∃ B : Attacker I Q R α, B.shadow = A ∧ B.Caps o j 0 0 h
theorem covers : Covers := fun I Q α R o A j h c => by
  let B : Attacker I Q R α := ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (A i) .ret⟩
  exact ⟨B, funext fun i => (shadow_after ..).trans (bind_ret _), by simp [B, mass],
    fun i => caps_after.2 (Law.spends_of_calls (c i) le_rfl fun _ _ _ => trivial)⟩
end Quantum
