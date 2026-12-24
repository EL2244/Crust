import Common.Channels.Quantum.Proof.CoreTop
import Common.Channels.Quantum.Proof.GlueQ
/-! # The two steps from the last real world to the board -/
namespace Common.Channels.Quantum
open Common.Threshold
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ}

theorem coreQ : CoreQ (O := O) (RO := RO) (Γ := Γ) := Fixed.core
theorem glueIdealQ : GlueIdealQ (O := O) (α := α) (RO := RO) (Γ := Γ) := Fixed.glue
end Common.Channels.Quantum
