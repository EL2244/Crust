import Common.Channels.Quantum.Proof.PassLayer
/-! # The gains pass through each world's layer, and each step tests one reply -/
namespace Common.Channels.Quantum
open Common.Threshold

theorem passing (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) : Passing τ O α RO ρ :=
  passing_holds
theorem hears : Hears := hears_holds
end Common.Channels.Quantum
