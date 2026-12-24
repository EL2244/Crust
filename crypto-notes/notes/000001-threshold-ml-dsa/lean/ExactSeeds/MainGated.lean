import ExactSeeds.Proof.GatedTurns
/-! # The claims on the standard's loop with fewer gates than passes -/
namespace ExactSeeds

theorem gated_loop : Completes.GatedLoop := Proof.Gated.gatedLoop
theorem turns_loop : Completes.TurnsLoop := Proof.Gated.turnsLoop
theorem gated_rate : Completes.GatedRate := Proof.Gated.gatedRate
theorem gated_rates : Completes.Rates := Proof.Gated.rates
end ExactSeeds
