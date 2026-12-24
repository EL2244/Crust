import GyreHelped.Proof.Blame.SimFinal
import GyreHelped.Proof.Blame.SimFirst
import GyreHelped.Proof.Blame.SimSecond
import GyreHelped.Proof.Blame.SimThird
import GyreHelped.Proof.Blame.SimBadH
import GyreHelped.Proof.Blame.Top
/-! # Public blame, simulation: the claims

The three steps that send are shared, the reduction-side run's bad chance is bounded, so `Simulation` holds, and with it
`Unforgeable` and `Unforgeable65`. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common

/-- **The three steps that send are shared.** -/
theorem sendOK : SendOK := fun H expandA _ _ Γ sh s₁ hN hT hsh =>
  ⟨fun z hz b a j B hb => batchOK1_first H expandA Γ sh s₁ hN z hz b a j B hb,
    fun z hz _ a i s' _ hb => batchOK_second H expandA Γ sh s₁ hN hT hsh z hz hb a i s',
    fun z hz _ a i s₂ s₃ _ hb => batchOK_third H expandA Γ sh s₁ hN z hz hb a i s₂ s₃⟩


/-- **The bad chance of the reduction-side run**: a test passes a false sum or a row not yet opened with chance at most
`T q^-r` for each batch. -/
theorem badHOK : BadHOK := fun H expandA _ _ _ Γ sh s₁ p _ hT hp => badO_runH_le H expandA Γ sh s₁ hT p hp

/-- **Simulation.** -/
theorem simulation : Simulation := simulation_of sendOK badHOK

/-- **Unforgeability.** -/
theorem unforgeable : Unforgeable := unforgeable_of_sim simulation

/-- **Unforgeability against ML-DSA-65's own MLWE.** -/
theorem unforgeable65 : Unforgeable65 := unforgeable65_of unforgeable

end GyreHelped.Blame
