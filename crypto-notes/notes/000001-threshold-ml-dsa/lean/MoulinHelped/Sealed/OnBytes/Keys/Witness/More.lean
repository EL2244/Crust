import MoulinHelped.Sealed.OnBytes.Keys.Witness.MoreProof
/-! # Further witnesses for key generation of helped Moulin on bytes -/
namespace MoulinHelped.Sealed.OnBytes.Keys.Making
theorem late_pad : LatePad := Further.latePad
theorem at_last_step : AtLastStep := Further.atLastStep
theorem secret_won : SecretWon := Further.secretWon
end MoulinHelped.Sealed.OnBytes.Keys.Making
