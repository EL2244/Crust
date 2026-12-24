import MoulinMajority.Adaptive.Proof.LightTop
/-! # The theorems on the light simulator and on the second reduction, for corruption during the game -/
namespace MoulinMajority.Adaptive
theorem light_same : LightSame := Light.same
theorem light_draws : LightDraws := Light.drawn
theorem light_algorithms : LightAlgorithms := Light.algorithms
theorem unforgeable_light : UnforgeableLight := Light.forgery
theorem unforgeable_light_quantum : UnforgeableLightQuantum := Light.forgery_quantum
theorem secret_light : SecretLight := Light.secrecy
theorem secret_light_quantum : SecretLightQuantum := Light.secrecy_quantum
theorem signer_is_algorithm : SignerIsAlgorithm := signer_holds
end MoulinMajority.Adaptive
