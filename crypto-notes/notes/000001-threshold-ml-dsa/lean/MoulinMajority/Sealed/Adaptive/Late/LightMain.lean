import MoulinMajority.Sealed.Adaptive.Late.Main
import MoulinMajority.Sealed.Adaptive.Late.Proof.LightTop
/-! # The theorems on the light simulator, for the game with falls and late names -/
namespace MoulinMajority.Adaptive.Late
theorem light_same : LightSameLate := Light.sameLate
theorem light_draws : LightDrawsLate := Light.drawnLate
theorem light_algorithms : LightAlgorithmsLate := Light.algorithmsLate
theorem unforgeable_light : UnforgeableLightLate := Light.forgeryLate unforgeable
theorem unforgeable_light_quantum : UnforgeableLightQuantumLate := Light.forgery_quantumLate unforgeable_quantum
theorem secret_light : SecretLightLate := Light.secrecyLate secret
theorem secret_light_quantum : SecretLightQuantumLate := Light.secrecy_quantumLate secret_quantum
theorem unforgeable_light_from_stock : UnforgeableLightFromStockLate := Light.fromStockLate unforgeable_light
theorem unforgeable_light_from_lattices : UnforgeableLightFromLatticesLate := Light.fromLatticesLate unforgeable_light
end MoulinMajority.Adaptive.Late
