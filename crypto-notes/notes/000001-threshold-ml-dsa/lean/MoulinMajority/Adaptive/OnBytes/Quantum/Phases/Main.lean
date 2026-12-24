import MoulinMajority.Adaptive.OnBytes.Main
import MoulinMajority.Adaptive.OnBytes.Quantum.Phases.Proof
/-! # The theorems on bytes against quantum queries, for few falls -/
namespace MoulinMajority.Adaptive.OnBytes.Superposed.Phased
theorem channels_ideal : ChannelsIdeal := channels_of Linking.steps
theorem unforgeable : Unforgeable := unforgeable_of channels_ideal Adaptive.simulation Linking.reducedGains
theorem secret : Secret := secret_of channels_ideal Adaptive.simulation Linking.reducedGains
theorem falls_cut : FallsCut := fallsCut
theorem premises_met : Premises := premises
end MoulinMajority.Adaptive.OnBytes.Superposed.Phased
