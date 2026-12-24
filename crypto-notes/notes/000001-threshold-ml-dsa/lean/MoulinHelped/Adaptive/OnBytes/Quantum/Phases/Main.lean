import MoulinHelped.Adaptive.OnBytes.Main
import MoulinHelped.Adaptive.OnBytes.Quantum.Phases.Proof
/-! # The theorems on bytes against quantum queries, for few falls -/
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Phased
theorem channels_ideal : ChannelsIdeal := channels_of Linking.steps
theorem unforgeable : Unforgeable := unforgeable_of channels_ideal Adaptive.simulation Linking.reducedGains
theorem secret : Secret := secret_of channels_ideal Adaptive.simulation Linking.reducedGains
theorem falls_cut : FallsCut := fallsCut
theorem premises_met : Premises := premises
end MoulinHelped.Adaptive.OnBytes.Superposed.Phased
