import Shamir.EndToEnd.AdaptiveQuantum
import Shamir.EndToEnd.Main
import Shamir.Protocol.Main
/-! The adaptive case, with the protocol for larger committees. -/
namespace Faest.Shamir.E2E.Adaptive

theorem adaptiveComposes : AdaptiveComposes := adaptiveComposes_of composes
theorem quantumAdaptiveComposes : QuantumAdaptiveComposes := quantumAdaptiveComposes_of quantumComposes
theorem adaptiveUnforgeable : AdaptiveUnforgeable := adaptiveUnforgeable_of adaptiveComposes secure
theorem quantumAdaptiveUnforgeable : QuantumAdaptiveUnforgeable := quantumAdaptiveUnforgeable_of quantumAdaptiveComposes secure

end Faest.Shamir.E2E.Adaptive
