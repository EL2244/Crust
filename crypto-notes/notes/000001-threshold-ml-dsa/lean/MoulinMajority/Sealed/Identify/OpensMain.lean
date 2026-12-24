import MoulinMajority.Sealed.Identify.Proof.OpensTop
/-! # The theorems on lists that fit under the sealed layer -/
namespace MoulinMajority.Sealed.Identify
theorem lists_open : Opens := opens
theorem lists_open_classical : OpensClassical := opensClassical
theorem lists_open_quantum : OpensQuantum := opensQuantum
theorem lists_open_figures : OpensFigures := opensFigures
end MoulinMajority.Sealed.Identify
