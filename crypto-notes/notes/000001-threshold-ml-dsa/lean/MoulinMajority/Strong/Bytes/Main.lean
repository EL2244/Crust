import MoulinMajority.Strong.Bytes.Proof
/-! # The theorems on bytes -/
namespace MoulinMajority.Strong.OnBytes
theorem classical : AgainstClassical := againstClassical
theorem quantum : AgainstQuantum := againstQuantum
theorem count_bounded : Bounded := bounded
end MoulinMajority.Strong.OnBytes
