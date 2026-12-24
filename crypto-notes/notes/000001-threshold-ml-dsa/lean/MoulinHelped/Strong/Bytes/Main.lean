import MoulinHelped.Strong.Bytes.Proof
/-! # The theorems on bytes -/
namespace MoulinHelped.Strong.OnBytes
theorem classical : AgainstClassical := againstClassical
theorem quantum : AgainstQuantum := againstQuantum
theorem count_bounded : Bounded := bounded
end MoulinHelped.Strong.OnBytes
