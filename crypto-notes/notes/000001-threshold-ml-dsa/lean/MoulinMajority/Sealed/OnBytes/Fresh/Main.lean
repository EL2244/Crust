import MoulinMajority.Sealed.OnBytes.Fresh.Proof
/-! # The theorems on the sealed game on bytes with no copy and no repeated draw -/
namespace MoulinMajority.Sealed.OnBytes
theorem fork_rare : ForkRare := Fresh.forkRare
theorem once_within : OnceWithin := Fresh.onceWithin
end MoulinMajority.Sealed.OnBytes
