import Refine.MoulinUnaided.Spent.Proof
/-! # The theorems on spent attempts, and a forger against the code -/
namespace Refine.MoulinUnaided.Spent.Main

theorem once : Wire.Once := Wire.Spent.once
theorem once_on_code : Wire.OnceOnCode := Wire.Spent.onceOnCode
theorem can_be_won : Forges := forges
end Refine.MoulinUnaided.Spent.Main
