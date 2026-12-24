import MoulinMajority.Sealed.Keys.RealKem.OneKey.PerKey
/-! # The theorems on the solvers for one key -/
namespace MoulinMajority.Sealed.Keys.RealKem.OneKey
theorem joined : Joined := Shape.joined
theorem single_in_bound : SingleInBound := Shape.singleIn
theorem single_counted : SingleCounted := singleCounted
theorem per_key : PerKey := perKey
end MoulinMajority.Sealed.Keys.RealKem.OneKey
