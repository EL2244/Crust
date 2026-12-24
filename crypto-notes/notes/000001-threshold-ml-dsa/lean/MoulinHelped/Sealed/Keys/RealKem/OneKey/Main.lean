import MoulinHelped.Sealed.Keys.RealKem.OneKey.PerKey
/-! # The theorems on the solvers for one key -/
namespace MoulinHelped.Sealed.Keys.RealKem.OneKey
theorem joined : Joined := Shape.joined
theorem single_in_bound : SingleInBound := Shape.singleIn
theorem single_counted : SingleCounted := singleCounted
theorem per_key : PerKey := perKey
end MoulinHelped.Sealed.Keys.RealKem.OneKey
