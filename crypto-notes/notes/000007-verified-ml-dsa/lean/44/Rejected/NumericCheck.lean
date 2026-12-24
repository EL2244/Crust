import Rejected.NumericD
open Finset Real
namespace Rejected
namespace Numeric

theorem first_check : check2 32 4 4 (2 * 95232) 3 (2 * 131072) 3 426 ≤ 65536 := by decide +kernel

end Numeric
end Rejected
