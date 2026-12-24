import Rejected.NumericD
open Finset Real
namespace Rejected
namespace Numeric

theorem first_check : check2 32 8 7 (2 * 261888) 3 (2 * 524288) 3 551 ≤ 65536 := by decide +kernel

end Numeric
end Rejected
