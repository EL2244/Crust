import Refine.Flat.Proof.Own.Fields
/-! # The lengths of a row and of its part over F' -/
namespace Refine.Flat.Code
open Aeneas Aeneas.Std

abbrev nRow : Usize := 10#usize
abbrev nP : Usize := 4#usize
theorem nRow_val : nRow.val = dq + dp := rfl
theorem nP_val : nP.val = dp := rfl

end Refine.Flat.Code
