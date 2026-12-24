import Refine.FlatRegistered.Proof.Own.Fields
/-! # The lengths of a row and of its part over F' -/
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std

abbrev nRow : Usize := 14#usize
abbrev nP : Usize := 5#usize
theorem nRow_val : nRow.val = dq + dp := rfl
theorem nP_val : nP.val = dp := rfl

end Refine.FlatRegistered.Code
