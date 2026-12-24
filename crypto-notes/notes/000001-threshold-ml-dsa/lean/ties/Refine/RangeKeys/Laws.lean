import Rust.RangeKeysExt.Funs
/-! # Laws on outside calls, for the crate's own bodies -/
namespace Refine.RangeKeys.Laws
open Aeneas Aeneas.Std Result

/-- The call that declares a test public returns it unchanged, as `Runs.opens` asks. -/
theorem opens (b : Bool) : range_keys_ext.ext.open b = ok b := rfl
end Refine.RangeKeys.Laws
