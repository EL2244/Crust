import Rust.Std.Models
/-! # The operator >= on pairs -/
open Aeneas Aeneas.Std Result
/-- >= on two pairs: partial_cmp says greater or equal. -/
def Pair.Insts.CoreCmpPartialOrdPair.ge {U T : Type} (i : core.cmp.PartialOrd U U) (j : core.cmp.PartialOrd T T)
    (x y : U × T) : Result Bool := do
  let c ← Pair.Insts.CoreCmpPartialOrdPair.partial_cmp i j x y
  ok (c = some .gt || c = some .eq)
