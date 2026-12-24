import Rust.Std.Bytes
import Native
/-! # For runs alone: the types of Rust.MoulinCore.Models.Types on a real sponge -/
class moulin_core.Ext where
  none : Unit := ()
instance : Inhabited moulin_core.Ext := ⟨{}⟩
/-- The state before the next permutation, and whether no block was read yet. -/
structure moulin_core.hash.Sponge where (state : Native.State) (rate : Nat) (fresh : Bool)
abbrev moulin_core.hash.Four := Native.Four
