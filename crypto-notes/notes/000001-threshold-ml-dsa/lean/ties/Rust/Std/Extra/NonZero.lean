import Aeneas
/-! # core::num::NonZero at u64 -/
open Aeneas Aeneas.Std
/-- The content of a NonZeroU64 is a word that is not zero. -/
def core.num.niche_types.NonZeroU64Inner : Type := {x : U64 // x.val ≠ 0}
/-- NonZero holds its content alone. -/
abbrev core.num.nonzero.NonZero (_T Inner : Type) : Type := Inner
