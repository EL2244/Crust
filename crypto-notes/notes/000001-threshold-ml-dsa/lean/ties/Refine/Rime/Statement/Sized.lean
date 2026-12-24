import Rust.Rime.Funs.Describe
/-! # A description is written only on keys of the right length

The bytes of a description do not part the keys, so a long key beside a short one would read as other keys. -/
namespace Rime.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP rime

/-- In each suite and under each option, with a name or a list of over 255 entries, or with a key that has not 2,592 bytes, both calls give
the empty string, and the reader of descriptions refuses it. -/
def KeysSized : Prop := (∀ suite options bound t (label : Slice U8) (keys : Slice (alloc.vec.Vec U8)),
    255 < label.val.length ∨ 255 < keys.val.length ∨ (∃ k ∈ keys.val, k.val.length ≠ 2592) →
    describe.describe_with suite options t label keys ⦃ x => x.val = [] ⦄ ∧ describe.describe suite bound t label keys ⦃ x => x.val = [] ⦄) ∧
  ∀ [rime.Ext] (d : Slice U8), d.val = [] → describe.Description.read d ⦃ r => r = .Err .Malformed ⦄
end Rime.Tie
