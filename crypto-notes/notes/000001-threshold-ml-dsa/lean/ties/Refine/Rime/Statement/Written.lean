import Rust.Rime.Funs.Describe
import Rust.Std.Bytes
/-! # On keys of the right length, a description holds the keys in order -/
namespace Rime.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Rust rime

/-- In each suite and under each option, on a name and a list of at most 255 entries and keys of 2,592 bytes, the call returns a head of 5 to
7 bytes that holds t, the count of keys and the length of the name, then the name and the keys in order. Refines gives the other bytes of
the head for the rows that it serves. -/
def Written : Prop := ∀ suite options t (label : Slice U8) (keys : Slice (alloc.vec.Vec U8)), label.val.length < 256 → keys.val.length < 256 →
  (∀ k ∈ keys.val, k.val.length = 2592) → describe.describe_with suite options t label keys ⦃ x => ∃ (byte : U8) (rest : List U8),
    rest.length ≤ 2 ∧ bytes x.val = bytes ([1#u8, byte, t, UScalar.cast .U8 keys.len, UScalar.cast .U8 label.len] ++ rest) ++
      bytes label.val ++ (owned keys.val).flatten ⦄
end Rime.Tie
