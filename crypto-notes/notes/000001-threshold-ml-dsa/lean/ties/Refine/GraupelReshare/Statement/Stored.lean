import Refine.GraupelReshare.Statement.Party
import Refine.Graupel.Statement.Stored
import Rust.GraupelReshareStored.Funs
/-! # The record of tags at rest

The name of the share stands before the tags, and the checksum of graupel closes the record. No game runs these calls. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel_reshare
open Refine.Graupel.Stored (sealed)

/-- sealed writes the name and the tags under a checksum. On strings of up to 2 ^ 24 bytes, unseal takes exactly such a record under the
name that it is given, if the name ends with the number of the record's party. -/
def TagsAtRest : Prop := ∀ nm : Std.Array U8 129#usize,
  (∀ x, KeptOk x → dealt.NewStored.sealed x nm ⦃ y => bytes y.val.val = sealed (bytes nm.val ++ keptBytes x) ⦄) ∧
  ∀ y : Slice U8, y.length ≤ 2 ^ 24 → dealt.NewStored.unseal y nm ⦃ out => match out with
    | .Ok x => KeptOk x ∧ nm.val[128]? = some x.party ∧ sealed (bytes nm.val ++ keptBytes x) = bytes y.val
    | .Err e => (e = .Malformed ∨ e = .BadTask) ∧
      ∀ x, KeptOk x → nm.val[128]? = some x.party → sealed (bytes nm.val ++ keptBytes x) ≠ bytes y.val ⦄
end Refine.GraupelReshare
