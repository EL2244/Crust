import Refine.RangeKeys.Proof.DecideKey
import Refine.RangeKeys.Proof.Hello
/-! # The unsigned forms of rounds 2 and 9 -/
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP

theorem unsigned : Unsigned := fun _ _ =>
  ⟨fun _ U pub req => ⟨fun x sh τ seed lasting hx => spec_mono (join_unsigned_spec U seed lasting pub req x sh τ hx) fun r hr => by
      cases r
      · exact ⟨hr.1, hr.2.1⟩
      · exact hr,
    to_sign_spec U, vouch_unsigned_spec U pub req⟩, fun id req rnd => ⟨join_then id req rnd, vouch_then id req rnd⟩⟩

end Refine.RangeKeys
