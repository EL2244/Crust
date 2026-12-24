import Refine.MoulinUnaided.Statement.Stored
import Refine.MoulinCore.Statement.Readings.Fips
/-! # The signature on a key file -/
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Common _root_.Moulin Rust moulin_unaided moulin_mpc

/-- The call accepts just the bytes that decode to a signature of this key on the key file of the sharing with this
committee, order and name. -/
def KeyFile [Ext] : Prop := ∀ H g G c (o : U64) n (y : Slice U8), Reads H → GroupIs g G →
  share.GroupKey.accepts_key_file g c o n y ⦃ r => r = true ↔ ∃ s ∈ Refine.Moulin.sigOf (bytes y.val), Gives H (verify call G.pk
    (Group.keyFile calls { G with committee := bytes c.val, title := bytes n.val } (le 8 o.val)) s) True ⦄
end Refine.MoulinUnaided.Wire
