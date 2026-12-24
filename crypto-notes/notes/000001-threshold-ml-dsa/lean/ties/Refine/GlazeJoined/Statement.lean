import Refine.GlazeJoined.Statement.Rules
import Refine.GlazeJoined.Statement.Complete
import Refine.GlazeJoined.Statement.Nonce
import Refine.GlazeJoined.Statement.Chain
import Refine.GlazeJoined.Statement.ModelMore
import Refine.GlazeJoined.Statement.Numbers
import Refine.GlazeJoined.Statement.PoolMet
import Refine.GlazeJoined.Statement.PoolModel
/-! # The crate glaze-joined computes the joined form of Glaze

The claims hold the translated crate to a text of specs/glaze-joined.md on bytes, in the plain kind at 192 and 228 bits (the levels of specs/glaze-joined-forms.md) and on pools by kinds. Values, Argument
and Relation are the text of the two proofs, Rows and Steer that of rows and steering, Steps that of signer and coordinator, Keys that of lists, deal and load,
and Program and Pool that of a pool. Model, ModelMore, PoolModel, PoolMet and Numbers join parts of the text to Glaze/Joined. The text claims no game, and no bound of a
game reaches the code.

The claims hold for all values of the class Ext, with the laws that they name. Outside: the compiler, the translators, the models of the standard library and
those of the crates below, an allocator that never refuses, debug assertions, timing and the wiping of stack and dropped values.
Outside too are the bound, late and tossed forms, keys on a grid and pools on squares, whose steps are fields of Ext that no claim reaches.
The pointer to a map that a design supplies has a model by hand (Rust/MoulinMPC/Models).
The translation reads the crates under cfg(lean), where the wiped box of moulin-mpc is Box, some wiped working copies are plain values and make_room in blocks.rs is left out.
No claim shows that a draw by rejection ends on cSHAKE256, so no run to the end of a pool or to Answer is shown. No claim is on secrecy, or on names and
fresh bytes being new. -/
namespace Refine.GlazeJoined
def Argues : Prop := Forms ∧ Verifies ∧ Commits ∧ Proves ∧ KeyBlocks ∧ Placed ∧ Lengths
def Complete : Prop := Completes ∧ KeyCompletes
def Steering : Prop := RowsHold ∧ Steers ∧ Picks ∧ Installs ∧ Rotates
def Keyed : Prop := Lists ∧ Entries ∧ Deals ∧ Checks ∧ Loads ∧ Groups ∧ InRange
def Pooling : Prop := (∀ [glaze_joined.Ext], Pooled.Places ∧ Pooled.Meet ∧ Pooled.Requests ∧ Pooled.Pools) ∧ Pooled.Cancels
def Lattice : Prop := Pooled.Seats ∧ ∀ [glaze_joined.Ext], Pooled.Boxed ∧ Pooled.Expands
def Signing : Prop := Nonces ∧ Signs ∧ Coordinates ∧ Chains
def Ruled : Prop := Once ∧ Spent ∧ Gates ∧ Adds ∧ Accepted
def Modelled : Prop := Model.Rows ∧ Model.Checks ∧ Model.Laws ∧ Model.Spreads ∧ Model.Mixes ∧ Model.Solves ∧ Model.Leaves ∧ Model.Steers ∧
  Pooled.AsModel ∧ Pooled.Composed ∧ (∀ [glaze_joined.Ext], Pooled.InGame) ∧ Numeric.Sizes ∧ Numeric.Coin ∧ Numeric.Printed
end Refine.GlazeJoined
