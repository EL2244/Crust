import Refine.GlazeJoined.Statement.Shape
/-! # The two starts as given functions -/
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze
open Glaze.Nonce (wideOf)

variable (reciprocal root : Start)
/-- The two calls return, and give these values. -/
def Answers [glaze.Ext] : Prop := ∀ a,
  key.start_reciprocal a ⦃ r => ((wideOf r)[·]) = reciprocal ((wideOf a)[·]) ⦄ ∧ key.start_root a ⦃ r => ((wideOf r)[·]) = root ((wideOf a)[·]) ⦄

end Refine.GlazeJoined
