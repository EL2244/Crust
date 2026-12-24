import Rust.GyreHelpedBatch.Models
import Rust.GyreHelpedRoom.Funs
/-! # The move of a list to a larger buffer

The translation of the batches models `make_room` by hand. Here its body is translated, with the capacity as an outside call. -/
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result

/-- **Making room.** For any capacity that holds the list, and items that copy to themselves and can be cleared, the translated call is
the model, also where the new length overflows. -/
def Rooms : Prop := ∀ [X : gyre_helped_room.Room] {T : Type} (c : core.marker.Copy T) (z : zeroize.Zeroize T) (v : alloc.vec.Vec T)
  (more least : Usize), X.capacity v ⦃ n => v.val.length ≤ n.val ⦄ → (∀ x, c.cloneInst.clone x = ok x) → (∀ x, z.zeroize x ⦃ _ => True ⦄) →
  gyre_helped_room.shows.make_room c z v more least = gyre_helped.shows.make_room c z v more least
end Refine.GyreHelpedBatch
