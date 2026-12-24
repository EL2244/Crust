-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedRoom.Types
import Rust.GyreHelpedRoom.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped_room

variable [X : Room]

/-- [gyre_helped::shows::make_room]:
    Source: 'gyre-helped/src/shows.rs' -/
def _root_.gyre_helped_room.shows.make_room
  {T : Type} (coremarkerCopyInst : core.marker.Copy T) (zeroizeZeroizeInst :
  zeroize.Zeroize T) (list : alloc.vec.Vec T) (more : Std.Usize)
  (least : Std.Usize) :
  Result (alloc.vec.Vec T)
  := do
  let i ← alloc.vec.Vec.capacity Global list
  let i1 := alloc.vec.Vec.len list
  let i2 ← i - i1
  if i2 < more
  then
    let i3 := alloc.vec.Vec.len list
    let i4 ← i3 + more
    let i5 ← core.cmp.Ord.max.trait_default core.cmp.OrdUsize least i4
    let wider := alloc.vec.Vec.with_capacity T i5
    let s := alloc.vec.Vec.deref list
    let wider1 ←
      alloc.vec.Vec.extend_from_slice coremarkerCopyInst.cloneInst wider s
    let _ ← alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize zeroizeZeroizeInst list
    ok wider1
  else ok list

end gyre_helped_room
