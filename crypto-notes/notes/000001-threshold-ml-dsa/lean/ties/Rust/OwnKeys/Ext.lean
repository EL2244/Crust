-- Written by code/translate.sh from the crate own-key-timelock. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.OwnKeys.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace own_key_timelock

/-- The calls that leave the translated code. -/
class Ext where
  /-- own_key_timelock::ext::keygen -/
  ext_keygen : Array Std.U8 64#usize → Result ((Array Std.U8 1568#usize) × (Array Std.U8 3168#usize))
  /-- own_key_timelock::ext::public_key -/
  ext_public_key : Array Std.U8 64#usize → Result (Array Std.U8 1568#usize)
  /-- own_key_timelock::ext::valid_key -/
  ext_valid_key : Array Std.U8 1568#usize → Result Bool
  /-- own_key_timelock::ext::encaps -/
  ext_encaps : Array Std.U8 1568#usize → Array Std.U8 32#usize → Result ((Array Std.U8 1568#usize) × (Array Std.U8 32#usize))
  /-- own_key_timelock::ext::decaps -/
  ext_decaps : Array Std.U8 3168#usize → Array Std.U8 1568#usize → Result (Array Std.U8 32#usize)
  /-- own_key_timelock::hash::context -/
  hash_context : Slice Std.U8 → Std.U64 → Result (Array Std.U8 64#usize)
  /-- own_key_timelock::hash::release -/
  hash_release : Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U64 → Result (Array Std.U8 32#usize)
  /-- own_key_timelock::hash::announce -/
  hash_announce : Array Std.U8 64#usize → Std.U64 → Array Std.U8 32#usize → Result (Array Std.U8 32#usize)
  /-- own_key_timelock::hash::seed -/
  hash_seed : Array Std.U8 64#usize → Array Std.U8 32#usize → Std.U64 → Array Std.U8 32#usize → Result (Array Std.U8 64#usize)
  /-- own_key_timelock::hash::table -/
  hash_table : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- own_key_timelock::hash::batch -/
  hash_batch : Slice Std.U8 → Result (Array Std.U8 64#usize)
  /-- own_key_timelock::hash::secret -/
  hash_secret : Array Std.U8 64#usize → Slice Std.U8 → Array Std.U8 32#usize → Array Std.U8 64#usize → Result (Array Std.U16 21#usize)
  /-- own_key_timelock::hash::expand -/
  hash_expand : Array Std.U8 64#usize → Array Std.U16 21#usize → Std.Usize → Result ((alloc.vec.Vec (Array Std.U16 21#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)))
  /-- own_key_timelock::hash::mask -/
  hash_mask : Array Std.U8 64#usize → Slice Std.U8 → Array Std.U16 21#usize → Result ((Array Std.U8 32#usize) × (Array Std.U8 64#usize))
  /-- own_key_timelock::hash::wrap -/
  hash_wrap : Array Std.U8 64#usize → Slice Std.U8 → Array Std.U8 32#usize → Array Std.U8 64#usize → Std.U64 → Array Std.U8 1568#usize → Array Std.U8 32#usize → Result ((Array Std.U16 21#usize) × (Array Std.U8 32#usize))

variable [X : Ext]

def _root_.own_key_timelock.ext.keygen := @X.ext_keygen

def _root_.own_key_timelock.ext.public_key := @X.ext_public_key

def _root_.own_key_timelock.ext.valid_key := @X.ext_valid_key

def _root_.own_key_timelock.ext.encaps := @X.ext_encaps

def _root_.own_key_timelock.ext.decaps := @X.ext_decaps

def _root_.own_key_timelock.hash.context := @X.hash_context

def _root_.own_key_timelock.hash.release := @X.hash_release

def _root_.own_key_timelock.hash.announce := @X.hash_announce

def _root_.own_key_timelock.hash.seed := @X.hash_seed

def _root_.own_key_timelock.hash.table := @X.hash_table

def _root_.own_key_timelock.hash.batch := @X.hash_batch

def _root_.own_key_timelock.hash.secret := @X.hash_secret

def _root_.own_key_timelock.hash.expand := @X.hash_expand

def _root_.own_key_timelock.hash.mask := @X.hash_mask

def _root_.own_key_timelock.hash.wrap := @X.hash_wrap

end own_key_timelock
