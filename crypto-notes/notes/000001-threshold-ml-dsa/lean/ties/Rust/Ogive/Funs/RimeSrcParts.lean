-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [rime::parts::gaussian]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.gaussian
  (set : Std.U8) (shape : gauss.Shape) (key : Array Std.U8 32#usize)
  (purpose : Std.U8) (label : Array Std.U8 64#usize) :
  Result (rime.parts.Vector × Bool)
  := do
  let l ← rime.parts.level set
  let (x, good) ← rime.sample.gaussian l shape key purpose label
  ok (x, good)

/-- [rime::parts::f]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.f
  (key : Array Std.U8 32#usize) (purpose : Std.U8) (first : Std.U32)
  (label : Array Std.U8 64#usize) (out : Slice (Array Std.U8 136#usize)) :
  Result (Slice (Array Std.U8 136#usize))
  := do
  let i := Slice.len out
  let w ← rime.hash.f key purpose first i label
  let s := alloc.vec.Vec.deref w
  core.slice.Slice.copy_from_slice (Array.Insts.CoreMarkerCopy 136#usize
    core.marker.CopyU8) out s

/-- [rime::parts::message_hash]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.message_hash
  (tr : Array Std.U8 64#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let i := Slice.len ctx
  if i <= 255#usize
  then let a ← rime.frame.message_hash tr ctx msg
       ok (some a)
  else ok none

/-- [rime::parts::bounded]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.bounded
  (set : Std.U8) (key : Array Std.U8 32#usize) (label : Array Std.U8 64#usize)
  :
  Result (rime.parts.Vector × Bool)
  := do
  let l ← rime.parts.level set
  let (x, good) ← rime.sample.bounded l key label
  ok (x, good)

/-- [rime::parts::expand_a]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.expand_a
  (set : Std.U8) (rho : Array Std.U8 32#usize) : Result rime.parts.Matrix := do
  let l ← rime.parts.level set
  let m ← rime.fips.expand_a l rho
  ok m

/-- [rime::parts::steering]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.steering
  (a : rime.parts.Matrix) (t0 : Slice (Array Std.I32 256#usize)) :
  Result rime.parts.Steering
  := do
  let t ← rime.steer.table a t0
  ok t

/-- [rime::parts::steer]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.steer
  (set : Std.U8) (t : rime.parts.Steering) (hid : Std.U64)
  (mu : Array Std.U8 64#usize) (w : Slice (Array Std.I32 256#usize)) :
  Result (Option rime.parts.Pick)
  := do
  let level ← rime.parts.level set
  let o ← rime.steer.steer level t hid level.filter 8#usize mu w
  match o with
  | none => ok none
  | some p =>
    ok (some { shift := p.shift, w1 := p.w1, ctilde := p.ctilde, c := p.c })

/-- [rime::parts::offset]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.offset
  (set : Std.U8) (shift : Std.U32) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let l ← rime.parts.level set
  rime.steer.offset l shift

/-- [rime::parts::verify_stock]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.verify_stock
  (set : mldsa.params.Set) (pk : Slice Std.U8) (ctx : Slice Std.U8)
  (msg : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  rime.ext.verify_stock set pk ctx msg sig

/-- [rime::parts::identity]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.identity
  (seed : Array Std.U8 32#usize) : Result (alloc.vec.Vec Std.U8) := do
  rime.ext.identity seed

/-- [rime::parts::sign]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.sign
  (seed : Array Std.U8 32#usize) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  rime.ext.sign seed ctx msg rnd

/-- [rime::parts::verify]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.verify
  (vk : Slice Std.U8) (ctx : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  rime.ext.verify vk ctx msg sig

/-- [rime::parts::kem_public]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.kem_public
  (dz : Array Std.U8 64#usize) : Result (alloc.vec.Vec Std.U8) := do
  rime.ext.kem_public dz

/-- [rime::parts::kem_valid]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.kem_valid (ek : Slice Std.U8) : Result Bool := do
  rime.ext.kem_valid ek

/-- [rime::parts::encaps]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.encaps
  (ek : Slice Std.U8) (coins : Array Std.U8 32#usize)
  (key : Array Std.U8 32#usize) :
  Result ((alloc.vec.Vec Std.U8) × (Array Std.U8 32#usize))
  := do
  let (ct1, shared) ← rime.ext.encaps ek coins
  ok (ct1, shared)

/-- [rime::parts::decaps]:
    Source: 'rime/src/parts.rs' -/
def _root_.ogive.rime.parts.decaps
  (dz : Array Std.U8 64#usize) (ct1 : Slice Std.U8)
  (key : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  rime.ext.decaps dz ct1

end ogive
