-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Nunatak.Types
import Rust.Nunatak.Ext
import Rust.Nunatak.Funs.Field
import Rust.Nunatak.Funs.Params
import Rust.Nunatak.Funs.Tags
import Rust.Nunatak.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

variable [X : Ext]

/-- [nunatak::online::WIDE]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible] def _root_.nunatak.online.WIDE : Std.U32 := 23#u32

/-- [nunatak::online::NIBBLE]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible] def _root_.nunatak.online.NIBBLE : Std.U32 := 4#u32

/-- [nunatak::online::DITHER_BITS]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible] def _root_.nunatak.online.DITHER_BITS : Std.U32 := 3#u32

/-- [nunatak::online::MASK_BITS]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible] def _root_.nunatak.online.MASK_BITS : Std.U32 := 9#u32

/-- [nunatak::online::MAC_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible] def _root_.nunatak.online.MAC_BYTES : Std.Usize := 32#usize

/-- [nunatak::online::ETA_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.ETA_BYTES : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize online.NIBBLE)
  let i1 ← params.COMMIT_LEN * i
  i1 / 8#usize

/-- [nunatak::online::NONCE_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.NONCE_BYTES : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize online.WIDE)
  let i1 ← params.NONCE_LEN * i
  i1 / 8#usize

/-- [nunatak::online::COMMIT_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.COMMIT_BYTES : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize online.WIDE)
  let i1 ← params.COMMIT_LEN * i
  i1 / 8#usize

/-- [nunatak::online::TOP_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.TOP_BYTES : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize params.EARLY_BITS)
  let i1 ← params.COMMIT_LEN * i
  i1 / 8#usize

/-- [nunatak::online::LOW_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.LOW_BYTES : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize params.LATE_BITS)
  let i1 ← params.COMMIT_LEN * i
  i1 / 8#usize

/-- [nunatak::online::DITHER_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.DITHER_BYTES : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize online.DITHER_BITS)
  let i1 ← params.NONCE_LEN * i
  i1 / 8#usize

/-- [nunatak::online::MASK_BYTES]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.MASK_BYTES : Result Std.Usize := do
  let i ← lift (UScalar.cast .Usize online.MASK_BITS)
  let i1 ← params.NONCE_LEN * i
  i1 / 8#usize

/-- [nunatak::online::LAST_TOP]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.LAST_TOP : Result Std.U32 := do
  let i ← mldsa.ring.Q - 1#u32
  i >>> params.LATE_BITS

/-- [nunatak::online::MESSAGE_1]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.MESSAGE_1 : Result Std.Usize := do
  let i ← online.ETA_BYTES
  let i1 ← i + tags.FIELD_BYTES
  i1 + online.MAC_BYTES

/-- [nunatak::online::MESSAGE_2]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.MESSAGE_2 : Result Std.Usize := do
  let i ← online.ETA_BYTES
  let i1 ← i + tags.FIELD_BYTES
  let i2 ← online.TOP_BYTES
  let i3 ← i1 + i2
  i3 + online.MAC_BYTES

/-- [nunatak::online::MESSAGE_3]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.MESSAGE_3 : Result Std.Usize := do
  let i ← online.COMMIT_BYTES
  let i1 ← online.NONCE_BYTES
  let i2 ← i + i1
  let i3 ← tags.TAG_BYTES
  let i4 ← i2 + i3
  i4 + online.MAC_BYTES

/-- [nunatak::online::RELEASE]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.RELEASE : Result Std.Usize := do
  let i ← online.LOW_BYTES
  let i1 ← 1#usize + i
  let i2 ← online.NONCE_BYTES
  let i3 ← i1 + i2
  let i4 ← tags.TAG_BYTES
  let i5 ← i3 + i4
  let i6 ← online.DITHER_BYTES
  let i7 ← i5 + i6
  let i8 ← online.MASK_BYTES
  let i9 ← i7 + i8
  i9 + online.MAC_BYTES

/-- [nunatak::online::REJECT]
    Source: 'nunatak/src/online.rs' -/
@[global_simps, irreducible]
def _root_.nunatak.online.REJECT : Result Std.Usize := 1#usize + online.MAC_BYTES

/-- [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::KeyHeld}::drop]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.KeyHeld.Insts.CoreOpsDropDrop.drop
  (self : online.KeyHeld) : Result online.KeyHeld := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own1
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.own2
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.common1
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.common2
  ok { self with own1 := v, own2 := v1, common1 := v2, common2 := v3 }

/-- Trait implementation: [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::KeyHeld}]
    Source: 'nunatak/src/online.rs' -/
@[reducible]
def _root_.nunatak.online.KeyHeld.Insts.CoreOpsDropDrop : core.ops.drop.Drop online.KeyHeld
  := {
  drop := online.KeyHeld.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::BatchHeld}::drop]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.BatchHeld.Insts.CoreOpsDropDrop.drop
  (self : online.BatchHeld) : Result online.BatchHeld := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.key_tags
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      9#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      self.key_masks
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.mac_key
  ok { self with key_tags := v, key_masks := v1, mac_key := a }

/-- Trait implementation: [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::BatchHeld}]
    Source: 'nunatak/src/online.rs' -/
@[reducible]
def _root_.nunatak.online.BatchHeld.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  online.BatchHeld := {
  drop := online.BatchHeld.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::Held}::drop]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.Held.Insts.CoreOpsDropDrop.drop
  (self : online.Held) : Result online.Held := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.xi
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.dither
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) self.mask
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.rounding
  let a3 ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.xi2
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.eta
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.masked
  let (g, g1) := self.eta_key
  let g2 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g
  let g3 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes g1
  let a4 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.nonce_mask
  let a5 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.commit_mask
  let g4 ←
    zeroize.Zeroize.Blanket.zeroize field.Gf256.Insts.ZeroizeDefaultIsZeroes
      self.eta_tag
  let a6 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.nonce_tag
  let a7 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.commit_tag
  ok
    {
      self
        with
        xi := a,
        dither := a1,
        mask := a2,
        rounding := v,
        xi2 := a3,
        eta := v1,
        masked := v2,
        eta_tag := g4,
        nonce_tag := a6,
        commit_tag := a7,
        eta_key := (g2, g3),
        nonce_mask := a4,
        commit_mask := a5
    }

/-- Trait implementation: [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::Held}]
    Source: 'nunatak/src/online.rs' -/
@[reducible]
def _root_.nunatak.online.Held.Insts.CoreOpsDropDrop : core.ops.drop.Drop online.Held := {
  drop := online.Held.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::Transcript}::drop]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.Transcript.Insts.CoreOpsDropDrop.drop
  (self : online.Transcript) : Result online.Transcript := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.bytes
  ok { bytes := v }

/-- [nunatak::online::{nunatak::online::Attempt}::matches]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.Attempt.matches
  (self : online.Attempt) (key : online.KeyHeld) (batch : online.BatchHeld) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.sid
      batch.sid
  if b
  then
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.tr
      key.pk.tr
  else ok false

/-- [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::Responses}::drop]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.Responses.Insts.CoreOpsDropDrop.drop
  (self : online.Responses) : Result online.Responses := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.nonce
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) self.commit
  ok { nonce := a, commit := a1 }

/-- Trait implementation: [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::Responses}]
    Source: 'nunatak/src/online.rs' -/
@[reducible]
def _root_.nunatak.online.Responses.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  online.Responses := {
  drop := online.Responses.Insts.CoreOpsDropDrop.drop
}

/-- Trait implementation: [nunatak::online::{impl core::ops::drop::Drop for nunatak::online::Transcript}]
    Source: 'nunatak/src/online.rs' -/
@[reducible]
def _root_.nunatak.online.Transcript.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  online.Transcript := {
  drop := online.Transcript.Insts.CoreOpsDropDrop.drop
}

/-- [nunatak::online::transcript]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.transcript
  (sid : Array Std.U8 64#usize) (attempt : Std.U32) (formatted : Slice Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len formatted
  let i1 ← 76#usize + i
  let i2 ← online.MESSAGE_1
  let i3 ← i1 + i2
  let i4 ← online.MESSAGE_2
  let i5 ← i3 + i4
  let i6 ← online.MESSAGE_3
  let i7 ← i5 + i6
  let i8 ← online.RELEASE
  let i9 ← i7 + i8
  let t := alloc.vec.Vec.with_capacity Std.U8 i9
  let s ← lift (Array.to_slice sid)
  let t1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 t s
  let a ← lift (core.num.U32.to_le_bytes attempt)
  let s1 ← lift (Array.to_slice a)
  let t2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 t1 s1
  let i10 := Slice.len formatted
  let i11 ← lift (UScalar.cast .U64 i10)
  let a1 ← lift (core.num.U64.to_le_bytes i11)
  let s2 ← lift (Array.to_slice a1)
  let t3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 t2 s2
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 t3 formatted

/-- [nunatak::online::{nunatak::online::Transcript}::new]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.Transcript.new
  (sid : Array Std.U8 64#usize) (attempt : Std.U32) (formatted : Slice Std.U8)
  :
  Result online.Transcript
  := do
  let v ← online.transcript sid attempt formatted
  ok { bytes := v }

/-- [nunatak::online::mac]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.mac
  (key : Array Std.U8 32#usize) (step : Std.U8) (transcript : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let i ← 48#u8 + step
  let label ←
    Array.update
      (Array.make 14#usize [
         110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8, 115#u8,
         105#u8, 103#u8, 110#u8, 45#u8, 48#u8
         ] : Array Std.U8 14#usize) 13#usize i
  let s ← lift (Array.to_slice label)
  hash.mac key s transcript

/-- [nunatak::online::{nunatak::online::Transcript}::send]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.Transcript.send
  (self : online.Transcript) (key : Array Std.U8 32#usize) (step : Std.U8)
  (body : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × online.Transcript)
  := do
  let s := alloc.vec.Vec.deref body
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.bytes s
  let s1 := alloc.vec.Vec.deref v
  let tag ← online.mac key step s1
  let s2 ← lift (Array.to_slice tag)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s2
  let s3 ← lift (Array.to_slice tag)
  let body1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body s3
  ok (body1, { bytes := v1 })

/-- [nunatak::online::same_mac]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.same_mac_loop.body
  (expected : Array Std.U8 32#usize) (got : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (d : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some i =>
    let i1 ← Array.index_usize expected i
    let i2 ← Slice.index_usize got i
    let i3 ← lift (i1 ^^^ i2)
    let d1 ← lift (d ||| i3)
    ok (cont (iter1, d1))

/-- [nunatak::online::same_mac]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.same_mac_loop
  (iter : core.ops.range.Range Std.Usize) (expected : Array Std.U8 32#usize)
  (got : Slice Std.U8) (d : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, d1) => online.same_mac_loop.body expected got iter1 d1)
    (iter, d)

/-- [nunatak::online::same_mac]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.same_mac
  (expected : Array Std.U8 32#usize) (got : Slice Std.U8) : Result Bool := do
  let d ←
    online.same_mac_loop { start := 0#usize, «end» := online.MAC_BYTES }
      expected got 0#u8
  ct.open core.core.marker.CopyBool (d = 0#u8)

/-- [nunatak::online::{nunatak::online::Transcript}::take]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.Transcript.take
  (self : online.Transcript) (key : Array Std.U8 32#usize) (step : Std.U8)
  (message : Slice Std.U8) :
  Result (Bool × online.Transcript)
  := do
  let i := Slice.len message
  let body ← i - online.MAC_BYTES
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) message { «end» := body }
  let v ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.bytes s
  let s1 := alloc.vec.Vec.deref v
  let tag ← online.mac key step s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
      { start := body }
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s2
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) message
      { start := body }
  let b ← online.same_mac tag s3
  ok (b, { bytes := v1 })

/-- [nunatak::online::pack]: loop body 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.pack_loop0_loop0.body
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
    ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  if «have» >= 8#u32
  then
    let i ← lift (UScalar.cast .U8 held)
    let out1 ← alloc.vec.Vec.push out i
    let held1 ← held >>> 8#i32
    let have1 ← «have» - 8#u32
    ok (cont (out1, held1, have1))
  else ok (done (out, held, «have»))

/-- [nunatak::online::pack]: loop 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.pack_loop0_loop0
  (out : alloc.vec.Vec Std.U8) (held : Std.U64) («have» : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (out1, held1, have1) => online.pack_loop0_loop0.body out1 held1 have1)
    (out, held, «have»)

/-- [nunatak::online::pack]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.pack_loop0.body
  (values : Slice Std.U32) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (held : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.U32) ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, held, «have»))
  | some i =>
    let i1 ← Slice.index_usize values i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 <<< «have»
    let held1 ← lift (held ||| i3)
    let have1 ← «have» + bits
    let (out1, held2, have2) ← online.pack_loop0_loop0 out held1 have1
    ok (cont (iter1, out1, held2, have2))

/-- [nunatak::online::pack]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.pack_loop0
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U32)
  (bits : Std.U32) (out : alloc.vec.Vec Std.U8) (held : Std.U64)
  («have» : Std.U32) :
  Result ((alloc.vec.Vec Std.U8) × Std.U64 × Std.U32)
  := do
  loop
    (fun (iter1, out1, held1, have1) => online.pack_loop0.body values bits
      iter1 out1 held1 have1)
    (iter, out, held, «have»)

/-- [nunatak::online::pack]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.pack
  (values : Slice Std.U32) (bits : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len values
  let (out1, held, «have») ←
    online.pack_loop0 { start := 0#usize, «end» := i } values bits out 0#u64
      0#u32
  if «have» > 0#u32
  then let i1 ← lift (UScalar.cast .U8 held)
       alloc.vec.Vec.push out1 i1
  else ok out1

/-- [nunatak::online::widen]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.widen_loop.body
  (v : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i2 ← lift (UScalar.cast .U32 i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak::online::widen]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.widen_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U8)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => online.widen_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak::online::widen]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.widen (v : Slice Std.U8) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len v
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len v
  online.widen_loop { start := 0#usize, «end» := i1 } v out

/-- [nunatak::online::hash_mu]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.hash_mu
  (key : online.KeyHeld) (formatted : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  mldsa.hash.mu_internal key.pk.tr formatted

/-- [nunatak::online::fits]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.fits_loop.body
  (held : online.Held) (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    if ok1
    then
      let v ← Array.index_usize held.xi i
      let i1 := alloc.vec.Vec.len v
      if i1 = params.NONCE_LEN
      then
        let v1 ← Array.index_usize held.dither i
        let i2 := alloc.vec.Vec.len v1
        if i2 = params.NONCE_LEN
        then
          let v2 ← Array.index_usize held.mask i
          let i3 := alloc.vec.Vec.len v2
          if i3 = params.NONCE_LEN
          then
            let v3 ← Array.index_usize held.xi2 i
            let i4 := alloc.vec.Vec.len v3
            ok (cont (iter1, i4 = params.COMMIT_LEN))
          else ok (cont (iter1, false))
        else ok (cont (iter1, false))
      else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [nunatak::online::fits]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.fits_loop
  (iter : core.ops.range.Range Std.Usize) (held : online.Held) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => online.fits_loop.body held iter1 ok2)
    (iter, ok1)

/-- [nunatak::online::fits]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.fits
  (key : online.KeyHeld) (batch : online.BatchHeld) (held : online.Held) :
  Result Bool
  := do
  let b ←
    mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq key.pk.set
      mldsa.params.Set.MlDsa65
  let (held1, ok1) ←
    if b
    then
      let i := alloc.vec.Vec.len key.own1
      if i = params.NONCE_LEN
      then
        let i1 := alloc.vec.Vec.len key.common1
        if i1 = params.NONCE_LEN
        then
          let i2 := alloc.vec.Vec.len key.own2
          if i2 = params.COMMIT_LEN
          then
            let i3 := alloc.vec.Vec.len key.common2
            if i3 = params.COMMIT_LEN
            then
              let i4 := alloc.vec.Vec.len key.t0
              if i4 = params.COMMIT_LEN
              then
                let i5 := alloc.vec.Vec.len batch.key_tags
                if i5 = tags.KEY_TAGS
                then
                  let i6 := alloc.vec.Vec.len batch.key_masks
                  if i6 = tags.KEY_TAGS
                  then
                    do
                    let i7 := alloc.vec.Vec.len held.rounding
                    let b1 : Bool ←
                      if i7 = params.NONCE_LEN
                      then
                        let i8 := alloc.vec.Vec.len held.eta
                        if i8 = params.COMMIT_LEN
                        then
                          let i9 := alloc.vec.Vec.len held.masked
                          ok (i9 = params.COMMIT_LEN)
                        else ok false
                      else ok false
                    ok (held, b1)
                  else ok (held, false)
                else ok (held, false)
              else ok (held, false)
            else ok (held, false)
          else ok (held, false)
        else ok (held, false)
      else ok (held, false)
    else ok (held, false)
  online.fits_loop { start := 0#usize, «end» := 2#usize } held1 ok1

/-- [nunatak::online::start]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.start
  (key : online.KeyHeld) (batch : online.BatchHeld) (held : online.Held)
  (formatted : Slice Std.U8) :
  Result (core.result.Result (online.Started × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← online.fits key batch held
  if b
  then
    let mu ← online.hash_mu key formatted
    let log ← online.Transcript.new batch.sid held.attempt formatted
    let i ← online.MESSAGE_1
    let body := alloc.vec.Vec.with_capacity Std.U8 i
    let s := alloc.vec.Vec.deref held.eta
    let v ← online.widen s
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v1
    let body1 ← online.pack s1 online.NIBBLE body
    let a ← tags.field_bytes held.eta_tag
    let s2 ← lift (Array.to_slice a)
    let body2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s2
    let (message, log1) ← online.Transcript.send log batch.mac_key 1#u8 body2
    ok (core.result.Result.Ok
      ({ «at» := { sid := batch.sid, tr := key.pk.tr, log := log1, held }, mu },
      message))
  else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::online::check_start]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.check_start
  (mac_key : Array Std.U8 32#usize) (sid : Array Std.U8 64#usize)
  (attempt : Std.U32) (formatted : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len message
  let i1 ← online.MESSAGE_1
  if i != i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let log ← online.Transcript.new sid attempt formatted
    let (b, _) ← online.Transcript.take log mac_key 1#u8 message
    if b
    then ok (core.result.Result.Ok ())
    else ok (core.result.Result.Err Abort.Mac)

/-- [nunatak::online::unpack]: loop body 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.unpack_loop0_loop0.body
  (bytes : Slice Std.U8) (bits : Std.U32) («at» : Std.Usize) (held : Std.U64)
  («have» : Std.U32) :
  Result (ControlFlow (Std.Usize × Std.U64 × Std.U32) (Std.Usize × Std.U64 ×
    Std.U32))
  := do
  if «have» < bits
  then
    let i ← Slice.index_usize bytes «at»
    let i1 ← lift (UScalar.cast .U64 i)
    let i2 ← i1 <<< «have»
    let held1 ← lift (held ||| i2)
    let at1 ← «at» + 1#usize
    let have1 ← «have» + 8#u32
    ok (cont (at1, held1, have1))
  else ok (done («at», held, «have»))

/-- [nunatak::online::unpack]: loop 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.unpack_loop0_loop0
  (bytes : Slice Std.U8) (bits : Std.U32) («at» : Std.Usize) (held : Std.U64)
  («have» : Std.U32) :
  Result (Std.Usize × Std.U64 × Std.U32)
  := do
  loop
    (fun (at1, held1, have1) => online.unpack_loop0_loop0.body bytes bits at1
      held1 have1)
    («at», held, «have»)

/-- [nunatak::online::unpack]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.unpack_loop0.body
  (bytes : Slice Std.U8) (bits : Std.U32) (mask : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  («at» : Std.Usize) (held : Std.U64) («have» : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.Usize × Std.U64 × Std.U32) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let (at1, held1, have1) ←
      online.unpack_loop0_loop0 bytes bits «at» held «have»
    let i ← lift (held1 &&& mask)
    let i1 ← lift (UScalar.cast .U32 i)
    let out1 ← alloc.vec.Vec.push out i1
    let held2 ← held1 >>> bits
    let have2 ← have1 - bits
    ok (cont (iter1, out1, at1, held2, have2))

/-- [nunatak::online::unpack]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.unpack_loop0
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (bits : Std.U32) (out : alloc.vec.Vec Std.U32) (mask : Std.U64)
  («at» : Std.Usize) (held : Std.U64) («have» : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, at1, held1, have1) => online.unpack_loop0.body bytes
      bits mask iter1 out1 at1 held1 have1)
    (iter, out, «at», held, «have»)

/-- [nunatak::online::unpack]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.unpack
  (bytes : Slice Std.U8) («from» : Std.Usize) (count : Std.Usize)
  (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U32 count
  let i ← 1#u64 <<< bits
  let mask ← i - 1#u64
  online.unpack_loop0 { start := 0#usize, «end» := count } bytes bits out mask
    «from» 0#u64 0#u32

/-- [nunatak::online::tops]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.tops_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let i2 ← i1 >>> params.LATE_BITS
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak::online::tops]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.tops_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => online.tops_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak::online::tops]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.tops (v : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len v
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len v
  online.tops_loop { start := 0#usize, «end» := i1 } v out

/-- [nunatak::online::shifted]: loop body 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.shifted_loop0_loop0.body
  (s : Slice Std.U32) (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (part : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize s i1
    let a ← Array.update part j i2
    ok (cont (iter1, a))

/-- [nunatak::online::shifted]: loop 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.shifted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice Std.U32) (p : Std.Usize)
  (part : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, part1) => online.shifted_loop0_loop0.body s p iter1 part1)
    (iter, part)

/-- [nunatak::online::shifted]: loop body 2:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.shifted_loop0_loop1.body
  (xi : Slice Std.U32) (f : Std.U32) (p : Std.Usize)
  (cs : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let i2 ← Slice.index_usize xi i1
    let i3 ← Array.index_usize cs j
    let i4 ← mldsa.ring.mul f i3
    let i5 ← mldsa.ring.add i2 i4
    let i6 ← 256#usize * p
    let i7 ← i6 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i7
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [nunatak::online::shifted]: loop 2:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.shifted_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (xi : Slice Std.U32) (f : Std.U32)
  (out : alloc.vec.Vec Std.U32) (p : Std.Usize) (cs : Array Std.U32 256#usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => online.shifted_loop0_loop1.body xi f p cs iter1 out1)
    (iter, out)

/-- [nunatak::online::shifted]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.shifted_loop0.body
  (c_hat : Array Std.U32 256#usize) (xi : Slice Std.U32) (s : Slice Std.U32)
  (f : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let part := Array.repeat 256#usize 0#u32
    let part1 ←
      online.shifted_loop0_loop0 { start := 0#usize, «end» := 256#usize } s p
        part
    let part2 ← mldsa.ring.ntt part1
    let cs ← mldsa.ring.multiply_out c_hat part2
    let out1 ←
      online.shifted_loop0_loop1 { start := 0#usize, «end» := 256#usize } xi f
        out p cs
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) part2
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes) cs
    ok (cont (iter1, out1))

/-- [nunatak::online::shifted]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.shifted_loop0
  (iter : core.ops.range.Range Std.Usize) (c_hat : Array Std.U32 256#usize)
  (xi : Slice Std.U32) (s : Slice Std.U32) (f : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => online.shifted_loop0.body c_hat xi s f iter1 out1)
    (iter, out)

/-- [nunatak::online::shifted]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.shifted
  (c_hat : Array Std.U32 256#usize) (xi : Slice Std.U32) (s : Slice Std.U32)
  (f : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len xi
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len xi
  let i2 ← i1 / 256#usize
  online.shifted_loop0 { start := 0#usize, «end» := i2 } c_hat xi s f out

/-- [nunatak::online::responses]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.responses
  (key : online.KeyHeld) (held : online.Held) (c_hat : Array Std.U32 256#usize)
  :
  Result online.Responses
  := do
  let v ← Array.index_usize held.xi 0#usize
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref key.own1
  let v1 ← online.shifted c_hat s s1 8#u32
  let v2 ← Array.index_usize held.xi 1#usize
  let s2 := alloc.vec.Vec.deref v2
  let s3 := alloc.vec.Vec.deref key.common1
  let v3 ← online.shifted c_hat s2 s3 8#u32
  let v4 ← Array.index_usize held.xi2 0#usize
  let s4 := alloc.vec.Vec.deref v4
  let s5 := alloc.vec.Vec.deref key.own2
  let i ← mldsa.ring.Q - 16#u32
  let v5 ← online.shifted c_hat s4 s5 i
  let v6 ← Array.index_usize held.xi2 1#usize
  let s6 := alloc.vec.Vec.deref v6
  let s7 := alloc.vec.Vec.deref key.common2
  let i1 ← mldsa.ring.Q - 16#u32
  let v7 ← online.shifted c_hat s6 s7 i1
  ok
    {
      nonce := (Array.make 2#usize [ v1, v3 ]),
      commit := (Array.make 2#usize [ v5, v7 ])
    }

/-- [nunatak::online::transform]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.transform
  (c : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  mldsa.ring.ntt c

/-- [nunatak::online::rows]: loop body 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.rows_loop0_loop0.body
  (v : Slice Std.U32) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 256#usize * r
    let i1 ← i + j
    let i2 ← Slice.index_usize v i1
    let (a, index_mut_back) ← Array.index_mut_usize out r
    let a1 ← Array.update a j i2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak::online::rows]: loop 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.rows_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 8#usize) (r : Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => online.rows_loop0_loop0.body v r iter1 out1)
    (iter, out)

/-- [nunatak::online::rows]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.rows_loop0.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 8#usize)) (Array (Array Std.U32 256#usize) 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let out1 ←
      online.rows_loop0_loop0 { start := 0#usize, «end» := 256#usize } v out r
    ok (cont (iter1, out1))

/-- [nunatak::online::rows]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.rows_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 8#usize) :
  Result (Array (Array Std.U32 256#usize) 8#usize)
  := do
  loop
    (fun (iter1, out1) => online.rows_loop0.body v iter1 out1)
    (iter, out)

/-- [nunatak::online::rows]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.rows
  (v : Slice Std.U32) : Result (Array (Array Std.U32 256#usize) 8#usize) := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 8#usize a
  let i ← params.COMMIT_LEN / 256#usize
  online.rows_loop0 { start := 0#usize, «end» := i } v out

/-- [nunatak::online::challenge_of]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.challenge_of
  (mu : Array Std.U8 64#usize) (w1 : Slice Std.U32) :
  Result ((Array Std.U8 64#usize) × (Array Std.U32 256#usize))
  := do
  let a ← online.rows w1
  let s ← lift (Array.to_slice a)
  let c_tilde ← mldsa.hash.commitment_hash mldsa.params.Set.MlDsa65 mu s
  let s1 ← lift (Array.to_slice c_tilde)
  let a1 ← mldsa.sample.challenge mldsa.params.Set.MlDsa65 s1
  ok (c_tilde, a1)

/-- [nunatak::online::unmask]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.unmask_loop.body
  (masked : Slice Std.U8) (eta : Slice Std.U8) (other : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (w1 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w1)
  | some i =>
    let i1 ← Slice.index_usize masked i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← Slice.index_usize eta i
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← lift (core.num.U32.wrapping_sub i2 i4)
    let i6 ← Slice.index_usize other i
    let i7 ← lift (core.num.U32.wrapping_sub i5 i6)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        w1 i
    let i8 ← lift (i7 &&& 15#u32)
    let w11 := index_mut_back i8
    ok (cont (iter1, w11))

/-- [nunatak::online::unmask]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.unmask_loop
  (iter : core.ops.range.Range Std.Usize) (masked : Slice Std.U8)
  (eta : Slice Std.U8) (other : Slice Std.U32) (w1 : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, w11) => online.unmask_loop.body masked eta other iter1 w11)
    (iter, w1)

/-- [nunatak::online::unmask]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.unmask
  (masked : Slice Std.U8) (eta : Slice Std.U8) (other : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let w1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let w11 ←
    online.unmask_loop { start := 0#usize, «end» := params.COMMIT_LEN } masked
      eta other w1
  let s := alloc.vec.Vec.deref w11
  ct.open_slice core.marker.CopyU32 s
  ok w11

/-- [nunatak::online::narrow]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.narrow_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i
    let i2 ← lift (UScalar.cast .U8 i1)
    let out1 := index_mut_back i2
    ok (cont (iter1, out1))

/-- [nunatak::online::narrow]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.narrow_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => online.narrow_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak::online::narrow]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.narrow (v : Slice Std.U32) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len v
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 := Slice.len v
  online.narrow_loop { start := 0#usize, «end» := i1 } v out

/-- [nunatak::online::eta_passes]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.eta_passes
  (delta : field.Gf256) (beta : field.Gf256) (eta : Slice Std.U32)
  (message : Slice Std.U8) :
  Result Bool
  := do
  let v ← online.narrow eta
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s := alloc.vec.Vec.deref v1
  let i ← online.ETA_BYTES
  let g ← tags.field_from message i
  tags.eta_matches delta beta s g

/-- [nunatak::online::answer]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.answer
  (key : online.KeyHeld) (batch : online.BatchHeld) (held : online.Held)
  (formatted : Slice Std.U8) (message : Slice Std.U8) :
  Result (core.result.Result (online.Answered × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← online.fits key batch held
  if b
  then
    let i := Slice.len message
    let i1 ← online.MESSAGE_1
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let log ← online.Transcript.new batch.sid held.attempt formatted
      let (b1, log1) ← online.Transcript.take log batch.mac_key 1#u8 message
      if b1
      then
        let other ←
          online.unpack message 0#usize params.COMMIT_LEN online.NIBBLE
        let (g, g1) := held.eta_key
        let s := alloc.vec.Vec.deref other
        let b2 ← online.eta_passes g g1 s message
        if b2
        then
          let s1 := alloc.vec.Vec.deref held.masked
          let s2 := alloc.vec.Vec.deref held.eta
          let s3 := alloc.vec.Vec.deref other
          let w1 ← online.unmask s1 s2 s3
          let a ← online.hash_mu key formatted
          let s4 := alloc.vec.Vec.deref w1
          let (_, c) ← online.challenge_of a s4
          let a1 ← online.transform c
          let own ← online.responses key held a1
          let i2 ← online.MESSAGE_2
          let body := alloc.vec.Vec.with_capacity Std.U8 i2
          let s5 := alloc.vec.Vec.deref held.eta
          let v ← online.widen s5
          let z ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
          let v1 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) z
          let s6 := alloc.vec.Vec.deref v1
          let body1 ← online.pack s6 online.NIBBLE body
          let a2 ← tags.field_bytes held.eta_tag
          let s7 ← lift (Array.to_slice a2)
          let body2 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 body1 s7
          let v2 ← Array.index_usize own.commit 0#usize
          let s8 := alloc.vec.Vec.deref v2
          let v3 ← online.tops s8
          let z1 ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
          let v4 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) z1
          let s9 := alloc.vec.Vec.deref v4
          let body3 ← online.pack s9 params.EARLY_BITS body2
          let (reply, log2) ←
            online.Transcript.send log1 batch.mac_key 2#u8 body3
          ok (core.result.Result.Ok
            ({
               «at» := { sid := batch.sid, tr := key.pk.tr, log := log2, held },
               c,
               w1,
               own
             }, reply))
        else ok (core.result.Result.Err Abort.Tag)
      else ok (core.result.Result.Err Abort.Mac)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::online::times_t0]: loop body 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.times_t0_loop0_loop0.body
  (key : online.KeyHeld) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (t : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (online.KeyHeld × (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (key, t))
  | some j =>
    let i ← 256#usize * r
    let i1 ← i + j
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        key.t0 i1
    let a ← Array.update t j i2
    ok (cont (iter1, a))

/-- [nunatak::online::times_t0]: loop 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.times_t0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (key : online.KeyHeld)
  (r : Std.Usize) (t : Array Std.U32 256#usize) :
  Result (online.KeyHeld × (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, t1) => online.times_t0_loop0_loop0.body key r iter1 t1)
    (iter, t)

/-- [nunatak::online::times_t0]: loop body 2:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.times_t0_loop0_loop1.body
  (r : Std.Usize) (ct1 : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize ct1 j
    let i1 ← mldsa.ring.centre i
    let i2 ← 256#usize * r
    let i3 ← i2 + j
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        out i3
    let out1 := index_mut_back i1
    ok (cont (iter1, out1))

/-- [nunatak::online::times_t0]: loop 2:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.times_t0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I32)
  (r : Std.Usize) (ct1 : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, out1) => online.times_t0_loop0_loop1.body r ct1 iter1 out1)
    (iter, out)

/-- [nunatak::online::times_t0]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.times_t0_loop0.body
  (c_hat : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (key : online.KeyHeld) (out : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × online.KeyHeld ×
    (alloc.vec.Vec Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let t := Array.repeat 256#usize 0#u32
    let (key1, t1) ←
      online.times_t0_loop0_loop0 { start := 0#usize, «end» := 256#usize } key
        r t
    let t2 ← mldsa.ring.ntt t1
    let ct1 ← mldsa.ring.multiply_out c_hat t2
    let out1 ←
      online.times_t0_loop0_loop1 { start := 0#usize, «end» := 256#usize } out
        r ct1
    ok (cont (iter1, key1, out1))

/-- [nunatak::online::times_t0]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.times_t0_loop0
  (iter : core.ops.range.Range Std.Usize) (key : online.KeyHeld)
  (c_hat : Array Std.U32 256#usize) (out : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, key1, out1) => online.times_t0_loop0.body c_hat iter1 key1
      out1)
    (iter, key, out)

/-- [nunatak::online::times_t0]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.times_t0
  (key : online.KeyHeld) (c_hat : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.I32)
  := do
  let out ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.COMMIT_LEN
  let i ← params.COMMIT_LEN / 256#usize
  online.times_t0_loop0 { start := 0#usize, «end» := i } key c_hat out

/-- [nunatak::online::all_below]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.all_below_loop.body
  (v : Slice Std.U32) (bound : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let i1 ← Slice.index_usize v i
    if i1 >= bound
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [nunatak::online::all_below]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.all_below_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (bound : Std.U32)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => online.all_below_loop.body v bound iter1 ok2)
    (iter, ok1)

/-- [nunatak::online::all_below]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.all_below (v : Slice Std.U32) (bound : Std.U32) : Result Bool := do
  let i := Slice.len v
  online.all_below_loop { start := 0#usize, «end» := i } v bound true

/-- [nunatak::online::above]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.above (a : Std.I32) (b : Std.I32) : Result Std.U32 := do
  let i ← lift (core.num.I32.wrapping_sub b a)
  let i1 ← lift (IScalar.hcast .U32 i)
  i1 >>> 31#i32

/-- [nunatak::online::below]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.below (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  let i ← lift (core.num.U32.wrapping_sub a b)
  i >>> 31#i32

/-- [nunatak::online::commit_window]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.commit_window_loop.body
  (bottom : Slice Std.U32) (top : Slice Std.U32) (w1 : Slice Std.U32)
  (ct0 : Slice Std.I32) (iter : core.ops.range.Range Std.Usize)
  (outside : Std.U32) (hints : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    (Std.U32 × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (outside, hints))
  | some i =>
    let i1 ← Slice.index_usize bottom i
    let i2 ← params.T1_LOW
    let i3 ← online.below i1 i2
    let i4 ← Slice.index_usize top i
    let i5 ← params.T1_END
    let i6 ← online.below i4 i5
    let i7 ← lift (1#u32 ^^^ i6)
    let i8 ← lift (i3 ||| i7)
    let outside1 ← lift (outside ||| i8)
    let i9 ← Slice.index_usize w1 i
    let i10 ← lift (UScalar.hcast .I32 i9)
    let i11 ← lift (UScalar.hcast .I32 params.G)
    let i12 ← 8#i32 * i11
    let shift ← lift (core.num.I32.wrapping_sub i10 i12)
    let i13 ← Slice.index_usize top i
    let i14 ← lift (UScalar.hcast .I32 i13)
    let i15 ← lift (core.num.I32.wrapping_add i14 shift)
    let i16 ← lift (core.num.I32.wrapping_add i15 params.HINT_UP)
    let i17 ← i16 >>> 4#i32
    let i18 ← Slice.index_usize ct0 i
    let up ← lift (core.num.I32.wrapping_add i17 i18)
    let i19 ← Slice.index_usize ct0 i
    let i20 ← lift (core.num.I32.wrapping_sub params.HINT_DOWN shift)
    let i21 ← Slice.index_usize bottom i
    let i22 ← lift (UScalar.hcast .I32 i21)
    let i23 ← lift (core.num.I32.wrapping_sub i20 i22)
    let i24 ← i23 >>> 4#i32
    let down ← lift (core.num.I32.wrapping_sub i19 i24)
    let i25 ← lift (UScalar.hcast .I32 params.GAMMA2)
    let i26 ← online.above up i25
    let i27 ← lift (UScalar.hcast .I32 params.GAMMA2)
    let i28 ← -. i27
    let i29 ← online.above down i28
    let i30 ← lift (1#u32 ^^^ i29)
    let i31 ← lift (i26 ||| i30)
    let hints1 ← lift (core.num.U32.wrapping_add hints i31)
    ok (cont (iter1, outside1, hints1))

/-- [nunatak::online::commit_window]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.commit_window_loop
  (iter : core.ops.range.Range Std.Usize) (bottom : Slice Std.U32)
  (top : Slice Std.U32) (w1 : Slice Std.U32) (ct0 : Slice Std.I32)
  (outside : Std.U32) (hints : Std.U32) :
  Result (Std.U32 × Std.U32)
  := do
  loop
    (fun (iter1, outside1, hints1) => online.commit_window_loop.body bottom top
      w1 ct0 iter1 outside1 hints1)
    (iter, outside, hints)

/-- [nunatak::online::commit_window]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.commit_window
  (bottom : Slice Std.U32) (top : Slice Std.U32) (w1 : Slice Std.U32)
  (ct0 : Slice Std.I32) :
  Result Std.U32
  := do
  let (outside, hints) ←
    online.commit_window_loop { start := 0#usize, «end» := params.COMMIT_LEN }
      bottom top w1 ct0 0#u32 0#u32
  let i ← params.OMEGA + 1#u32
  let i1 ← online.below hints i
  let i2 ← lift (1#u32 ^^^ i1)
  ok (outside ||| i2)

/-- [nunatak::online::span]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.span (high : Std.U32) : Result Std.U32 := do
  let i ← online.LAST_TOP
  if high = i
  then ok 0#u32
  else let i1 ← 1#u32 <<< params.LATE_BITS
       i1 - 1#u32

/-- [nunatak::online::early]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.early_loop.body
  (own : online.Responses) (high : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (bottom : alloc.vec.Vec Std.U32)
  (top : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bottom, top))
  | some i =>
    let v ← Array.index_usize own.commit 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let v1 ← Array.index_usize own.commit 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i
    let i3 ← mldsa.ring.add i1 i2
    let i4 ← Slice.index_usize high i
    let i5 ← i4 <<< params.LATE_BITS
    let i6 ← mldsa.ring.add i3 i5
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        bottom i
    let bottom1 := index_mut_back i6
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        bottom1 i
    let i8 ← Slice.index_usize high i
    let i9 ← online.span i8
    let i10 ← lift (core.num.U32.wrapping_add i7 i9)
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        top i
    let top1 := index_mut_back1 i10
    ok (cont (iter1, bottom1, top1))

/-- [nunatak::online::early]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.early_loop
  (iter : core.ops.range.Range Std.Usize) (own : online.Responses)
  (high : Slice Std.U32) (bottom : alloc.vec.Vec Std.U32)
  (top : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, bottom1, top1) => online.early_loop.body own high iter1
      bottom1 top1)
    (iter, bottom, top)

/-- [nunatak::online::early]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.early
  (own : online.Responses) (high : Slice Std.U32) (w1 : Slice Std.U32)
  (ct0 : Slice Std.I32) :
  Result Bool
  := do
  let bottom ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let top ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let (bottom1, top1) ←
    online.early_loop { start := 0#usize, «end» := params.COMMIT_LEN } own high
      bottom top
  let s := alloc.vec.Vec.deref bottom1
  let s1 := alloc.vec.Vec.deref top1
  let i ← online.commit_window s s1 w1 ct0
  let verdict ← ct.open core.core.marker.CopyBool (i = 0#u32)
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) bottom1
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) top1
  ok verdict

/-- [nunatak::online::open]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.open
  (key : online.KeyHeld) (batch : online.BatchHeld) (state : online.Started)
  (message : Slice Std.U8) :
  Result (core.result.Result online.Step3 Abort)
  := do
  let b ← online.Attempt.matches state.at key batch
  if b
  then
    let i := Slice.len message
    let i1 ← online.MESSAGE_2
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let (b1, t) ←
        online.Transcript.take state.at.log batch.mac_key 2#u8 message
      if b1
      then
        let i2 ← online.ETA_BYTES
        let i3 ← i2 + tags.FIELD_BYTES
        let high ← online.unpack message i3 params.COMMIT_LEN params.EARLY_BITS
        let s := alloc.vec.Vec.deref high
        let i4 ← online.LAST_TOP
        let i5 ← i4 + 1#u32
        let b2 ← online.all_below s i5
        if b2
        then
          let other ←
            online.unpack message 0#usize params.COMMIT_LEN online.NIBBLE
          let (g, g1) := state.at.held.eta_key
          let s1 := alloc.vec.Vec.deref other
          let b3 ← online.eta_passes g g1 s1 message
          if b3
          then
            let s2 := alloc.vec.Vec.deref state.at.held.masked
            let s3 := alloc.vec.Vec.deref state.at.held.eta
            let s4 := alloc.vec.Vec.deref other
            let w1 ← online.unmask s2 s3 s4
            let s5 := alloc.vec.Vec.deref w1
            let (c_tilde, c) ← online.challenge_of state.mu s5
            let c_hat ← online.transform c
            let own ← online.responses key state.at.held c_hat
            let s6 := alloc.vec.Vec.deref high
            let s7 := alloc.vec.Vec.deref w1
            let v ← online.times_t0 key c_hat
            let s8 := alloc.vec.Vec.deref v
            let b4 ← online.early own s6 s7 s8
            if b4
            then
              let a ←
                tags.plus state.at.held.nonce_tag state.at.held.commit_tag
              let s9 := alloc.vec.Vec.deref batch.key_tags
              let a1 ← tags.combine c s9
              let tau ← tags.plus a a1
              let i6 ← online.MESSAGE_3
              let body := alloc.vec.Vec.with_capacity Std.U8 i6
              let v1 ← Array.index_usize own.commit 0#usize
              let s10 := alloc.vec.Vec.deref v1
              let body1 ← online.pack s10 online.WIDE body
              let v2 ← Array.index_usize own.nonce 0#usize
              let s11 := alloc.vec.Vec.deref v2
              let body2 ← online.pack s11 online.WIDE body1
              let body3 ← tags.encode tau body2
              let (reply, t1) ←
                online.Transcript.send t batch.mac_key 3#u8 body3
              ok (core.result.Result.Ok (online.Step3.Opened
                {
                  «at» := { state.at with log := t1 },
                  mu := state.mu,
                  c_tilde,
                  c,
                  w1,
                  high,
                  own
                } reply))
            else
              let s9 ←
                lift (Array.to_slice
                  (Array.make 18#usize [
                    110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8,
                    47#u8, 115#u8, 105#u8, 103#u8, 110#u8, 45#u8, 99#u8,
                    108#u8, 111#u8, 115#u8, 101#u8
                    ]))
              let s10 := alloc.vec.Vec.deref t.bytes
              let a ← hash.mac batch.mac_key s9 s10
              let s11 ← lift (Array.to_slice a)
              let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s11
              ok (core.result.Result.Ok (online.Step3.Closed v1))
          else ok (core.result.Result.Err Abort.Tag)
        else ok (core.result.Result.Err Abort.Malformed)
      else ok (core.result.Result.Err Abort.Mac)
  else ok (core.result.Result.Err Abort.Order)

/-- [nunatak::online::sum]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.sum_loop.body
  (other : Slice Std.U32) (own : Array (alloc.vec.Vec Std.U32) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Slice.index_usize other i
    let v ← Array.index_usize own 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
    let i3 ← mldsa.ring.add i1 i2
    let v1 ← Array.index_usize own 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i
    let i5 ← mldsa.ring.add i3 i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) s
        i
    let s1 := index_mut_back i5
    ok (cont (iter1, s1))

/-- [nunatak::online::sum]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.sum_loop
  (iter : core.ops.range.Range Std.Usize) (other : Slice Std.U32)
  (own : Array (alloc.vec.Vec Std.U32) 2#usize) (s : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, s1) => online.sum_loop.body other own iter1 s1)
    (iter, s)

/-- [nunatak::online::sum]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.sum
  (other : Slice Std.U32) (own : Array (alloc.vec.Vec Std.U32) 2#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len other
  let s ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len other
  online.sum_loop { start := 0#usize, «end» := i1 } other own s

/-- [nunatak::online::nonce_window]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.nonce_window_loop.body
  (psi : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (outside : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let i1 ← Slice.index_usize psi i
    let i2 ← params.T3_LOW
    let i3 ← online.below i1 i2
    let i4 ← Slice.index_usize psi i
    let i5 ← params.T3_END
    let i6 ← online.below i4 i5
    let i7 ← lift (1#u32 ^^^ i6)
    let i8 ← lift (i3 ||| i7)
    let outside1 ← lift (outside ||| i8)
    ok (cont (iter1, outside1))

/-- [nunatak::online::nonce_window]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.nonce_window_loop
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (outside : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, outside1) => online.nonce_window_loop.body psi iter1 outside1)
    (iter, outside)

/-- [nunatak::online::nonce_window]:
    Source: 'nunatak/src/online.rs' -/
@[reducible]
def _root_.nunatak.online.nonce_window (psi : Slice Std.U32) : Result Std.U32 := do
  online.nonce_window_loop { start := 0#usize, «end» := params.NONCE_LEN } psi
    0#u32

/-- [nunatak::online::passes]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.passes
  (psi : Slice Std.U32) (psi2 : Slice Std.U32) (w1 : Slice Std.U32)
  (ct0 : Slice Std.I32) :
  Result Bool
  := do
  let i ← online.commit_window psi2 psi2 w1 ct0
  let i1 ← online.nonce_window psi
  let i2 ← lift (i ||| i1)
  ct.open core.core.marker.CopyBool (i2 = 0#u32)

/-- [nunatak::online::expected]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.expected
  (batch : online.BatchHeld) (held : online.Held) (c : Array Std.U32 256#usize)
  (other : online.Other) :
  Result (Array Std.U32 9#usize)
  := do
  let a ← tags.plus held.nonce_mask held.commit_mask
  let s := alloc.vec.Vec.deref batch.key_masks
  let a1 ← tags.combine c s
  let masks ← tags.plus a a1
  let s1 := alloc.vec.Vec.deref other.nonce
  let s2 := alloc.vec.Vec.deref other.commit
  let a2 ← tags.Chi.apply batch.chi s1 s2
  tags.plus a2 masks

/-- [nunatak::online::lows]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.lows_loop.body
  (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize v i
    let i2 ← 1#u32 <<< params.LATE_BITS
    let i3 ← i2 - 1#u32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i4 ← lift (i1 &&& i3)
    let out1 := index_mut_back i4
    ok (cont (iter1, out1))

/-- [nunatak::online::lows]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.lows_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => online.lows_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak::online::lows]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.lows (v : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len v
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := Slice.len v
  online.lows_loop { start := 0#usize, «end» := i1 } v out

/-- [nunatak::online::release]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.release_loop.body
  (a : Array (alloc.vec.Vec Std.I32) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (raw : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done raw)
  | some i =>
    let v ← Array.index_usize a 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v i
    let i2 ← lift (core.num.I32.wrapping_sub i1 params.MASK_LOW)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        raw i
    let i3 ← lift (IScalar.hcast .U32 i2)
    let raw1 := index_mut_back i3
    ok (cont (iter1, raw1))

/-- [nunatak::online::release]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.release_loop
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (alloc.vec.Vec Std.I32) 2#usize) (raw : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, raw1) => online.release_loop.body a iter1 raw1)
    (iter, raw)

/-- [nunatak::online::release]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.release
  (batch : online.BatchHeld) (held : online.Held) (own : online.Responses)
  (c : Array Std.U32 256#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← tags.plus held.nonce_tag held.commit_tag
  let s := alloc.vec.Vec.deref batch.key_tags
  let a1 ← tags.combine c s
  let tau ← tags.plus a a1
  let i ← online.RELEASE
  let body := alloc.vec.Vec.with_capacity Std.U8 i
  let body1 ← alloc.vec.Vec.push body 1#u8
  let v ← Array.index_usize own.commit 0#usize
  let s1 := alloc.vec.Vec.deref v
  let v1 ← online.lows s1
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  let s2 := alloc.vec.Vec.deref v2
  let body2 ← online.pack s2 params.LATE_BITS body1
  let v3 ← Array.index_usize own.nonce 0#usize
  let s3 := alloc.vec.Vec.deref v3
  let body3 ← online.pack s3 online.WIDE body2
  let body4 ← tags.encode tau body3
  let v4 ← Array.index_usize held.dither 0#usize
  let s4 := alloc.vec.Vec.deref v4
  let v5 ← online.widen s4
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v5
  let v6 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z1
  let s5 := alloc.vec.Vec.deref v6
  let body5 ← online.pack s5 online.DITHER_BITS body4
  let raw ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.NONCE_LEN
  let raw1 ←
    online.release_loop { start := 0#usize, «end» := params.NONCE_LEN }
      held.mask raw
  let s6 := alloc.vec.Vec.deref raw1
  let body6 ← online.pack s6 online.MASK_BITS body5
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) raw1
  ok body6

/-- [nunatak::online::opening]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.opening
  (message : Slice Std.U8) :
  Result (core.result.Result online.Other Abort)
  := do
  ct.open_slice core.marker.CopyU8 message
  let commit ← online.unpack message 0#usize params.COMMIT_LEN online.WIDE
  let i ← online.COMMIT_BYTES
  let nonce ← online.unpack message i params.NONCE_LEN online.WIDE
  let i1 ← online.COMMIT_BYTES
  let i2 ← online.NONCE_BYTES
  let i3 ← i1 + i2
  let tag ← tags.decode message i3
  match tag with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some tag1 =>
    let s := alloc.vec.Vec.deref commit
    let b ← online.all_below s mldsa.ring.Q
    if b
    then
      let s1 := alloc.vec.Vec.deref nonce
      let b1 ← online.all_below s1 mldsa.ring.Q
      if b1
      then
        ok (core.result.Result.Ok
          {
            nonce,
            commit,
            tag := tag1,
            dither := (alloc.vec.Vec.new Std.U32),
            mask := (alloc.vec.Vec.new Std.I32)
          })
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::online::test]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.test
  (key : online.KeyHeld) (batch : online.BatchHeld) (state : online.Answered)
  (message : Slice Std.U8) :
  Result (core.result.Result (Bool × (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← online.Attempt.matches state.at key batch
  if b
  then
    let i := Slice.len message
    let i1 ← online.MESSAGE_3
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let (b1, t) ←
        online.Transcript.take state.at.log batch.mac_key 3#u8 message
      if b1
      then
        let r ← online.opening message
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let a ← online.expected batch state.at.held state.c val
          let b2 ← tags.same val.tag a
          if b2
          then
            let s := alloc.vec.Vec.deref val.nonce
            let v ← online.sum s state.own.nonce
            let psi ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
            let s1 := alloc.vec.Vec.deref val.commit
            let v1 ← online.sum s1 state.own.commit
            let psi2 ←
              zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
            let v2 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) psi
            let s2 := alloc.vec.Vec.deref v2
            let v3 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) psi2
            let s3 := alloc.vec.Vec.deref v3
            let s4 := alloc.vec.Vec.deref state.w1
            let a1 ← online.transform state.c
            let v4 ← online.times_t0 key a1
            let s5 := alloc.vec.Vec.deref v4
            let pass ← online.passes s2 s3 s4 s5
            let body ←
              if pass
              then online.release batch state.at.held state.own state.c
              else
                do
                let y ←
                  lift (Std.Array.to_slice (Array.make 1#usize [ 0#u8 ] : Array
                    Std.U8 1#usize))
                ok (alloc.slice.Slice.into_vec y)
            let (v5, _) ← online.Transcript.send t batch.mac_key 4#u8 body
            ok (core.result.Result.Ok (pass, v5))
          else ok (core.result.Result.Err Abort.Tag)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Bool × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
            residual
      else ok (core.result.Result.Err Abort.Mac)
  else ok (core.result.Result.Err Abort.Order)

/-- [nunatak::online::signature]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.signature
  (key : online.KeyHeld) (mu : Array Std.U8 64#usize)
  (c_tilde : Array Std.U8 64#usize)
  (z : Array (Array Std.U32 256#usize) 7#usize) (w1 : Slice Std.U32) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort)
  := do
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 params.SIG_LEN
  let s ← lift (Array.to_slice c_tilde)
  let s1 ← lift (Array.to_slice z)
  let a ← online.rows w1
  let s2 ← lift (Array.to_slice a)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (b, s4) ← mldsa.verify.PublicKey.assemble key.pk s s1 s2 s3
  if b
  then
    let sig1 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref sig1
    let b1 ← mldsa.verify.PublicKey.verify_mu key.pk mu s5
    if b1
    then ok (core.result.Result.Ok (some sig1))
    else ok (core.result.Result.Err Abort.Verify)
  else ok (core.result.Result.Err Abort.Verify)

/-- [nunatak::online::response]: loop body 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.response_loop0_loop0.body
  (psi : Slice Std.U32) (held : online.Held) (other : online.Other)
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : Array (Array Std.U32 256#usize) 7#usize) (rest : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 7#usize) × Std.I32) (online.Held × online.Other × (Array (Array
    Std.U32 256#usize) 7#usize) × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (held, other, z, rest))
  | some j =>
    let i ← 256#usize * p
    let i1 ← i + j
    let v ← Array.index_usize held.dither 0#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let i3 ← lift (UScalar.hcast .I32 i2)
    let v1 ← Array.index_usize held.dither 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i1
    let i5 ← lift (UScalar.hcast .I32 i4)
    let i6 ← lift (core.num.I32.wrapping_add i3 i5)
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        other.dither i1
    let i8 ← lift (UScalar.hcast .I32 i7)
    let dither ← lift (core.num.I32.wrapping_add i6 i8)
    let i9 ← Slice.index_usize psi i1
    let i10 ← lift (UScalar.hcast .I32 i9)
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        held.rounding i1
    let i12 ← lift (UScalar.hcast .I32 i11)
    let i13 ← lift (core.num.I32.wrapping_add i10 i12)
    let t ← lift (core.num.I32.wrapping_sub i13 dither)
    let i14 ← lift (t &&& 7#i32)
    let rest1 ← lift (rest ||| i14)
    let v2 ← Array.index_usize held.mask 0#usize
    let i15 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v2 i1
    let v3 ← Array.index_usize held.mask 1#usize
    let i16 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v3 i1
    let i17 ← lift (core.num.I32.wrapping_add i15 i16)
    let i18 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32)
        other.mask i1
    let masks ← lift (core.num.I32.wrapping_add i17 i18)
    let i19 ← t >>> 3#i32
    let i20 ← lift (UScalar.hcast .I32 params.G)
    let i21 ← lift (core.num.I32.wrapping_sub i19 i20)
    let i22 ← lift (core.num.I32.wrapping_sub i21 masks)
    let i23 ← mldsa.ring.from_signed i22
    let (a, index_mut_back) ← Array.index_mut_usize z p
    let a1 ← Array.update a j i23
    let a2 := index_mut_back a1
    ok (cont (iter1, a2, rest1))

/-- [nunatak::online::response]: loop 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.response_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (held : online.Held) (other : online.Other)
  (z : Array (Array Std.U32 256#usize) 7#usize) (rest : Std.I32)
  (p : Std.Usize) :
  Result (online.Held × online.Other × (Array (Array Std.U32 256#usize)
    7#usize) × Std.I32)
  := do
  loop
    (fun (iter1, z1, rest1) => online.response_loop0_loop0.body psi held other
      p iter1 z1 rest1)
    (iter, z, rest)

/-- [nunatak::online::response]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.response_loop0.body
  (psi : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (held : online.Held) (other : online.Other)
  (z : Array (Array Std.U32 256#usize) 7#usize) (rest : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × online.Held ×
    online.Other × (Array (Array Std.U32 256#usize) 7#usize) × Std.I32) ((Array
    (Array Std.U32 256#usize) 7#usize) × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, rest))
  | some p =>
    let (held1, other1, z1, rest1) ←
      online.response_loop0_loop0 { start := 0#usize, «end» := 256#usize } psi
        held other z rest p
    ok (cont (iter1, held1, other1, z1, rest1))

/-- [nunatak::online::response]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.response_loop0
  (iter : core.ops.range.Range Std.Usize) (psi : Slice Std.U32)
  (held : online.Held) (other : online.Other)
  (z : Array (Array Std.U32 256#usize) 7#usize) (rest : Std.I32) :
  Result ((Array (Array Std.U32 256#usize) 7#usize) × Std.I32)
  := do
  loop
    (fun (iter1, held1, other1, z1, rest1) => online.response_loop0.body psi
      iter1 held1 other1 z1 rest1)
    (iter, held, other, z, rest)

/-- [nunatak::online::response]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.response
  (psi : Slice Std.U32) (held : online.Held) (other : online.Other) :
  Result (Option (Array (Array Std.U32 256#usize) 7#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let z := Array.repeat 7#usize a
  let i ← params.NONCE_LEN / 256#usize
  let (z1, rest) ←
    online.response_loop0 { start := 0#usize, «end» := i } psi held other z
      0#i32
  let b ← ct.open core.core.marker.CopyBool (rest != 0#i32)
  if b
  then ok none
  else
    let s ← lift (Array.to_slice z1)
    ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize core.marker.CopyU32) s
    ok (some z1)

/-- [nunatak::online::released_values]: loop body 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.released_values_loop0.body
  (high : Slice Std.U32) (low : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (commit : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done commit)
  | some i =>
    let i1 ← Slice.index_usize high i
    let i2 ← i1 <<< params.LATE_BITS
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) low i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        commit i
    let i4 ← lift (i2 ||| i3)
    let commit1 := index_mut_back i4
    ok (cont (iter1, commit1))

/-- [nunatak::online::released_values]: loop 0:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.released_values_loop0
  (iter : core.ops.range.Range Std.Usize) (high : Slice Std.U32)
  (low : alloc.vec.Vec Std.U32) (commit : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, commit1) => online.released_values_loop0.body high low iter1
      commit1)
    (iter, commit)

/-- [nunatak::online::released_values]: loop body 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop_body]
def _root_.nunatak.online.released_values_loop1.body
  (raw : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (mask : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) raw i
    let i2 ← lift (UScalar.hcast .I32 i1)
    let i3 ← lift (core.num.I32.wrapping_add i2 params.MASK_LOW)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I32)
        mask i
    let mask1 := index_mut_back i3
    ok (cont (iter1, mask1))

/-- [nunatak::online::released_values]: loop 1:
    Source: 'nunatak/src/online.rs' -/
@[rust_loop]
def _root_.nunatak.online.released_values_loop1
  (iter : core.ops.range.Range Std.Usize) (raw : alloc.vec.Vec Std.U32)
  (mask : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, mask1) => online.released_values_loop1.body raw iter1 mask1)
    (iter, mask)

/-- [nunatak::online::released_values]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.released_values
  (message : Slice Std.U8) (high : Slice Std.U32) :
  Result (core.result.Result online.Other Abort)
  := do
  let low ← online.unpack message 1#usize params.COMMIT_LEN params.LATE_BITS
  let commit ← alloc.vec.from_elem core.clone.CloneU32 0#u32 params.COMMIT_LEN
  let commit1 ←
    online.released_values_loop0
      { start := 0#usize, «end» := params.COMMIT_LEN } high low commit
  let i ← online.LOW_BYTES
  let «at» ← 1#usize + i
  let nonce ← online.unpack message «at» params.NONCE_LEN online.WIDE
  let i1 ← online.NONCE_BYTES
  let at1 ← «at» + i1
  let tag ← tags.decode message at1
  let i2 ← tags.TAG_BYTES
  let at2 ← at1 + i2
  let dither ← online.unpack message at2 params.NONCE_LEN online.DITHER_BITS
  let i3 ← online.DITHER_BYTES
  let i4 ← at2 + i3
  let raw ← online.unpack message i4 params.NONCE_LEN online.MASK_BITS
  let mask ← alloc.vec.from_elem core.clone.CloneI32 0#i32 params.NONCE_LEN
  let mask1 ←
    online.released_values_loop1
      { start := 0#usize, «end» := params.NONCE_LEN } raw mask
  match tag with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some tag1 =>
    let s := alloc.vec.Vec.deref commit1
    let b ← online.all_below s mldsa.ring.Q
    if b
    then
      let s1 := alloc.vec.Vec.deref nonce
      let b1 ← online.all_below s1 mldsa.ring.Q
      if b1
      then
        let s2 := alloc.vec.Vec.deref raw
        let b2 ← online.all_below s2 params.MASK_VALUES
        if b2
        then
          ok (core.result.Result.Ok
            { nonce, commit := commit1, tag := tag1, dither, mask := mask1 })
        else ok (core.result.Result.Err Abort.Malformed)
      else ok (core.result.Result.Err Abort.Malformed)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [nunatak::online::finish]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.finish
  (key : online.KeyHeld) (batch : online.BatchHeld) (state : online.Opened)
  (message : Slice Std.U8) :
  Result (core.result.Result (Option (alloc.vec.Vec Std.U8)) Abort)
  := do
  let b ← online.Attempt.matches state.at key batch
  if b
  then
    let i := Slice.len message
    let i1 ← online.RELEASE
    let released : Bool ←
      if i = i1
      then do
           let i2 ← Slice.index_usize message 0#usize
           ok (i2 = 1#u8)
      else ok false
    let i2 := Slice.len message
    let i3 ← online.REJECT
    let rejected : Bool ←
      if i2 = i3
      then do
           let i4 ← Slice.index_usize message 0#usize
           ok (i4 = 0#u8)
      else ok false
    if released
    then
      let (b1, _) ←
        online.Transcript.take state.at.log batch.mac_key 4#u8 message
      if b1
      then
        if rejected
        then ok (core.result.Result.Ok none)
        else
          let s := alloc.vec.Vec.deref state.high
          let r ← online.released_values message s
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue val =>
            let a ← online.expected batch state.at.held state.c val
            let b2 ← tags.same val.tag a
            if b2
            then
              let s1 := alloc.vec.Vec.deref val.nonce
              let v ← online.sum s1 state.own.nonce
              let psi ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
              let s2 := alloc.vec.Vec.deref val.commit
              let v1 ← online.sum s2 state.own.commit
              let psi2 ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                  v1
              let v2 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes)) psi
              let s3 := alloc.vec.Vec.deref v2
              let v3 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U32.Insts.ZeroizeDefaultIsZeroes)) psi2
              let s4 := alloc.vec.Vec.deref v3
              let s5 := alloc.vec.Vec.deref state.w1
              let a1 ← online.transform state.c
              let v4 ← online.times_t0 key a1
              let s6 := alloc.vec.Vec.deref v4
              let b3 ← online.passes s3 s4 s5 s6
              if b3
              then
                let v5 ←
                  zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                    (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                    psi
                let s7 := alloc.vec.Vec.deref v5
                let o ← online.response s7 state.at.held val
                match o with
                | none => ok (core.result.Result.Err Abort.Verify)
                | some z =>
                  let s8 := alloc.vec.Vec.deref state.w1
                  online.signature key state.mu state.c_tilde z s8
              else ok (core.result.Result.Err Abort.Verify)
            else ok (core.result.Result.Err Abort.Tag)
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
              residual
      else ok (core.result.Result.Err Abort.Mac)
    else
      if rejected
      then
        let (b1, _) ←
          online.Transcript.take state.at.log batch.mac_key 4#u8 message
        if b1
        then ok (core.result.Result.Ok none)
        else ok (core.result.Result.Err Abort.Mac)
      else ok (core.result.Result.Err Abort.Malformed)
  else ok (core.result.Result.Err Abort.Order)

/-- [nunatak::online::close]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.close
  (key : online.KeyHeld) (batch : online.BatchHeld) (state : online.Answered)
  (message : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let b ← online.Attempt.matches state.at key batch
  if b
  then
    let i := Slice.len message
    if i != online.MAC_BYTES
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s ←
        lift (Array.to_slice
          (Array.make 18#usize [
            110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8,
            115#u8, 105#u8, 103#u8, 110#u8, 45#u8, 99#u8, 108#u8, 111#u8,
            115#u8, 101#u8
            ]))
      let s1 := alloc.vec.Vec.deref state.at.log.bytes
      let a ← hash.mac batch.mac_key s s1
      let b1 ← online.same_mac a message
      if b1
      then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err Abort.Mac)
  else ok (core.result.Result.Err Abort.Order)

/-- [nunatak::online::skip]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.skip
  (key : online.KeyHeld) (batch : online.BatchHeld) (state : online.Answered)
  (message : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let b ← online.Attempt.matches state.at key batch
  if b
  then
    let i := Slice.len message
    let i1 ← online.MESSAGE_3
    if i != i1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let (b1, t) ←
        online.Transcript.take state.at.log batch.mac_key 3#u8 message
      if b1
      then
        let s ←
          lift (Array.to_slice
            (Array.make 17#usize [
              110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8,
              115#u8, 105#u8, 103#u8, 110#u8, 45#u8, 115#u8, 107#u8, 105#u8,
              112#u8
              ]))
        let s1 := alloc.vec.Vec.deref t.bytes
        let a ← hash.mac batch.mac_key s s1
        let s2 ← lift (Array.to_slice a)
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        ok (core.result.Result.Ok v)
      else ok (core.result.Result.Err Abort.Mac)
  else ok (core.result.Result.Err Abort.Order)

/-- [nunatak::online::skipped]:
    Source: 'nunatak/src/online.rs' -/
def _root_.nunatak.online.skipped
  (key : online.KeyHeld) (batch : online.BatchHeld) (state : online.Opened)
  (message : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let b ← online.Attempt.matches state.at key batch
  if b
  then
    let i := Slice.len message
    if i != online.MAC_BYTES
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let s ←
        lift (Array.to_slice
          (Array.make 17#usize [
            110#u8, 117#u8, 110#u8, 97#u8, 116#u8, 97#u8, 107#u8, 47#u8,
            115#u8, 105#u8, 103#u8, 110#u8, 45#u8, 115#u8, 107#u8, 105#u8,
            112#u8
            ]))
      let s1 := alloc.vec.Vec.deref state.at.log.bytes
      let a ← hash.mac batch.mac_key s s1
      let b1 ← online.same_mac a message
      if b1
      then ok (core.result.Result.Ok ())
      else ok (core.result.Result.Err Abort.Mac)
  else ok (core.result.Result.Err Abort.Order)

end nunatak
