-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.Lib
import Rust.Freshet.Funs.Setting
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::label::joined]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.joined
  (a : Slice Std.U8) (b : Slice Std.U8) (c : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let i3 := Slice.len c
  let i4 ← i2 + i3
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 c

/-- [freshet::label::digest]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.digest
  (tab : Array Std.U8 64#usize) (message : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 100#u8,
        105#u8, 103#u8, 101#u8, 115#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice tab)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.joined s1 message s2
  let s3 := alloc.vec.Vec.deref v
  let v1 ← nilas.hash.g s s3 64#usize
  let s4 := alloc.vec.Vec.deref v1
  nilas.commit.digest_from s4 0#usize

/-- [freshet::label::on_element]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.on_element
  (dig : Array Std.U8 64#usize) (between : Slice Std.U8)
  (value : Array Std.U32 9#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len between
  let i1 ← 64#usize + i
  let i2 ← i1 + 26#usize
  let input := alloc.vec.Vec.with_capacity Std.U8 i2
  let s ← lift (Array.to_slice dig)
  let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
  let input2 ←
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input1 between
  quorum_lock.field.encode value input2

/-- [freshet::label::pad]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.pad
  (dig : Array Std.U8 64#usize) (i : Std.U8) (key : Array Std.U32 9#usize)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let input ← label.on_element dig s key
  let s1 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 112#u8,
        97#u8, 100#u8
        ]))
  let s2 := alloc.vec.Vec.deref input
  let (_, out) ← range_keys.hash.g_values s1 s2 0#usize n
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [freshet::label::check]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.check
  (dig : Array Std.U8 64#usize) (lock1 : Std.U8) (i : Std.U8)
  (value : Array Std.U32 9#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let input ← label.on_element dig s value
  let out ←
    if lock1 = 0#u8
    then
      do
      let s1 ←
        lift (Array.to_slice
          (Array.make 13#usize [
            102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8,
            99#u8, 104#u8, 101#u8, 99#u8, 107#u8
            ]))
      let s2 := alloc.vec.Vec.deref input
      nilas.hash.g s1 s2 32#usize
    else
      do
      let s1 ←
        lift (Array.to_slice
          (Array.make 11#usize [
            102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8,
            107#u8, 101#u8, 121#u8
            ]))
      let s2 := alloc.vec.Vec.deref input
      nilas.hash.g s1 s2 24#usize
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [freshet::label::private]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.private
  (coins : Array Std.U8 32#usize) (dig : Array Std.U8 64#usize)
  (shares : Slice Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice coins)
  let s1 ← lift (Array.to_slice dig)
  let input ← label.joined s s1 shares
  let s2 ←
    lift (Array.to_slice
      (Array.make 15#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 112#u8,
        114#u8, 105#u8, 118#u8, 97#u8, 116#u8, 101#u8
        ]))
  let s3 := alloc.vec.Vec.deref input
  let (_, out) ← range_keys.hash.g_values s2 s3 0#usize n
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let s4 := alloc.vec.Vec.deref out
  ct.open_slice core.marker.CopyU32 s4
  ok out

/-- [freshet::label::tag]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.tag
  (dig : Array Std.U8 64#usize) (lock1 : Std.U8) (spice : Slice Std.U8)
  (i : Std.U8) (j : Std.U8) (value : Array Std.U32 9#usize) :
  Result (Array Std.U8 10#usize)
  := do
  let between := Array.repeat 19#usize 0#u8
  let between1 ← Array.update between 0#usize lock1
  let i1 ← setting.SPICE_LEN + 1#usize
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) between1
      { start := 1#usize, «end» := i1 }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s spice
  let i2 ← setting.SPICE_LEN + 1#usize
  let between2 := index_mut_back s1
  let between3 ← Array.update between2 i2 i
  let i3 ← setting.SPICE_LEN + 2#usize
  let between4 ← Array.update between3 i3 j
  let s2 ← lift (Array.to_slice between4)
  let input ← label.on_element dig s2 value
  let out := Array.repeat 10#usize 0#u8
  let s3 ←
    lift (Array.to_slice
      (Array.make 11#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 116#u8,
        97#u8, 103#u8
        ]))
  let s4 := alloc.vec.Vec.deref input
  let hash ← nilas.hash.g s3 s4 setting.TAG_LEN
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s6 := alloc.vec.Vec.deref hash
  let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s5 s6
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) hash
  ok (to_slice_mut_back s7)

/-- [freshet::label::spice]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.spice
  (seed : Slice Std.U8) (lock1 : Std.U8) (dig : Array Std.U8 64#usize) :
  Result (Array Std.U8 16#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ lock1 ]))
  let s1 ← lift (Array.to_slice dig)
  let input ← label.joined seed s s1
  let out := Array.repeat 16#usize 0#u8
  let s2 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        112#u8, 105#u8, 99#u8, 101#u8
        ]))
  let s3 := alloc.vec.Vec.deref input
  let hash ← nilas.hash.g s2 s3 setting.SPICE_LEN
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s5 := alloc.vec.Vec.deref hash
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s4 s5
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) hash
  ok (to_slice_mut_back s6)

/-- [freshet::label::multipliers]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.multipliers
  (dig : Array Std.U8 64#usize) :
  Result (Array (Array Std.U32 9#usize) 2#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 19#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 109#u8,
        117#u8, 108#u8, 116#u8, 105#u8, 112#u8, 108#u8, 105#u8, 101#u8, 114#u8,
        115#u8
        ]))
  let s1 ← lift (Array.to_slice dig)
  let (_, values) ← range_keys.hash.g_values s s1 0#usize 18#usize
  let out := Array.repeat 2#usize quorum_lock.field.ZERO
  let (a, index_mut_back) ← Array.index_mut_usize out 0#usize
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)
      values { «end» := 9#usize }
  let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s2 s3
  let a1 := to_slice_mut_back s4
  let out1 := index_mut_back a1
  let (a2, index_mut_back1) ← Array.index_mut_usize out1 1#usize
  let (s5, to_slice_mut_back1) ← lift (Array.to_slice_mut a2)
  let s6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.U32) values { start := 9#usize }
  let s7 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s5 s6
  let a3 := to_slice_mut_back1 s7
  ok (index_mut_back1 a3)

/-- [freshet::label::table]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.table
  (n : Std.Usize) (bytes : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 116#u8,
        97#u8, 98#u8, 108#u8, 101#u8
        ]))
  let i ← lift (UScalar.cast .U8 n)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.joined s1 bytes s2
  let s3 := alloc.vec.Vec.deref v
  let v1 ← nilas.hash.g s s3 64#usize
  let s4 := alloc.vec.Vec.deref v1
  nilas.commit.digest_from s4 0#usize

/-- [freshet::label::members]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.members
  (n : Std.Usize) (keys : Slice Std.U8) (frame : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 109#u8,
        101#u8, 109#u8, 98#u8, 101#u8, 114#u8, 115#u8
        ]))
  let i ← lift (UScalar.cast .U8 n)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let v ← label.joined s1 keys frame
  let s2 := alloc.vec.Vec.deref v
  let v1 ← nilas.hash.g s s2 64#usize
  let s3 := alloc.vec.Vec.deref v1
  nilas.commit.digest_from s3 0#usize

/-- [freshet::label::salt]:
    Source: 'freshet/src/label.rs' -/
def _root_.freshet.label.salt
  (dig : Array Std.U8 64#usize) (opened : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        97#u8, 108#u8, 116#u8
        ]))
  let s2 ← lift (Array.to_slice dig)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← label.joined s2 opened s3
  let s4 := alloc.vec.Vec.deref v
  let v1 ← nilas.hash.g s1 s4 SALT_LEN
  let s5 := alloc.vec.Vec.deref v1
  let s6 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s5
  ok (to_slice_mut_back s6)

end freshet
