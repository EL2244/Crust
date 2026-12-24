-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
import Rust.Freshet.Funs.PrepareShape
import Rust.Freshet.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::prepare::label::chain]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.chain
  (a : Slice Std.U8) (b : Slice Std.U8) (c : Slice Std.U8) (d : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let i3 := Slice.len c
  let i4 ← i2 + i3
  let i5 := Slice.len d
  let i6 ← i4 + i5
  let out := alloc.vec.Vec.with_capacity Std.U8 i6
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 c
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 d

/-- [freshet::prepare::label::on]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.on
  (label1 : Slice Std.U8) (a : Slice Std.U8) (b : Slice Std.U8)
  (c : Slice Std.U8) (d : Slice Std.U8) (len : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let input ← prepare.label.chain a b c d
  let s := alloc.vec.Vec.deref input
  let v ← nilas.hash.g label1 s len
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [freshet::prepare::label::join]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.join
  (sid : Array Std.U8 64#usize) (party : Std.U8) (keys : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 106#u8,
        111#u8, 105#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ party ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 s2 keys s3 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s4 0#usize

/-- [freshet::prepare::label::key]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.key
  (ek : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 101#u8,
        107#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s ek s1 s2 s3 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s4 0#usize

/-- [freshet::prepare::label::session]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.session
  (group : Array Std.U8 96#usize) (lives : Slice Std.U8) (shape : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice group)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 lives shape s2 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s3 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s3 0#usize

/-- [freshet::prepare::label::back]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.back
  (back : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 98#u8,
        97#u8, 99#u8, 107#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s back s1 s2 s3 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s4 0#usize

/-- [freshet::prepare::label::header]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.header
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (header : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 104#u8,
        101#u8, 97#u8, 100#u8, 101#u8, 114#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer1 ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 s2 header s3 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s4 0#usize

/-- [freshet::prepare::label::digests]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.digests
  (list : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 100#u8,
        105#u8, 103#u8, 101#u8, 115#u8, 116#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s list s1 s2 s3 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s4 0#usize

/-- [freshet::prepare::label::parcel]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.parcel
  (key : Slice Std.U8) (parcel : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 112#u8,
        97#u8, 114#u8, 99#u8, 101#u8, 108#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s key parcel s1 s2 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s3 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s3 0#usize

/-- [freshet::prepare::label::root]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.root
  (leaves : Slice Std.U8) : Result (Array Std.U8 48#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 114#u8,
        111#u8, 111#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s leaves s1 s2 s3 48#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.opening_from s4 0#usize

/-- [freshet::prepare::label::pair]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.pair
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (receiver : Std.U8) :
  Result (Array Std.U8 66#usize)
  := do
  let out := Array.repeat 66#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 64#usize }
  let s1 ← lift (Array.to_slice sid)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let out2 ← Array.update out1 64#usize dealer1
  Array.update out2 65#usize receiver

/-- [freshet::prepare::label::sieve]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.sieve
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (receiver : Std.U8)
  (secret : Array Std.U8 32#usize) :
  Result (Array Std.U8 98#usize)
  := do
  let out := Array.repeat 98#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 66#usize }
  let a ← prepare.label.pair sid dealer1 receiver
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
      { start := 66#usize }
  let s4 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        105#u8, 101#u8, 118#u8, 101#u8
        ]))
  let s5 ← lift (Array.to_slice sid)
  let s6 ← lift (Array.to_slice (Array.make 2#usize [ dealer1, receiver ]))
  let s7 ← lift (Array.to_slice secret)
  let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s4 s5 s6 s7 s8 32#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s9 := alloc.vec.Vec.deref v
  let s10 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s9
  ok (index_mut_back1 s10)

/-- [freshet::prepare::label::link]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.link
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (receiver : Std.U8)
  (secret : Array Std.U8 32#usize) :
  Result (Array Std.U8 98#usize)
  := do
  let out := Array.repeat 98#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 66#usize }
  let a ← prepare.label.pair sid dealer1 receiver
  let s1 ← lift (Array.to_slice a)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
      { start := 66#usize }
  let s4 ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 108#u8,
        105#u8, 110#u8, 107#u8
        ]))
  let s5 ← lift (Array.to_slice sid)
  let s6 ← lift (Array.to_slice (Array.make 2#usize [ dealer1, receiver ]))
  let s7 ← lift (Array.to_slice secret)
  let s8 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s4 s5 s6 s7 s8 32#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s9 := alloc.vec.Vec.deref v
  let s10 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s9
  ok (index_mut_back1 s10)

/-- [freshet::prepare::label::stream]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.stream
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (receiver : Std.U8)
  (secret : Array Std.U8 32#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ dealer1, receiver ]))
  let s2 ← lift (Array.to_slice secret)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← prepare.label.chain s s1 s2 s3
  let s4 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        116#u8, 114#u8, 101#u8, 97#u8, 109#u8
        ]))
  let s5 := alloc.vec.Vec.deref input
  let (_, out) ← range_keys.hash.g_values s4 s5 0#usize n
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [freshet::prepare::label::leaf]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.leaf
  (pair : Slice Std.U8) (salted : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 108#u8,
        101#u8, 97#u8, 102#u8
        ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s pair salted s1 s2 48#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s3 := alloc.vec.Vec.deref v
  nilas.commit.opening_from s3 0#usize

/-- [freshet::prepare::label::lot_name]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.lot_name
  (dealer1 : Std.U8) (a : Std.Usize) : Result (Array Std.U8 3#usize) := do
  let i ← a >>> 8#i32
  let i1 ← lift (UScalar.cast .U8 i)
  let i2 ← lift (UScalar.cast .U8 a)
  ok (Array.make 3#usize [ dealer1, i1, i2 ])

/-- [freshet::prepare::label::grain]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.grain
  (sieve : Array Std.U8 98#usize) (a : Std.Usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 103#u8,
        114#u8, 97#u8, 105#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice sieve)
  let a1 ← prepare.label.lot_name 0#u8 a
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a1
      { start := 1#usize }
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 s2 s3 s4 32#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s5 := alloc.vec.Vec.deref v
  nilas.commit.salt_from s5 0#usize

/-- [freshet::prepare::label::weights]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.weights
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (front : Slice Std.U8)
  (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 15#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 119#u8,
        101#u8, 105#u8, 103#u8, 104#u8, 116#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer1 ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← prepare.label.chain s1 s2 front s3
  let s4 := alloc.vec.Vec.deref v
  let (_, v1) ← range_keys.hash.g_values s s4 0#usize n
  ok v1

/-- [freshet::prepare::label::spares]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.spares
  (deal : Array Std.U8 64#usize) (dealer1 : Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        112#u8, 97#u8, 114#u8, 101#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice deal)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer1 ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← prepare.label.chain s1 s2 s3 s4
  let s5 := alloc.vec.Vec.deref v
  let (_, v1) ← range_keys.hash.g_values s s5 0#usize n
  ok v1

/-- [freshet::prepare::label::deal]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.deal
  (sid : Array Std.U8 64#usize) (request : Slice Std.U8)
  (headers : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 100#u8,
        101#u8, 97#u8, 108#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 request headers s2 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s3 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s3 0#usize

/-- [freshet::prepare::label::coins]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.coins
  (seed : Slice Std.U8) (n : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 99#u8,
        111#u8, 105#u8, 110#u8, 115#u8
        ]))
  let (_, v) ← range_keys.hash.g_values s seed 0#usize n
  ok v

/-- [freshet::prepare::label::listed]: loop body 0:
    Source: 'freshet/src/prepare/label.rs' -/
@[rust_loop_body]
def _root_.freshet.prepare.label.listed_loop.body
  (opening : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 48#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    48#usize)) (Array Std.U8 48#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize opening k
    let i1 ← Array.index_usize out k
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update out k i2
    ok (cont (iter1, a))

/-- [freshet::prepare::label::listed]: loop 0:
    Source: 'freshet/src/prepare/label.rs' -/
@[rust_loop]
def _root_.freshet.prepare.label.listed_loop
  (iter : core.ops.range.Range Std.Usize) (opening : Slice Std.U8)
  (out : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  loop
    (fun (iter1, out1) => prepare.label.listed_loop.body opening iter1 out1)
    (iter, out)

/-- [freshet::prepare::label::listed]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.listed
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (a : Std.Usize)
  (master : Slice Std.U8) (opening : Slice Std.U8) :
  Result (Array Std.U8 48#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 108#u8,
        105#u8, 115#u8, 116#u8, 101#u8, 100#u8
        ]))
  let s1 ← lift (Array.to_slice sid)
  let a1 ← prepare.label.lot_name dealer1 a
  let s2 ← lift (Array.to_slice a1)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 s2 master s3 48#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  let out ← nilas.commit.opening_from s4 0#usize
  prepare.label.listed_loop
    { start := 0#usize, «end» := prepare.shape.OPENING_LEN } opening out

/-- [freshet::prepare::label::spot]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.spot
  (deal : Array Std.U8 64#usize) (dealer1 : Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        112#u8, 111#u8, 116#u8
        ]))
  let s1 ← lift (Array.to_slice deal)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ dealer1 ]))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v ← prepare.label.chain s1 s2 s3 s4
  let s5 := alloc.vec.Vec.deref v
  let (_, v1) ← range_keys.hash.g_values s s5 0#usize n
  ok v1

/-- [freshet::prepare::label::cover]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.cover
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (a : Std.Usize)
  (opening : Slice Std.U8) (bits : Std.U32) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  let a1 ← prepare.label.lot_name dealer1 a
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a1
      { start := 1#usize }
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← prepare.label.chain s opening s1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 99#u8,
        111#u8, 118#u8, 101#u8, 114#u8
        ]))
  let s4 := alloc.vec.Vec.deref input
  let (_, out) ← nilas.commit.pad_bits s3 sid dealer1 s4 bits
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [freshet::prepare::label::commit]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.commit
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (a : Std.Usize)
  (opening : Slice Std.U8) :
  Result ((Array Std.U8 64#usize) × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let a1 ← prepare.label.lot_name dealer1 a
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a1
      { start := 1#usize }
  let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← prepare.label.chain s opening s1 s2
  let s3 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 99#u8,
        111#u8, 109#u8, 109#u8, 105#u8, 116#u8
        ]))
  let s4 := alloc.vec.Vec.deref input
  let out ← nilas.commit.pad_mod_q s3 sid dealer1 s4
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- [freshet::prepare::label::{impl core::ops::drop::Drop for freshet::prepare::label::Drawn}::drop]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.Drawn.Insts.CoreOpsDropDrop.drop
  (self : prepare.label.Drawn) : Result prepare.label.Drawn := do
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) self.x1
  let a1 ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) self.x2
  let a2 ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.bytes
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self.values
  ok { x1 := a, x2 := a1, bytes := a2, values := v }

/-- [freshet::prepare::label::draw]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.draw
  (sid : Array Std.U8 64#usize) (dealer1 : Std.U8) (a : Std.Usize)
  (seed : Slice Std.U8) (one : Array Std.I32 6#usize)
  (two : Array Std.I32 6#usize) :
  Result prepare.label.Drawn
  := do
  let s ← lift (Array.to_slice sid)
  let a1 ← prepare.label.lot_name dealer1 a
  let s1 ← lift (Array.to_slice a1)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let input ← prepare.label.chain s s1 seed s2
  let first ← nilas.draw.length one nilas.suite.L
  let i ← nilas.draw.length two nilas.suite.K
  let «end» ← first + i
  let s3 ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 100#u8,
        114#u8, 97#u8, 119#u8
        ]))
  let s4 := alloc.vec.Vec.deref input
  let i1 ← «end» + prepare.shape.OPENING_LEN
  let (bytes, values) ← range_keys.hash.g_values s3 s4 i1 prepare.shape.SEED
  let a2 := Array.repeat 256#usize 0#i32
  let a3 := Array.repeat 5#usize a2
  let a4 := Array.repeat 256#usize 0#i32
  let a5 := Array.repeat 6#usize a4
  let s5 := alloc.vec.Vec.deref bytes
  let a6 ← nilas.commit.opening_from s5 «end»
  let s6 := alloc.vec.Vec.deref bytes
  let (s7, to_slice_mut_back) ← lift (Array.to_slice_mut a3)
  let s8 ← nilas.draw.vector s6 0#usize one s7 nilas.suite.L
  let s9 := alloc.vec.Vec.deref bytes
  let (s10, to_slice_mut_back1) ← lift (Array.to_slice_mut a5)
  let s11 ← nilas.draw.vector s9 first two s10 nilas.suite.K
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) bytes
  let a7 := to_slice_mut_back s8
  let a8 := to_slice_mut_back1 s11
  ok { x1 := a7, x2 := a8, bytes := a6, values }

/-- [freshet::prepare::label::plan]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.plan
  (deal : Array Std.U8 64#usize) (request : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 112#u8,
        108#u8, 97#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice deal)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 request s2 s3 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s4 0#usize

/-- [freshet::prepare::label::spins]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.spins
  (plan : Array Std.U8 64#usize) (v : Std.Usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U16)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        112#u8, 105#u8, 110#u8, 115#u8
        ]))
  let s1 ← lift (Array.to_slice plan)
  let i ← lift (UScalar.cast .U32 v)
  let a ← lift (core.num.U32.to_be_bytes i)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let v1 ← prepare.label.chain s1 s2 s3 s4
  let s5 := alloc.vec.Vec.deref v1
  nilas.commit.exponents s s5 n

/-- [freshet::prepare::label::echo]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.echo
  (link : Array Std.U8 98#usize) (decision : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 101#u8,
        99#u8, 104#u8, 111#u8
        ]))
  let s1 ← lift (Array.to_slice link)
  let s2 ← lift (Array.to_slice decision)
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 s2 s3 s4 32#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s5 := alloc.vec.Vec.deref v
  nilas.commit.salt_from s5 0#usize

/-- [freshet::prepare::label::once_seed]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.once_seed
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (members1 : Array Std.U8 64#usize) (party : Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 111#u8,
        110#u8, 99#u8, 101#u8
        ]))
  let s1 ← lift (Array.to_slice seed)
  let s2 ← lift (Array.to_slice lasting)
  let s3 ← lift (Array.to_slice members1)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ party ]))
  let z ← prepare.label.on s s1 s2 s3 s4 32#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s5 := alloc.vec.Vec.deref v
  nilas.commit.salt_from s5 0#usize

/-- [freshet::prepare::label::kem_seed]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.kem_seed
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (party : Std.U8) (dealer1 : Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 107#u8,
        101#u8, 109#u8
        ]))
  let s1 ← lift (Array.to_slice seed)
  let s2 ← lift (Array.to_slice lasting)
  let s3 ← lift (Array.to_slice sid)
  let s4 ← lift (Array.to_slice (Array.make 2#usize [ party, dealer1 ]))
  let z ← prepare.label.on s s1 s2 s3 s4 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s5 := alloc.vec.Vec.deref v
  nilas.commit.digest_from s5 0#usize

/-- [freshet::prepare::label::dealer]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.dealer
  (seed : Array Std.U8 64#usize) (lasting : Array Std.U8 32#usize)
  (sid : Array Std.U8 64#usize) (request : Slice Std.U8) (head : Std.Usize)
  (count : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U32))
  := do
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice lasting)
  let s2 ← lift (Array.to_slice sid)
  let s3 ←
    lift (Array.to_slice
      (Array.make 15#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 114#u8,
        101#u8, 113#u8, 117#u8, 101#u8, 115#u8, 116#u8
        ]))
  let s4 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s5 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s3 request s4 s5 s6 64#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s7 := alloc.vec.Vec.deref v
  let input ← prepare.label.chain s s1 s2 s7
  let s8 ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 100#u8,
        101#u8, 97#u8, 108#u8, 101#u8, 114#u8
        ]))
  let s9 := alloc.vec.Vec.deref input
  let out ← range_keys.hash.g_values s8 s9 head count
  let _ ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) input
  ok out

/-- Trait implementation: [freshet::prepare::label::{impl core::ops::drop::Drop for freshet::prepare::label::Drawn}]
    Source: 'freshet/src/prepare/label.rs' -/
@[reducible]
def _root_.freshet.prepare.label.Drawn.Insts.CoreOpsDropDrop : core.ops.drop.Drop
  prepare.label.Drawn := {
  drop := prepare.label.Drawn.Insts.CoreOpsDropDrop.drop
}

/-- [freshet::prepare::label::stamp]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.stamp
  (link : Array Std.U8 98#usize) (covered : Slice Std.U8) :
  Result (Array Std.U8 32#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 13#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 115#u8,
        116#u8, 97#u8, 109#u8, 112#u8
        ]))
  let s1 ← lift (Array.to_slice link)
  let s2 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let z ← prepare.label.on s s1 covered s2 s3 32#usize
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) z
  let s4 := alloc.vec.Vec.deref v
  nilas.commit.salt_from s4 0#usize

/-- [freshet::prepare::label::column]:
    Source: 'freshet/src/prepare/label.rs' -/
def _root_.freshet.prepare.label.column
  (link : Array Std.U8 98#usize) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 14#usize [
        102#u8, 114#u8, 101#u8, 115#u8, 104#u8, 101#u8, 116#u8, 47#u8, 99#u8,
        111#u8, 108#u8, 117#u8, 109#u8, 110#u8
        ]))
  let s1 ← lift (Array.to_slice link)
  let (_, v) ← range_keys.hash.g_values s s1 0#usize n
  ok v

end freshet
