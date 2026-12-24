-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.Dealer
import Rust.Serac.Funs.Key
import Rust.Serac.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::dealer::handed::of]:
    Source: 'serac/src/dealer/handed.rs' -/
def _root_.serac.dealer.handed.of
  (kid : Array Std.U8 64#usize) (j : Std.U8) (vectors : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice kid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ j ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, vectors ]))
  let a ← seed_engine.hash.digest (Rust.toStr "serac/handed") s2
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [serac::dealer::handed::handed]:
    Source: 'serac/src/dealer/handed.rs' -/
def _root_.serac.dealer.handed.handed
  (share : key.Share) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let i ← key.vector_bytes share.group.profile
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let vectors ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors
  let v2 ← key.Share.put_vectors share v1
  let i1 ← lift (UScalar.cast .U8 share.me)
  let vectors1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
  let s := alloc.vec.Vec.deref v3
  dealer.handed.of share.group.kid i1 s

/-- [serac::dealer::handed::matched]:
    Source: 'serac/src/dealer/handed.rs' -/
def _root_.serac.dealer.handed.matched
  (dealer1 : Array Std.U8 64#usize) (dealt : Slice Std.U8) (j : Std.Usize)
  (digest : Slice Std.U8) :
  Result Bool
  := do
  let o ← seed_engine.hash.whole (Rust.toStr "serac/string") dealt
  match o with
  | none => ok false
  | some len =>
    let dealt1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt
        { «end» := len }
    let i ← key.GROUP_BYTES
    if len <= i
    then ok false
    else
      let i1 ← key.GROUP_BYTES
      let i2 ← i1 + 1#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i2 }
      ct.open_slice core.marker.CopyU8 s
      let i3 ← key.GROUP_BYTES
      let number ← Slice.index_usize dealt1 i3
      let i4 ← key.GROUP_BYTES
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i4 }
      let a ← dealer.kid dealer1 s1
      let i5 ← key.GROUP_BYTES
      let i6 ← i5 + 1#usize
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) dealt1
          { start := i6 }
      let own ← dealer.handed.of a number s2
      let i7 ← lift (UScalar.cast .Usize number)
      if i7 = j
      then
        let a1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) own
        let s3 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
        seed_engine.hash.same s3 digest
      else ok false

end serac
