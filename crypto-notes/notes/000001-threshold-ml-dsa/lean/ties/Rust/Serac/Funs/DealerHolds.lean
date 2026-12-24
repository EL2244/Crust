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

/-- [serac::dealer::holds::holds]:
    Source: 'serac/src/dealer/holds.rs' -/
def _root_.serac.dealer.holds.holds
  (dealer1 : Array Std.U8 64#usize) (share : key.Share)
  (keys : seed_engine.keys.Keys) (dealt : Slice Std.U8) :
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
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i1 }
      ct.open_slice core.marker.CopyU8 s
      let i2 ← key.GROUP_BYTES
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt1
          { «end» := i2 }
      let a ← dealer.kid dealer1 s1
      let b ←
        core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a
          share.group.kid
      if b
      then ok false
      else
        let b1 ← key.Share.fits share keys
        if b1
        then
          let i3 ← key.vector_bytes share.group.profile
          let i4 ← 1#usize + i3
          let v := alloc.vec.Vec.with_capacity Std.U8 i4
          let own ←
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
          let (v1, deref_mut_back) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) own
          let i5 ← lift (UScalar.cast .U8 share.me)
          let v2 ← alloc.vec.Vec.push v1 i5
          let own1 := deref_mut_back v2
          let (v3, deref_mut_back1) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) own1
          let v4 ← key.Share.put_vectors share v3
          let own2 := deref_mut_back1 v4
          let v5 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) own2
          let s2 := alloc.vec.Vec.deref v5
          let i6 ← key.GROUP_BYTES
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) dealt1
              { start := i6 }
          seed_engine.hash.same s2 s3
        else ok false

end serac
