-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCoresHolds.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : nunatak_cores.Ext]

/-- [nunatak_cores::import::holds::holds]:
    Source: 'nunatak-cores/src/import/holds.rs' -/
def _root_.nunatak_cores.import.holds.holds
  (share : key.Share) (keys : seed_engine.keys.Keys) (dealt : Slice Std.U8) :
  Result Bool
  := do
  let o ← seed_engine.hash.whole (Rust.toStr "nunatak-cores/string") dealt
  match o with
  | none => ok false
  | some len =>
    let i ← key.GROUP_BYTES
    let i1 ← i + 65#usize
    if len < i1
    then ok false
    else
      let i2 ← key.GROUP_BYTES
      let i3 ← i2 + 65#usize
      let i4 ← key.vector_bytes share.group.profile
      let i5 ← i3 + i4
      let v := alloc.vec.Vec.with_capacity Std.U8 i5
      let own ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) own
      let v2 ← key.Group.encode share.group
      let s := alloc.vec.Vec.deref v2
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let own1 := deref_mut_back v3
      let (v4, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) own1
      let i6 ← lift (UScalar.cast .U8 share.me)
      let v5 ← alloc.vec.Vec.push v4 i6
      let own2 := deref_mut_back1 v5
      let (v6, deref_mut_back2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) own2
      let i7 ← key.GROUP_BYTES
      let i8 ← i7 + 1#usize
      let i9 ← key.GROUP_BYTES
      let i10 ← i9 + 65#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) dealt
          { start := i8, «end» := i10 }
      let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s1
      let own3 := deref_mut_back2 v7
      let (v8, deref_mut_back3) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) own3
      let v9 ← key.Share.put_vectors share v8
      let b ← key.Share.fits share keys
      if b
      then
        let own4 := deref_mut_back3 v9
        let v10 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) own4
        let s2 := alloc.vec.Vec.deref v10
        let s3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) dealt
            { «end» := len }
        seed_engine.hash.same s2 s3
      else ok false

end nunatak_cores
