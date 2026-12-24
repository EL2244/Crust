-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCoresHanded.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : nunatak_cores.Ext]

/-- [nunatak_cores::import::handed::of]:
    Source: 'nunatak-cores/src/import/handed.rs' -/
def _root_.nunatak_cores.import.handed.of
  (kid : Slice Std.U8) (j : Std.U8) (vectors : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ j ]))
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ kid, s, vectors ]))
  let a ← seed_engine.hash.digest (Rust.toStr "nunatak-cores/handed") s1
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [nunatak_cores::import::handed::handed]:
    Source: 'nunatak-cores/src/import/handed.rs' -/
def _root_.nunatak_cores.import.handed.handed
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
  let s ← lift (Array.to_slice share.group.kid)
  let i1 ← lift (UScalar.cast .U8 share.me)
  let vectors1 := deref_mut_back v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) vectors1
  let s1 := alloc.vec.Vec.deref v3
  nunatak_cores.import.handed.of s i1 s1

/-- [nunatak_cores::import::handed::matched]:
    Source: 'nunatak-cores/src/import/handed.rs' -/
def _root_.nunatak_cores.import.handed.matched
  (dealt : Slice Std.U8) (j : Std.Usize) (digest : Slice Std.U8) :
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
      let i3 ← Slice.index_usize dealt i2
      let number ← ct.open core.marker.CopyU8 i3
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) dealt
          { start := 68#usize, «end» := 132#usize }
      let i4 ← key.GROUP_BYTES
      let i5 ← i4 + 65#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) dealt
          { start := i5, «end» := len }
      let own ← nunatak_cores.import.handed.of s number s1
      let i6 ← lift (UScalar.cast .Usize number)
      if i6 = j
      then
        let a ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) own
        let s2 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
        seed_engine.hash.same s2 digest
      else ok false

end nunatak_cores
