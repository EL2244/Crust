-- Written by code/translate.sh from the crate nunatak-cores. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.NunatakCores.Types
import Rust.NunatakCores.Ext
import Rust.NunatakCores.Funs.AllocSrcVecMod
import Rust.NunatakCores.Funs.CoreSrcOption
import Rust.NunatakCores.Funs.Items
import Rust.NunatakCores.Funs.Key
import Rust.NunatakCores.Funs.Layout
import Rust.NunatakCores.Funs.Pool
import Rust.NunatakCores.Funs.Profile
import Rust.NunatakCores.Funs.Values
import Rust.NunatakCores.Funs.ZeroizeSrcLib
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_cores

variable [X : Ext]

/-- [nunatak_cores::batch::STACK]
    Source: 'nunatak-cores/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.batch.STACK : Result Std.Usize := 1#usize <<< 17#i32

/-- [nunatak_cores::batch::EIGHTH]
    Source: 'nunatak-cores/src/batch.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.batch.EIGHTH : Std.U32 := 7332865#u32

/-- [nunatak_cores::batch::SIXTEENTH]
    Source: 'nunatak-cores/src/batch.rs' -/
@[global_simps, irreducible] def _root_.nunatak_cores.batch.SIXTEENTH : Std.U32 := 7856641#u32

/-- [nunatak_cores::batch::_]
    Source: 'nunatak-cores/src/batch.rs' -/
@[global_simps, irreducible]
def _root_.nunatak_cores.batch._ : Result Unit := do
  let i ← 8#u32 * batch.EIGHTH
  let i1 ← i % mldsa.ring.Q
  massert (i1 = 1#u32)
  let i2 ← 16#u32 * batch.SIXTEENTH
  let i3 ← i2 % mldsa.ring.Q
  massert (i3 = 1#u32)

/-- [nunatak_cores::batch::polys]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.polys_loop.body
  {N : Std.Usize} (v : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) N) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) N)) (Array (Array Std.U32 256#usize) N))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, index_mut_back) ← Array.index_mut_usize out i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i1 ← 256#usize * i
    let i2 ← i + 1#usize
    let i3 ← 256#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a1 := to_slice_mut_back s2
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_cores::batch::polys]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.polys_loop
  {N : Std.Usize} (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) N) :
  Result (Array (Array Std.U32 256#usize) N)
  := do
  loop
    (fun (iter1, out1) => batch.polys_loop.body v iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::polys]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.polys
  (N : Std.Usize) (v : Slice Std.U32) :
  Result (Array (Array Std.U32 256#usize) N)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat N a
  batch.polys_loop { start := 0#usize, «end» := N } v out

/-- [nunatak_cores::batch::add_times]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.add_times_loop.body
  (out : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some l =>
    let i ← Slice.index_usize «to» l
    let i1 ← l / 256#usize
    let i2 ← l % 256#usize
    let a ← Array.index_usize out i1
    let i3 ← Array.index_usize a i2
    let i4 ← mldsa.ring.add i i3
    let s ← Slice.update «to» l i4
    ok (cont (iter1, s))

/-- [nunatak_cores::batch::add_times]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.add_times_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32)
  (out : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => batch.add_times_loop.body out iter1 to1)
    (iter, «to»)

/-- [nunatak_cores::batch::add_times]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.add_times
  (a : mldsa.ring.Matrix) (v : Array (Array Std.U32 256#usize) 5#usize)
  («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let out := Array.repeat 6#usize a1
  let s ← lift (Array.to_slice v)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s2 ← mldsa.ring.Matrix.times a s s1
  let out1 := to_slice_mut_back s2
  let to1 ←
    batch.add_times_loop { start := 0#usize, «end» := profile.CORE } «to» out1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) out1
  ok to1

/-- [nunatak_cores::batch::add_rounding]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.add_rounding_loop.body
  (g : Slice Std.U8) (centres : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let i ← Slice.index_usize g l
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← mldsa.ring.mul i1 batch.EIGHTH
    let i3 ← Slice.index_usize centres l
    let i4 ← mldsa.ring.add i2 i3
    let i5 ← l / 256#usize
    let i6 ← l % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize v i5
    let a1 ← Array.update a i6 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_cores::batch::add_rounding]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.add_rounding_loop
  (iter : core.ops.range.Range Std.Usize) (g : Slice Std.U8)
  (centres : Slice Std.U32) (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, v1) => batch.add_rounding_loop.body g centres iter1 v1)
    (iter, v)

/-- [nunatak_cores::batch::add_rounding]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.add_rounding
  (a : mldsa.ring.Matrix) (g : Slice Std.U8) (centres : Slice Std.U32)
  («to» : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let v := Array.repeat 5#usize a1
  let v1 ←
    batch.add_rounding_loop { start := 0#usize, «end» := profile.NONCE } g
      centres v
  batch.add_times a v1 «to»

/-- [nunatak_cores::batch::differences]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.differences_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i2 ← i1 - i
    let i3 ← i2 - 4#usize
    let (i4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out l
    let i5 ← i4 <<< i3
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::differences]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.differences_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.differences_loop0.body i i1 iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::differences]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.differences_loop1.body
  (first : alloc.vec.Vec profile.Range) (iter : core.ops.range.Range Std.Usize)
  (centres : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done centres)
  | some l =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice profile.Range)
        first l
    let (i, _) := r.centres
    let i1 ← i - profile.G
    let i2 ← mldsa.ring.reduce_signed i1
    let centres1 ← alloc.vec.Vec.push centres i2
    ok (cont (iter1, centres1))

/-- [nunatak_cores::batch::differences]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.differences_loop1
  (iter : core.ops.range.Range Std.Usize) (first : alloc.vec.Vec profile.Range)
  (centres : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, centres1) => batch.differences_loop1.body first iter1
      centres1)
    (iter, centres)

/-- [nunatak_cores::batch::differences]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.differences_loop2_loop0.body
  (second : alloc.vec.Vec profile.Range) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ← profile.CORE * k
    let i1 ← i + l
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
        i1
    let i3 ← profile.G / 2#i64
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice profile.Range)
        second l
    let (_, i4) := r.centres
    let i5 ← i3 - i4
    let i6 ← mldsa.ring.reduce_signed i5
    let i7 ← mldsa.ring.add i2 i6
    let i8 ← profile.CORE * k
    let i9 ← i8 + l
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i9
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::differences]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.differences_loop2_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (second : alloc.vec.Vec profile.Range) (k : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.differences_loop2_loop0.body second k iter1
      out1)
    (iter, out)

/-- [nunatak_cores::batch::differences]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.differences_loop2.body
  (m : mldsa.ring.Matrix) (g : Slice Std.U8)
  (second : alloc.vec.Vec profile.Range) (centres : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← profile.NONCE * k
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) g
        { start := i }
    let s1 := alloc.vec.Vec.deref centres
    let i1 ← profile.CORE * k
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) out { start := i1 }
    let s3 ← batch.add_rounding m s s1 s2
    let out1 := index_mut_back s3
    let out2 ←
      batch.differences_loop2_loop0 { start := 0#usize, «end» := profile.CORE }
        out1 second k
    ok (cont (iter1, out2))

/-- [nunatak_cores::batch::differences]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.differences_loop2
  (iter : core.ops.range.Range Std.Usize) (m : mldsa.ring.Matrix)
  (g : Slice Std.U8) (out : alloc.vec.Vec Std.U32)
  (second : alloc.vec.Vec profile.Range) (centres : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.differences_loop2.body m g second centres iter1
      out1)
    (iter, out)

/-- [nunatak_cores::batch::differences]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.differences
  (group : key.Group) (reply : Slice Std.U32) (g : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU32 reply
  let b ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq group.profile.form
      profile.Form.Coarse
  if b
  then
    let i := alloc.vec.Vec.len out
    batch.differences_loop0 { start := 0#usize, «end» := i }
      group.profile.middle group.profile.cell_bits out
  else
    let p ← profile.Profile.places group.profile
    let centres := alloc.vec.Vec.with_capacity Std.U32 profile.NONCE
    let (first, second) := p
    let centres1 ←
      batch.differences_loop1 { start := 0#usize, «end» := profile.NONCE }
        first centres
    let i := alloc.vec.Vec.len out
    let i1 ← i / profile.CORE
    batch.differences_loop2 { start := 0#usize, «end» := i1 } group.a g out
      second centres1

/-- [nunatak_cores::batch::place]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.place_loop.body
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  («from» : Slice (alloc.vec.Vec layout.Origin)) (side : Std.Usize)
  (places : Std.Usize) (new : Slice T) (parts : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice T) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice T)) (Slice T))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 ← i / parts
    let v ← Slice.index_usize «from» i1
    let i2 ← i % parts
    let i3 ← side + i2
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v i3
    match o1 with
    | layout.Origin.New x =>
      let i4 ← i * places
      let i5 ← i + 1#usize
      let i6 ← i5 * places
      let (s, index_mut_back) ←
        core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice T) «to»
          { start := i4, «end» := i6 }
      let i7 ← x * places
      let i8 ← x + 1#usize
      let i9 ← i8 * places
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice T) new
          { start := i7, «end» := i9 }
      let s2 ← core.slice.Slice.copy_from_slice coremarkerCopyInst s s1
      let to1 := index_mut_back s2
      ok (cont (iter1, to1))
    | layout.Origin.Carried _ _ => ok (cont (iter1, «to»))

/-- [nunatak_cores::batch::place]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.place_loop
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  (iter : core.ops.range.Range Std.Usize)
  («from» : Slice (alloc.vec.Vec layout.Origin)) (side : Std.Usize)
  (places : Std.Usize) (new : Slice T) («to» : Slice T) (parts : Std.Usize) :
  Result (Slice T)
  := do
  loop
    (fun (iter1, to1) => batch.place_loop.body coremarkerCopyInst «from» side
      places new parts iter1 to1)
    (iter, «to»)

/-- [nunatak_cores::batch::place]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.place
  {T : Type} (coremarkerCopyInst : core.marker.Copy T)
  («from» : Slice (alloc.vec.Vec layout.Origin)) (side : Std.Usize)
  (places : Std.Usize) (new : Slice T) («to» : Slice T) :
  Result (Slice T)
  := do
  let parts ←
    if side = 0#usize
    then ok 1#usize
    else
      do
      let v ← Slice.index_usize «from» 0#usize
      let i := alloc.vec.Vec.len v
      i - 1#usize
  let i := Slice.len «from»
  let i1 ← i * parts
  batch.place_loop coremarkerCopyInst { start := 0#usize, «end» := i1 } «from»
    side places new «to» parts

/-- [nunatak_cores::batch::new_nonces]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.new_nonces_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v1 0#usize
    match o1 with
    | layout.Origin.New _ =>
      let count1 ← count + 1#usize
      ok (cont (iter1, count1))
    | layout.Origin.Carried _ _ => ok (cont (iter1, count))

/-- [nunatak_cores::batch::new_nonces]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.new_nonces_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin)) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => batch.new_nonces_loop.body v iter1 count1)
    (iter, count)

/-- [nunatak_cores::batch::new_nonces]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.new_nonces (layout1 : layout.Layout) : Result Std.Usize := do
  let i := alloc.vec.Vec.len layout1.from
  batch.new_nonces_loop { start := 0#usize, «end» := i } layout1.from 0#usize

/-- [nunatak_cores::batch::bit]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.bit (words : Slice Std.U64) (l : Std.Usize) : Result Std.U8 := do
  let i ← l / 64#usize
  let i1 ← Slice.index_usize words i
  let i2 ← l % 64#usize
  let i3 ← i1 >>> i2
  let i4 ← lift (i3 &&& 1#u64)
  ok (UScalar.cast .U8 i4)

/-- [nunatak_cores::batch::rounding]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.rounding_loop.body
  (low : Slice Std.U64) (middle : Slice Std.U64) (high : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (part : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some i =>
    let i1 ← batch.bit low i
    let i2 ← batch.bit middle i
    let i3 ← i2 <<< 1#i32
    let i4 ← lift (i1 ||| i3)
    let i5 ← batch.bit high i
    let i6 ← i5 <<< 2#i32
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        part i
    let i7 ← lift (i4 ||| i6)
    let part1 := index_mut_back i7
    ok (cont (iter1, part1))

/-- [nunatak_cores::batch::rounding]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.rounding_loop
  (iter : core.ops.range.Range Std.Usize) (low : Slice Std.U64)
  (middle : Slice Std.U64) (high : Slice Std.U64) (part : alloc.vec.Vec Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, part1) => batch.rounding_loop.body low middle high iter1
      part1)
    (iter, part)

/-- [nunatak_cores::batch::rounding]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.rounding
  (l : layout.Slot) (count : Std.Usize) (low : Slice Std.U64)
  (middle : Slice Std.U64) (high : Slice Std.U64) (new : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i ← Array.index_usize l.counts 0#usize
  let i1 ← count * i
  let part ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let i2 := alloc.vec.Vec.len part
  let part1 ←
    batch.rounding_loop { start := 0#usize, «end» := i2 } low middle high part
  let v ← Array.index_usize l.runs 0#usize
  let s := alloc.vec.Vec.deref part1
  values.scatter core.marker.CopyU8 new profile.NONCE v s

/-- [nunatak_cores::batch::void]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.void_loop.body
  (listed : Slice Std.U64) (count : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (any : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some s =>
    let i ← s * count
    let i1 ← i + k
    let i2 ← i1 / 64#usize
    let i3 ← Slice.index_usize listed i2
    let i4 ← s * count
    let i5 ← i4 + k
    let i6 ← i5 % 64#usize
    let i7 ← i3 >>> i6
    let any1 ← lift (any ||| i7)
    ok (cont (iter1, any1))

/-- [nunatak_cores::batch::void]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.void_loop
  (iter : core.ops.range.Range Std.Usize) (listed : Slice Std.U64)
  (count : Std.Usize) (k : Std.Usize) (any : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, any1) => batch.void_loop.body listed count k iter1 any1)
    (iter, any)

/-- [nunatak_cores::batch::void]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.void
  (listed : Slice Std.U64) (signers : Std.Usize) (count : Std.Usize)
  (k : Std.Usize) :
  Result Bool
  := do
  let b ← core.slice.Slice.is_empty listed
  let i ← if b
          then ok 0#usize
          else ok signers
  let any ←
    batch.void_loop { start := 0#usize, «end» := i } listed count k 0#u64
  let i1 ← lift (any &&& 1#u64)
  ok (i1 = 1#u64)

/-- [nunatak_cores::batch::conjugate]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.conjugate_loop.body
  (a : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← 256#usize - i
    let i2 ← Slice.index_usize a i1
    let i3 ← mldsa.ring.sub 0#u32 i2
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [nunatak_cores::batch::conjugate]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.conjugate_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (out : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, out1) => batch.conjugate_loop.body a iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::conjugate]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.conjugate
  (a : Slice Std.U32) : Result (Array Std.U32 256#usize) := do
  let i ← Slice.index_usize a 0#usize
  let out := Array.repeat 256#usize i
  batch.conjugate_loop { start := 1#usize, «end» := 256#usize } a out

/-- [nunatak_cores::batch::transposed]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.transposed_loop0.body
  (weights : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (hat : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some r =>
    let i ← 256#usize * r
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) weights
        { start := i }
    let a ← batch.conjugate s
    let hat1 ← Array.update hat r a
    let (a1, index_mut_back) ← Array.index_mut_usize hat1 r
    let a2 ← mldsa.ring.ntt a1
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [nunatak_cores::batch::transposed]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.transposed_loop0
  (iter : core.ops.range.Range Std.Usize) (weights : Slice Std.U32)
  (hat : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, hat1) => batch.transposed_loop0.body weights iter1 hat1)
    (iter, hat)

/-- [nunatak_cores::batch::transposed]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.transposed_loop1_loop0_loop0.body
  (a : mldsa.ring.Matrix) (hat : Array (Array Std.U32 256#usize) 6#usize)
  (s : Std.Usize) (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (wide : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    256#usize)) (mldsa.ring.Matrix × (Array Std.U64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, wide))
  | some i =>
    let a1 ← Array.index_usize a.rows r
    let _ ← Array.index_usize a1 s
    let a2 ← Array.index_usize a.rows r
    let a3 ← Array.index_usize a2 s
    let i1 ← Array.index_usize a3 i
    let i2 ← lift (UScalar.cast .U64 i1)
    let a4 ← Array.index_usize hat r
    let i3 ← Array.index_usize a4 i
    let i4 ← lift (UScalar.cast .U64 i3)
    let i5 ← i2 * i4
    let i6 ← Array.index_usize wide i
    let i7 ← i6 + i5
    let a5 ← Array.update wide i i7
    ok (cont (iter1, a5))

/-- [nunatak_cores::batch::transposed]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.transposed_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (hat : Array (Array Std.U32 256#usize) 6#usize) (s : Std.Usize)
  (wide : Array Std.U64 256#usize) (r : Std.Usize) :
  Result (mldsa.ring.Matrix × (Array Std.U64 256#usize))
  := do
  loop
    (fun (iter1, wide1) => batch.transposed_loop1_loop0_loop0.body a hat s r
      iter1 wide1)
    (iter, wide)

/-- [nunatak_cores::batch::transposed]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.transposed_loop1_loop0.body
  (hat : Array (Array Std.U32 256#usize) 6#usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (wide : Array Std.U64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.ring.Matrix ×
    (Array Std.U64 256#usize)) (mldsa.ring.Matrix × (Array Std.U64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, wide))
  | some r =>
    let (a1, wide1) ←
      batch.transposed_loop1_loop0_loop0
        { start := 0#usize, «end» := 256#usize } a hat s wide r
    ok (cont (iter1, a1, wide1))

/-- [nunatak_cores::batch::transposed]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.transposed_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (hat : Array (Array Std.U32 256#usize) 6#usize) (s : Std.Usize)
  (wide : Array Std.U64 256#usize) :
  Result (mldsa.ring.Matrix × (Array Std.U64 256#usize))
  := do
  loop
    (fun (iter1, a1, wide1) => batch.transposed_loop1_loop0.body hat s iter1 a1
      wide1)
    (iter, a, wide)

/-- [nunatak_cores::batch::transposed]: loop body 4:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.transposed_loop1_loop1.body
  (wide : Array Std.U64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize wide i
    let i2 ← mldsa.ring.reduce i1
    let i3 ← mldsa.ring.Q - batch.EIGHTH
    let i4 ← mldsa.ring.mul i2 i3
    let a ← Array.update sum i i4
    ok (cont (iter1, a))

/-- [nunatak_cores::batch::transposed]: loop 4:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.transposed_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (wide : Array Std.U64 256#usize)
  (sum : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, sum1) => batch.transposed_loop1_loop1.body wide iter1 sum1)
    (iter, sum)

/-- [nunatak_cores::batch::transposed]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.transposed_loop1.body
  (hat : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.ring.Matrix ×
    (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let wide := Array.repeat 256#usize 0#u64
    let (a1, wide1) ←
      batch.transposed_loop1_loop0 { start := 0#usize, «end» := 6#usize } a hat
        s wide
    let sum := Array.repeat 256#usize 0#u32
    let sum1 ←
      batch.transposed_loop1_loop1 { start := 0#usize, «end» := 256#usize }
        wide1 sum
    let sum2 ← mldsa.ring.intt sum1
    let s1 ← lift (Array.to_slice sum2)
    let a2 ← batch.conjugate s1
    let s2 ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s2
    ok (cont (iter1, a1, out1))

/-- [nunatak_cores::batch::transposed]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.transposed_loop1
  (iter : core.ops.range.Range Std.Usize) (a : mldsa.ring.Matrix)
  (out : alloc.vec.Vec Std.U32) (hat : Array (Array Std.U32 256#usize) 6#usize)
  :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, a1, out1) => batch.transposed_loop1.body hat iter1 a1 out1)
    (iter, a, out)

/-- [nunatak_cores::batch::transposed]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.transposed
  (a : mldsa.ring.Matrix) (weights : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let a1 := Array.repeat 256#usize 0#u32
  let hat := Array.repeat 6#usize a1
  let hat1 ←
    batch.transposed_loop0 { start := 0#usize, «end» := 6#usize } weights hat
  batch.transposed_loop1 { start := 0#usize, «end» := 5#usize } a out hat1

/-- [nunatak_cores::batch::stream]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.stream
  (share : key.Share) (rid : Array Std.U8 64#usize) (k : Std.Usize)
  (side : Std.Usize) :
  Result mldsa.keccak.Stream
  := do
  if share.group.profile.sealed
  then
    let i ← lift (UScalar.cast .U8 share.me)
    let i1 ← lift (UScalar.cast .U8 k)
    let i2 ← lift (UScalar.cast .U8 side)
    let s ← lift (Array.to_slice share.group.kid)
    let s1 ← lift (Array.to_slice rid)
    let s2 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, i2 ]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    seed_engine.hash.prf share.own (Rust.toStr "nunatak-cores/sealed-piece") s3
  else
    let s ← lift (Array.to_slice rid)
    let i ← lift (UScalar.cast .U8 k)
    let i1 ← lift (UScalar.cast .U8 side)
    let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    seed_engine.hash.prf share.own (Rust.toStr "nunatak-cores/piece") s2

/-- [nunatak_cores::batch::draw]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.draw_loop0_loop0.body
  (odd : Std.U32) (block : Array Std.U8 136#usize) (range : Std.U32)
  («end» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec Std.U32) (bits : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, bits))
  | some i =>
    let i1 ← Array.index_usize block i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ← range - 1#u32
    let v ← lift (i2 &&& i3)
    let b ← ct.open core.core.marker.CopyBool (v < odd)
    if b
    then
      let i4 := alloc.vec.Vec.len sum
      if i4 < «end»
      then
        let i5 ← range / 2#u32
        let i6 ← i5 - 1#u32
        let i7 ← lift (core.num.U32.wrapping_sub i6 v)
        let i8 ← i7 >>> 31#i32
        let last ← core.num.U32.wrapping_neg i8
        let sum1 ← alloc.vec.Vec.push sum v
        let i9 ← range / 2#u32
        let i10 ← odd - i9
        let i11 ← lift (last &&& i10)
        let i12 ← lift (core.num.U32.wrapping_sub v i11)
        let i13 ← range / 2#u32
        let i14 ← lift (last &&& i13)
        let i15 ← lift (i12 ||| i14)
        let bits1 ← alloc.vec.Vec.push bits i15
        ok (cont (iter1, sum1, bits1))
      else ok (cont (iter1, sum, bits))
    else ok (cont (iter1, sum, bits))

/-- [nunatak_cores::batch::draw]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.draw_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (odd : Std.U32)
  (sum : alloc.vec.Vec Std.U32) (bits : alloc.vec.Vec Std.U32)
  (block : Array Std.U8 136#usize) (range : Std.U32) («end» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, sum1, bits1) => batch.draw_loop0_loop0.body odd block range
      «end» iter1 sum1 bits1)
    (iter, sum, bits)

/-- [nunatak_cores::batch::draw]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.draw_loop0.body
  (odd : Std.U32) (range : Std.U32) («end» : Std.Usize)
  (stream : mldsa.keccak.Stream) (sum : alloc.vec.Vec Std.U32)
  (bits : alloc.vec.Vec Std.U32) (block : Array Std.U8 136#usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × (Array Std.U8 136#usize)) ((alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × (Array Std.U8 136#usize)))
  := do
  let i := alloc.vec.Vec.len sum
  if i < «end»
  then
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut block)
    let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
    let block1 := to_slice_mut_back s1
    let (sum1, bits1) ←
      batch.draw_loop0_loop0 { start := 0#usize, «end» := 136#usize } odd sum
        bits block1 range «end»
    ok (cont (stream1, sum1, bits1, block1))
  else ok (done (sum, bits, block))

/-- [nunatak_cores::batch::draw]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.draw_loop0
  (stream : mldsa.keccak.Stream) (odd : Std.U32) (sum : alloc.vec.Vec Std.U32)
  (bits : alloc.vec.Vec Std.U32) (block : Array Std.U8 136#usize)
  (range : Std.U32) («end» : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × (Array Std.U8
    136#usize))
  := do
  loop
    (fun (stream1, sum1, bits1, block1) => batch.draw_loop0.body odd range
      «end» stream1 sum1 bits1 block1)
    (stream, sum, bits, block)

/-- [nunatak_cores::batch::draw]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.draw
  (stream : mldsa.keccak.Stream) (odd : Std.U32) (count : Std.Usize)
  (sum : alloc.vec.Vec Std.U32) (bits : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let block := Array.repeat 136#usize 0#u8
  let i ← lift (UScalar.cast .Usize odd)
  let i1 ← core.num.Usize.next_power_of_two i
  let range ← lift (UScalar.cast .U32 i1)
  let i2 := alloc.vec.Vec.len sum
  let «end» ← i2 + count
  let (sum1, bits1, block1) ←
    batch.draw_loop0 stream odd sum bits block range «end»
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) block1
  ok (sum1, bits1)

/-- [nunatak_cores::batch::room]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.room_loop.body
  (plan : seed_engine.program.Plan) (wires : Slice seed_engine.program.Wire)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U64)))) (zeroize.Zeroizing (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) out
    let w ← Slice.index_usize wires i
    let i1 ← seed_engine.program.Plan.count plan w
    let i2 ← core.num.Usize.div_ceil i1 64#usize
    let i3 ← m * i2
    let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i3
    let v2 ← alloc.vec.Vec.push v v1
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::room]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.room_loop
  (iter : core.ops.range.Range Std.Usize) (plan : seed_engine.program.Plan)
  (wires : Slice seed_engine.program.Wire) (m : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  loop
    (fun (iter1, out1) => batch.room_loop.body plan wires m iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::room]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.room
  (plan : seed_engine.program.Plan) (wires : Slice seed_engine.program.Wire)
  (m : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes))) (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U64))
  let i := Slice.len wires
  batch.room_loop { start := 0#usize, «end» := i } plan wires m out

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::new]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Taken.new_loop.body
  (v : alloc.vec.Vec layout.Slot) (plan : seed_engine.program.Plan)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) 2#usize)))
    (alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let v1 ← Array.index_usize s1.carried 0#usize
    let s2 := alloc.vec.Vec.deref v1
    let z ← batch.room plan s2 m
    let v2 ← Array.index_usize s1.carried 1#usize
    let s3 := alloc.vec.Vec.deref v2
    let z1 ← batch.room plan s3 m
    let bits1 ←
      alloc.vec.Vec.push bits (Array.make 2#usize [ z, z1 ] : Array
        (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) 2#usize)
    ok (cont (iter1, bits1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::new]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Taken.new_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec layout.Slot)
  (plan : seed_engine.program.Plan) (m : Std.Usize)
  (bits : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) :
  Result (alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))) 2#usize))
  := do
  loop
    (fun (iter1, bits1) => batch.Taken.new_loop.body v plan m iter1 bits1)
    (iter, bits)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::new]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Taken.new
  (layout1 : layout.Layout) (plan : seed_engine.program.Plan)
  (batches : Std.Usize) (m : Std.Usize) :
  Result batch.Taken
  := do
  let count := alloc.vec.Vec.len layout1.from
  let i := alloc.vec.Vec.len layout1.slots
  let bits ←
    batch.Taken.new_loop { start := 0#usize, «end» := i } layout1.slots plan m
      (alloc.vec.Vec.new (Array (zeroize.Zeroizing (alloc.vec.Vec
      (alloc.vec.Vec Std.U64))) 2#usize))
  let i1 ← count * profile.NONCE
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 ← count * profile.CORE
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i2
  let z1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let i3 ← count * profile.NONCE
  let v2 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i3
  let i4 ← count * profile.NONCE
  let v3 ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i4
  let z2 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v3
  let a := Array.repeat 64#usize 0#u8
  let v4 ←
    alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
      batches
  ok
    {
      nonce := z,
      core := z1,
      g := v2,
      own := z2,
      bits,
      rids := v4,
      listed := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
    }

/-- [nunatak_cores::batch::gathered]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.gathered_loop.body
  («to» : Std.Usize) (all : Slice (alloc.vec.Vec Std.U64)) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    Std.U64))) (Slice (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize parts i
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let v1 ← Slice.index_usize all i
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← values.gather_bits s «to» s1 0#usize m runs
    let v2 := deref_mut_back s2
    let s3 := index_mut_back v2
    ok (cont (iter1, s3))

/-- [nunatak_cores::batch::gathered]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.gathered_loop
  (iter : core.ops.range.Range Std.Usize)
  (parts : Slice (alloc.vec.Vec Std.U64)) («to» : Std.Usize)
  (all : Slice (alloc.vec.Vec Std.U64)) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, parts1) => batch.gathered_loop.body «to» all m runs iter1
      parts1)
    (iter, parts)

/-- [nunatak_cores::batch::gathered]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.gathered
  (parts : Slice (alloc.vec.Vec Std.U64)) («to» : Std.Usize)
  (all : Slice (alloc.vec.Vec Std.U64)) (m : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (Slice (alloc.vec.Vec Std.U64))
  := do
  let i := Slice.len all
  batch.gathered_loop { start := 0#usize, «end» := i } parts «to» all m runs

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::bits_of]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Taken.bits_of_loop.body
  (v : alloc.vec.Vec layout.Slot) (item : items.Item) (side : Std.Usize)
  (x : Std.Usize) (m : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Taken)
    batch.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let runs ← Array.index_usize s1.runs side
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let i ← Array.index_usize s2.counts side
    let «to» ← x * i
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) 2#usize))
        self.bits s
    let (z, index_mut_back1) ← Array.index_mut_usize a side
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) z
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s4 := alloc.vec.Vec.deref item.bits
    let s5 ← batch.gathered s3 «to» s4 m runs
    let v2 := deref_mut_back1 s5
    let z1 := deref_mut_back v2
    let a1 := index_mut_back1 z1
    let v3 := index_mut_back a1
    ok (cont (iter1, { self with bits := v3 }))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::bits_of]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Taken.bits_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Taken)
  (v : alloc.vec.Vec layout.Slot) (item : items.Item) (side : Std.Usize)
  (x : Std.Usize) (m : Std.Usize) :
  Result batch.Taken
  := do
  loop
    (fun (iter1, self1) => batch.Taken.bits_of_loop.body v item side x m iter1
      self1)
    (iter, self)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::bits_of]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Taken.bits_of
  (self : batch.Taken) (layout1 : layout.Layout) (item : items.Item)
  (side : Std.Usize) (x : Std.Usize) (m : Std.Usize) :
  Result batch.Taken
  := do
  let i := alloc.vec.Vec.len layout1.slots
  batch.Taken.bits_of_loop { start := 0#usize, «end» := i } self layout1.slots
    item side x m

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::values_of]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Taken.values_of
  (self : batch.Taken) (item : items.Item) (k : Std.Usize) (part : Std.Usize) :
  Result batch.Taken
  := do
  let places := alloc.vec.Vec.len item.points
  if part = 0#usize
  then
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.nonce
    let i ← k * profile.NONCE
    let i1 ← k + 1#usize
    let i2 ← i1 * profile.NONCE
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i, «end» := i2 }
    let s1 := alloc.vec.Vec.deref item.points
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let i3 ← k * profile.NONCE
    let i4 ← k + 1#usize
    let i5 ← i4 * profile.NONCE
    let (s3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) self.g { start := i3, «end» := i5 }
    let s4 := alloc.vec.Vec.deref item.g
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let (v1, deref_mut_back1) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.own
    let i6 ← k * profile.NONCE
    let i7 ← k * profile.NONCE
    let i8 := alloc.vec.Vec.len item.own
    let i9 ← i7 + i8
    let (s6, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) v1 { start := i6, «end» := i9 }
    let s7 := alloc.vec.Vec.deref item.own
    let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
    let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU8 item.g
    let v3 ← alloc.vec.Vec.push self.listed v2
    let v4 := index_mut_back s2
    let z := deref_mut_back v4
    let v5 := index_mut_back1 s5
    let v6 := index_mut_back2 s8
    let z1 := deref_mut_back1 v6
    ok { self with nonce := z, g := v5, own := z1, listed := v3 }
  else
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.core
    let i ← k * profile.CORE
    let i1 ← part - 1#usize
    let i2 ← i1 * places
    let i3 ← i + i2
    let i4 ← k * profile.CORE
    let i5 ← part * places
    let i6 ← i4 + i5
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) v { start := i3, «end» := i6 }
    let s1 := alloc.vec.Vec.deref item.points
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let v1 := index_mut_back s2
    let z := deref_mut_back v1
    ok { self with core := z }

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::name_of]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Taken.name_of_loop.body
  (batches : Slice (Array Std.U8 64#usize)) (batch1 : Array Std.U8 64#usize)
  (rid : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (self : batch.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Taken)
    batch.Taken)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some b =>
    let a ← Slice.index_usize batches b
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a batch1
    if b1
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) self.rids b
      let v := index_mut_back rid
      ok (cont (iter1, { self with rids := v }))
    else ok (cont (iter1, self))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::name_of]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Taken.name_of_loop
  (iter : core.ops.range.Range Std.Usize) (self : batch.Taken)
  (batches : Slice (Array Std.U8 64#usize)) (batch1 : Array Std.U8 64#usize)
  (rid : Array Std.U8 64#usize) :
  Result batch.Taken
  := do
  loop
    (fun (iter1, self1) => batch.Taken.name_of_loop.body batches batch1 rid
      iter1 self1)
    (iter, self)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Taken}::name_of]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Taken.name_of
  (self : batch.Taken) (batches : Slice (Array Std.U8 64#usize))
  (batch1 : Array Std.U8 64#usize) (rid : Array Std.U8 64#usize) :
  Result batch.Taken
  := do
  let i := Slice.len batches
  batch.Taken.name_of_loop { start := 0#usize, «end» := i } self batches batch1
    rid

/-- [nunatak_cores::batch::rank_of]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.rank_of_loop.body
  (me : Std.Usize) (all : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (rank : Option Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option Std.Usize))
    (Option Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rank)
  | some j =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) all
        j
    if i = me
    then ok (cont (iter1, o))
    else ok (cont (iter1, rank))

/-- [nunatak_cores::batch::rank_of]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.rank_of_loop
  (iter : core.ops.range.Range Std.Usize) (me : Std.Usize)
  (all : alloc.vec.Vec Std.Usize) (rank : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  loop
    (fun (iter1, rank1) => batch.rank_of_loop.body me all iter1 rank1)
    (iter, rank)

/-- [nunatak_cores::batch::rank_of]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.rank_of
  (signers : Std.U32) (me : Std.Usize) : Result (Option Std.Usize) := do
  let all ← seed_engine.program.members signers
  let i := alloc.vec.Vec.len all
  batch.rank_of_loop { start := 0#usize, «end» := i } me all none

/-- [nunatak_cores::batch::fits]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.fits_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (places : Std.Usize)
  (m : Std.Usize) (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U64)) v i
    let i1 := alloc.vec.Vec.len v1
    let i2 ← m * places
    let i3 ← i2 / 64#usize
    ok (cont (iter1, good && (i1 = i3)))

/-- [nunatak_cores::batch::fits]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.fits_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U64)) (places : Std.Usize)
  (m : Std.Usize) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => batch.fits_loop.body v places m iter1 good1)
    (iter, good)

/-- [nunatak_cores::batch::fits]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.fits
  (item : items.Item) (part : Std.Usize) (places : Std.Usize)
  (vectors : Std.Usize) (m : Std.Usize) (rank : Option Std.Usize) :
  Result Bool
  := do
  let good : Bool ←
    if item.part = part
    then
      let i := alloc.vec.Vec.len item.points
      if i = places
      then let i1 := alloc.vec.Vec.len item.bits
           ok (i1 = vectors)
      else ok false
    else ok false
  let i := alloc.vec.Vec.len item.bits
  let good1 ←
    batch.fits_loop { start := 0#usize, «end» := i } item.bits places m good
  if good1
  then
    if part > 0#usize
    then ok true
    else
      let i1 := alloc.vec.Vec.len item.g
      if i1 = profile.NONCE
      then
        let i2 := alloc.vec.Vec.len item.own
        let b := core.option.Option.is_some rank
        let i3 ← if b
                 then ok profile.NONCE
                 else ok 0#usize
        ok (i2 = i3)
      else ok false
  else ok false

/-- [nunatak_cores::batch::placed]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.placed
  {T : Type} (itemsHoldsInst : items.Holds T) (p : profile.Profile)
  (items1 : Slice T) (places : Slice Std.Usize) (all : Std.Usize)
  (part : Std.Usize) (vectors : Std.Usize) (m : Std.Usize)
  (rank : Option Std.Usize) :
  Result Bool
  := do
  let size ←
    if part = 0#usize
    then ok profile.NONCE
    else profile.Profile.block p
  let i := Slice.len places
  if all < i
  then
    let i1 ← Slice.index_usize places all
    let t ← Slice.index_usize items1 i1
    let i2 ← itemsHoldsInst.item t
    batch.fits i2 part size vectors m rank
  else ok false

/-- [nunatak_cores::batch::carried]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.carried_loop.body
  {T : Type} (itemsHoldsInst : items.Holds T) (f : profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot) (items1 : Slice T)
  (places : Slice Std.Usize) (m : Std.Usize) (rank : Option Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (used : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Bool)
    (Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (used, good))
  | some i9 =>
    let i10 ← 1#usize + i2
    let k ← i9 / i10
    let i11 ← 1#usize + i2
    let part ← i9 % i11
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v2 part
    match o1 with
    | layout.Origin.New _ => ok (cont (iter1, used, good))
    | layout.Origin.Carried _ all =>
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
          v1 0#usize
      let i12 ← lift (UScalar.cast_fromBool .Usize (part > 0#usize))
      let v3 ← Array.index_usize s.carried i12
      let vectors := alloc.vec.Vec.len v3
      let b1 ←
        batch.placed itemsHoldsInst
          {
            form := f,
            n := i,
            f := i1,
            stages := i2,
            nonce_digits := i3,
            block_digits := i4,
            middle := i5,
            cell_bits := i6,
            masks := a,
            slots := i7,
            approvers := i8,
            sealed := b
          } items1 places all part vectors m rank
      let used1 ← used + 1#usize
      ok (cont (iter1, used1, good && b1))

/-- [nunatak_cores::batch::carried]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.carried_loop
  {T : Type} (itemsHoldsInst : items.Holds T)
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot) (items1 : Slice T)
  (places : Slice Std.Usize) (m : Std.Usize) (rank : Option Std.Usize)
  (used : Std.Usize) (good : Bool) :
  Result (Std.Usize × Bool)
  := do
  loop
    (fun (iter1, used1, good1) => batch.carried_loop.body itemsHoldsInst f i i1
      i2 i3 i4 i5 i6 a i7 i8 b v v1 items1 places m rank iter1 used1 good1)
    (iter, used, good)

/-- [nunatak_cores::batch::carried]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.carried
  {T : Type} (itemsHoldsInst : items.Holds T) (p : profile.Profile)
  (layout1 : layout.Layout) (items1 : Slice T) (places : Slice Std.Usize)
  (m : Std.Usize) (rank : Option Std.Usize) :
  Result (Option Std.Usize)
  := do
  let i := alloc.vec.Vec.len layout1.from
  let i1 ← 1#usize + p.stages
  let i2 ← i * i1
  let (used, good) ←
    batch.carried_loop itemsHoldsInst { start := 0#usize, «end» := i2 } 
      p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle
      p.cell_bits p.masks p.slots p.approvers p.sealed layout1.from
      layout1.slots items1 places m rank 0#usize true
  if good
  then ok (some used)
  else ok none

/-- [nunatak_cores::batch::take]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.take_loop.body
  {T : Type} (itemsHoldsInst : items.Holds T) (r : profile.Roles)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot)
  (p : (seed_engine.program.Place × seed_engine.program.Public))
  (o : Option seed_engine.program.Public) (v2 : alloc.vec.Vec layout.Tags)
  (order : items.Order) (items1 : Slice T) (places : Slice Std.Usize)
  (m : Std.Usize) (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (parts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : batch.Taken) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Taken)
    batch.Taken)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done out)
  | some i =>
    let k ← i / parts
    let part ← i % parts
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) v k
    let o2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v3 part
    let v4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Option items.Name))) order.attempts k
    let o3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
        items.Name)) v4 part
    match o2 with
    | layout.Origin.New _ => ok (cont (iter1, out))
    | layout.Origin.Carried x all =>
      match o3 with
      | none => ok (cont (iter1, out))
      | some «name» =>
        let i1 ← Slice.index_usize places all
        let t ← Slice.index_usize items1 i1
        let item ← itemsHoldsInst.item t
        let s := alloc.vec.Vec.deref batches
        let out1 ← batch.Taken.name_of out s «name».batch item.rid
        let i2 ← lift (UScalar.cast_fromBool .Usize (part > 0#usize))
        let out2 ←
          batch.Taken.bits_of out1
            {
              roles := r,
              «from» := v,
              slots := v1,
              difference := p,
              voids := o,
              tags := v2
            } item i2 x m
        let out3 ← batch.Taken.values_of out2 item k part
        ok (cont (iter1, out3))

/-- [nunatak_cores::batch::take]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.take_loop
  {T : Type} (itemsHoldsInst : items.Holds T)
  (iter : core.ops.range.Range Std.Usize) (r : profile.Roles)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot)
  (p : (seed_engine.program.Place × seed_engine.program.Public))
  (o : Option seed_engine.program.Public) (v2 : alloc.vec.Vec layout.Tags)
  (order : items.Order) (items1 : Slice T) (places : Slice Std.Usize)
  (m : Std.Usize) (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (parts : Std.Usize) (out : batch.Taken) :
  Result batch.Taken
  := do
  loop
    (fun (iter1, out1) => batch.take_loop.body itemsHoldsInst r v v1 p o v2
      order items1 places m batches parts iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::take]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.take
  {T : Type} (itemsHoldsInst : items.Holds T) (layout1 : layout.Layout)
  (plan : seed_engine.program.Plan) (order : items.Order) (items1 : Slice T)
  (places : Slice Std.Usize) (m : Std.Usize) :
  Result batch.Taken
  := do
  let batches ← items.Order.batches order
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      layout.Origin)) layout1.from 0#usize
  let parts := alloc.vec.Vec.len v
  let i := alloc.vec.Vec.len batches
  let out ← batch.Taken.new layout1 plan i m
  let i1 := alloc.vec.Vec.len layout1.from
  let i2 ← i1 * parts
  batch.take_loop itemsHoldsInst { start := 0#usize, «end» := i2 }
    layout1.roles layout1.from layout1.slots layout1.difference layout1.voids
    layout1.tags order items1 places m batches parts out

/-- [nunatak_cores::batch::seed]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.seed
  (share : key.Share) (rid : Array Std.U8 64#usize) (fresh : Slice Std.U8)
  (k : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  if share.group.profile.sealed
  then
    let out := Array.repeat 64#usize 0#u8
    let i ← lift (UScalar.cast .U8 share.me)
    let i1 ← lift (UScalar.cast .U8 k)
    let s ← lift (Array.to_slice share.group.kid)
    let s1 ← lift (Array.to_slice rid)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
    let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
    let s4 ← seed_engine.hash.prf share.own (Rust.toStr "nunatak-cores/seed") s3
    let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let (_, s6) ← mldsa.keccak.Stream.squeeze s4 s5
    ok (to_slice_mut_back s6)
  else
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) share.own ()
    let i ← lift (UScalar.cast .U8 share.me)
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
    let s2 ← lift (Array.to_slice rid)
    let i1 ← lift (UScalar.cast .U8 k)
    let s3 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
    let s4 ←
      lift (Array.to_slice (Array.make 5#usize [ fresh, s, s1, s2, s3 ]))
    seed_engine.hash.digest (Rust.toStr "nunatak-cores/masks") s4

/-- [nunatak_cores::batch::masks]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.masks_loop0_loop0.body
  (first : Array (Array Std.U32 256#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (mask : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some i =>
    let a ← Array.index_usize first i
    let s ← lift (Array.to_slice a)
    let mask1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 mask s
    ok (cont (iter1, mask1))

/-- [nunatak_cores::batch::masks]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.masks_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (mask : alloc.vec.Vec Std.U32)
  (first : Array (Array Std.U32 256#usize) 5#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, mask1) => batch.masks_loop0_loop0.body first iter1 mask1)
    (iter, mask)

/-- [nunatak_cores::batch::masks]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.masks_loop0_loop1.body
  (second : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done low)
  | some i =>
    let a ← Array.index_usize second i
    let s ← lift (Array.to_slice a)
    let low1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 low s
    ok (cont (iter1, low1))

/-- [nunatak_cores::batch::masks]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.masks_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (low : alloc.vec.Vec Std.U32)
  (second : Array (Array Std.U32 256#usize) 6#usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, low1) => batch.masks_loop0_loop1.body second iter1 low1)
    (iter, low)

/-- [nunatak_cores::batch::masks]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.masks_loop0.body
  (share : key.Share) (rid : Array Std.U8 64#usize) (fresh : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (mask : alloc.vec.Vec Std.U32)
  (low : alloc.vec.Vec Std.U32) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32) × Bool) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (mask, low, good))
  | some k =>
    let seed ← batch.seed share rid fresh k
    let a := Array.repeat 256#usize 0#u32
    let first := Array.repeat 5#usize a
    let a1 := Array.repeat 256#usize 0#u32
    let second := Array.repeat 6#usize a1
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut first)
    let (s1, to_slice_mut_back1) ← lift (Array.to_slice_mut second)
    let (b, s2, s3) ← mldsa.sample.expand_s mldsa.params.Set.MlDsa65 seed s s1
    let second1 := to_slice_mut_back1 s3
    let first1 := to_slice_mut_back s2
    let mask1 ←
      batch.masks_loop0_loop0 { start := 0#usize, «end» := 5#usize } mask
        first1
    let low1 ←
      batch.masks_loop0_loop1 { start := 0#usize, «end» := 6#usize } low
        second1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) seed
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) first1
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) second1
    ok (cont (iter1, mask1, low1, good && b))

/-- [nunatak_cores::batch::masks]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.masks_loop0
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (rid : Array Std.U8 64#usize) (fresh : Slice Std.U8)
  (mask : alloc.vec.Vec Std.U32) (low : alloc.vec.Vec Std.U32) (good : Bool) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, mask1, low1, good1) => batch.masks_loop0.body share rid fresh
      iter1 mask1 low1 good1)
    (iter, mask, low, good)

/-- [nunatak_cores::batch::masks]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.masks
  (share : key.Share) (rid : Array Std.U8 64#usize) (fresh : Slice Std.U8)
  (count : Std.Usize) (mask : alloc.vec.Vec Std.U32)
  (low : alloc.vec.Vec Std.U32) :
  Result (Bool × (alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let (mask1, low1, good) ←
    batch.masks_loop0 { start := 0#usize, «end» := count } share rid fresh mask
      low true
  let b ← ct.open core.core.marker.CopyBool good
  ok (b, mask1, low1)

/-- [nunatak_cores::batch::own_masks]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.own_masks
  (share : key.Share) (rid : Array Std.U8 64#usize) (fresh : Slice Std.U8)
  (count : Std.Usize) (rank : Option Std.Usize) :
  Result (Option ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let b := core.option.Option.is_some rank
  let count1 ← if b
               then ok count
               else ok 0#usize
  let i ← count1 * profile.NONCE
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let mask ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← count1 * profile.CORE
  let v1 := alloc.vec.Vec.with_capacity Std.U32 i1
  let low ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let b1 ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq share.group.profile.form
      profile.Form.Exact
  let (mask1, low1, good) ←
    if b1
    then ok (mask, low, true)
    else
      do
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) mask
      let (v3, deref_mut_back1) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) low
      let (good1, v4, v5) ← batch.masks share rid fresh count1 v2 v3
      let low2 := deref_mut_back1 v5
      let mask2 := deref_mut_back v4
      ok (mask2, low2, good1)
  if good
  then ok (some (mask1, low1))
  else ok none

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::begin]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.begin
  {T : Type} (itemsHoldsInst : items.Holds T) (share : key.Share)
  (keys : seed_engine.keys.Keys) (salt : seed_engine.name.Salt)
  (request : seed_engine.name.Request) (order : items.Order) (items1 : Slice T)
  (places : Slice Std.Usize) (fresh : Array Std.U8 48#usize) (rules : Std.U64)
  :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let count := alloc.vec.Vec.len order.attempts
  let s ← seed_engine.keys.Terms.small keys.terms
  let r ←
    layout.Layout.new share.group.profile keys.terms request.preparers order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout1, plan) := val
    let rank ← batch.rank_of order.signers share.me
    let o ←
      batch.carried itemsHoldsInst share.group.profile layout1 items1 places
        s.m rank
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Used)
    | some used =>
      let i := Slice.len places
      if used != i
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let b ←
          core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8
            request.kid share.group.kid
        if b
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          if keys.me != share.me
          then ok (core.result.Result.Err seed_engine.Abort.Order)
          else
            let t ←
              batch.take itemsHoldsInst layout1 plan order items1 places s.m
            let s1 := alloc.vec.Vec.deref t.rids
            let s2 := alloc.vec.Vec.deref t.listed
            let v ← items.held s1 s2
            let s3 := alloc.vec.Vec.deref v
            let r1 ← seed_engine.run.Run.start keys salt request s3 plan
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let (run, out) := val1
              let a ← seed_engine.run.Run.impl.rid run
              let s4 ← lift (Array.to_slice fresh)
              let o1 ← batch.own_masks share a s4 count rank
              match o1 with
              | none => ok (core.result.Result.Err seed_engine.Abort.Test)
              | some p =>
                let (mask, low) := p
                let joint ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                    (alloc.vec.Vec.new Std.U32)
                let shared ←
                  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                    (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
                    (alloc.vec.Vec.new Std.U32)
                ok (core.result.Result.Ok
                  ({
                     run,
                     layout := layout1,
                     rank,
                     nonce := t.nonce,
                     core := t.core,
                     carried := t.bits,
                     g := t.g,
                     own := t.own,
                     mask,
                     low,
                     joint,
                     shared,
                     difference := (alloc.vec.Vec.new Std.U32)
                   }, out))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
                seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (batch.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::start]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.start
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (request : seed_engine.name.Request)
  (order : items.Order) (items1 : Slice pool.Held) (places : Slice Std.Usize)
  (fresh : Array Std.U8 48#usize) :
  Result (core.result.Result (batch.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  batch.Batch.begin pool.Held.Insts.Nunatak_coresItemsHolds share keys salt
    request order items1 places fresh 0#u64

/-- [nunatak_cores::batch::bit_forms]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.bit_forms_loop0.body
  (run : seed_engine.run.Run) (place : seed_engine.program.Place)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some s =>
    let k ← seed_engine.run.Run.slot_factor run place s
    let factors1 ← alloc.vec.Vec.push factors k
    ok (cont (iter1, factors1))

/-- [nunatak_cores::batch::bit_forms]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.bit_forms_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (place : seed_engine.program.Place) (factors : alloc.vec.Vec seed_engine.k.K)
  :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, factors1) => batch.bit_forms_loop0.body run place iter1
      factors1)
    (iter, factors)

/-- [nunatak_cores::batch::bit_forms]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.bit_forms_loop1_loop0.body
  (key1 : Slice seed_engine.k.K) (packed : Slice seed_engine.k.K)
  (words : Slice Std.Usize) (factors : alloc.vec.Vec seed_engine.k.K)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (form : seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.k.K)
    seed_engine.k.K)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done form)
  | some s =>
    let i ← Slice.index_usize words s
    let i1 ← s + 1#usize
    let i2 ← Slice.index_usize words i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) key1 { start := i, «end» := i2 }
    let i3 ← Slice.index_usize words s
    let i4 ← «at» + i3
    let i5 ← s + 1#usize
    let i6 ← Slice.index_usize words i5
    let i7 ← «at» + i6
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        seed_engine.k.K) packed { start := i4, «end» := i7 }
    let part ← seed_engine.k.K.dot s1 s2
    let k ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.k.K) factors s
    let k1 ← seed_engine.k.K.times part k
    let form1 ← seed_engine.k.K.plus form k1
    ok (cont (iter1, form1))

/-- [nunatak_cores::batch::bit_forms]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.bit_forms_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice seed_engine.k.K)
  (packed : Slice seed_engine.k.K) (words : Slice Std.Usize)
  (factors : alloc.vec.Vec seed_engine.k.K) (form : seed_engine.k.K)
  («at» : Std.Usize) :
  Result seed_engine.k.K
  := do
  loop
    (fun (iter1, form1) => batch.bit_forms_loop1_loop0.body key1 packed words
      factors «at» iter1 form1)
    (iter, form)

/-- [nunatak_cores::batch::bit_forms]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.bit_forms_loop1.body
  (key1 : Slice seed_engine.k.K) (packed : Slice seed_engine.k.K)
  (words : Slice Std.Usize) (slots : Std.Usize)
  (factors : alloc.vec.Vec seed_engine.k.K)
  (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.k.K)) (alloc.vec.Vec seed_engine.k.K))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some k =>
    let i ← Slice.index_usize words slots
    let «at» ← i * k
    let form ←
      batch.bit_forms_loop1_loop0 { start := 0#usize, «end» := slots } key1
        packed words factors seed_engine.k.K.ZERO «at»
    let forms1 ← alloc.vec.Vec.push forms form
    let _ ←
      zeroize.Zeroize.Blanket.zeroize
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes form
    ok (cont (iter1, forms1))

/-- [nunatak_cores::batch::bit_forms]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.bit_forms_loop1
  (iter : core.ops.range.Range Std.Usize) (key1 : Slice seed_engine.k.K)
  (packed : Slice seed_engine.k.K) (words : Slice Std.Usize)
  (slots : Std.Usize) (forms : alloc.vec.Vec seed_engine.k.K)
  (factors : alloc.vec.Vec seed_engine.k.K) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  loop
    (fun (iter1, forms1) => batch.bit_forms_loop1.body key1 packed words slots
      factors iter1 forms1)
    (iter, forms)

/-- [nunatak_cores::batch::bit_forms]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.bit_forms
  (run : seed_engine.run.Run) (place : seed_engine.program.Place)
  (key1 : Slice seed_engine.k.K) (packed : Slice seed_engine.k.K)
  (words : Slice Std.Usize) (count : Std.Usize) :
  Result (alloc.vec.Vec seed_engine.k.K)
  := do
  let i := Slice.len words
  let slots ← i - 1#usize
  let forms := alloc.vec.Vec.with_capacity seed_engine.k.K count
  let factors ←
    batch.bit_forms_loop0 { start := 0#usize, «end» := slots } run place
      (alloc.vec.Vec.new seed_engine.k.K)
  batch.bit_forms_loop1 { start := 0#usize, «end» := count } key1 packed words
    slots forms factors

/-- [nunatak_cores::batch::joined]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.joined_loop.body
  (run : seed_engine.run.Run) (l : layout.Slot) (m : Std.Usize) (k : Std.Usize)
  (lanes : Std.Usize) (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some e =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
    let i ← e * lanes
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.w e
    let s1 ← seed_engine.run.Run.bits run w
    let i1 ← k * lanes
    let s2 ← values.gather_bits s i s1 i1 m runs
    let planes1 := deref_mut_back s2
    ok (cont (iter1, planes1))

/-- [nunatak_cores::batch::joined]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.joined_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (l : layout.Slot) (m : Std.Usize) (k : Std.Usize) (lanes : Std.Usize)
  (planes : alloc.vec.Vec Std.U64)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, planes1) => batch.joined_loop.body run l m k lanes runs iter1
      planes1)
    (iter, planes)

/-- [nunatak_cores::batch::joined]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.joined
  (run : seed_engine.run.Run) (l : layout.Slot) (m : Std.Usize) (k : Std.Usize)
  (lanes : Std.Usize) (len : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  := do
  let i ← m * len
  let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let runs ←
    alloc.vec.Vec.push (alloc.vec.Vec.new (Std.Usize × Std.Usize)) (0#usize,
      lanes)
  let planes1 ←
    batch.joined_loop { start := 0#usize, «end» := 4#usize } run l m k lanes
      planes runs
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) planes1

/-- [nunatak_cores::batch::tags_of]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.tags_of
  (share : key.Share) (roles : profile.Roles) (v : Std.Usize) :
  Result Bool
  := do
  let i ← 2#usize * share.group.profile.f
  let i1 ← i + 1#usize
  let i2 ← profile.Roles.panel roles i1 v
  let i3 ← i2 >>> share.me
  let i4 ← lift (i3 &&& 1#u32)
  ok (i4 = 1#u32)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::bit_tags]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.bit_tags_loop0_loop0.body
  (i : Std.Usize) (z : Array seed_engine.k.K 8#usize) (len : Std.Usize)
  (planes : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (packed : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec seed_engine.k.K))) (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed)
  | some x =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) packed
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) planes
    let s := alloc.vec.Vec.deref v1
    let i1 ← 4#usize * x
    let k ← seed_engine.k.pack z i s len i1
    let v2 ← alloc.vec.Vec.push v k
    let packed1 := deref_mut_back v2
    ok (cont (iter1, packed1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::bit_tags]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.bit_tags_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (z : Array seed_engine.k.K 8#usize)
  (packed : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (len : Std.Usize) (planes : zeroize.Zeroizing (alloc.vec.Vec Std.U64)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, packed1) => batch.Batch.bit_tags_loop0_loop0.body i z len
      planes iter1 packed1)
    (iter, packed)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::bit_tags]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.bit_tags_loop0.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec layout.Slot) (i : Std.Usize)
  (i1 : Std.Usize) (small : seed_engine.small.Small)
  (words : alloc.vec.Vec Std.Usize) (z : Array seed_engine.k.K 8#usize)
  (iter : core.ops.range.Range Std.Usize)
  (packed : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec seed_engine.k.K))) (zeroize.Zeroizing (alloc.vec.Vec
    seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done packed)
  | some i2 =>
    let k ← i2 / i1
    let s ← i2 % i1
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let i3 ← s + 1#usize
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        words i3
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        words s
    let i6 ← i4 - i5
    let len ← 4#usize * i6
    let i7 ← Array.index_usize l.counts 1#usize
    let i8 ← i * i7
    let planes ← batch.joined r l small.m k i8 len
    let i9 ← len / 4#usize
    let packed1 ←
      batch.Batch.bit_tags_loop0_loop0 { start := 0#usize, «end» := i9 }
        small.m z packed len planes
    ok (cont (iter1, packed1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::bit_tags]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.bit_tags_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (i : Std.Usize) (i1 : Std.Usize)
  (small : seed_engine.small.Small) (words : alloc.vec.Vec Std.Usize)
  (z : Array seed_engine.k.K 8#usize)
  (packed : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  := do
  loop
    (fun (iter1, packed1) => batch.Batch.bit_tags_loop0.body r v i i1 small
      words z iter1 packed1)
    (iter, packed)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::bit_tags]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.bit_tags_loop1.body
  (i : Std.U32) (i1 : Std.U32) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec layout.Tags) (f : profile.Form) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i9 : Std.Usize) (i10 : Std.Usize) (b : Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (i11 : Std.Usize)
  (v3 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v4 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (v8 : alloc.vec.Vec seed_engine.k.K)
  (v9 : alloc.vec.Vec seed_engine.fq.F) (a5 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a6 : Array Std.U8 64#usize)
  (count : Std.Usize) (words : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.Usize) (all : Std.Usize)
  (packed : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K))
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done r)
  | some v10 =>
    let b1 ←
      batch.tags_of
        {
          group :=
            {
              profile :=
                {
                  form := f,
                  n := i2,
                  f := i3,
                  stages := i4,
                  nonce_digits := i5,
                  block_digits := i6,
                  middle := i7,
                  cell_bits := i8,
                  masks := a,
                  slots := i9,
                  approvers := i10,
                  sealed := b
                },
              holders := a1,
              kid := a2,
              pk := v2,
              tr := a3,
              a := m,
              t := a4
            },
          me := i11,
          s1 := v3,
          s2 := v4,
          tag := v5,
          bit_tag := v6,
          tags := v7,
          bit_tags := v8,
          sigmas := v9,
          own := a5,
          origin := o,
          setup := a6
        } { signers := i, preparers := i1, order := v } v10
    if b1
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Tags)
          v1 v10
      let (place, _) := t.bits
      let i12 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          signers v10
      let i13 ← all * i12
      let key1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          seed_engine.k.K) v8 { start := i13 }
      let v11 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) packed
      let s := alloc.vec.Vec.deref v11
      let s1 := alloc.vec.Vec.deref words
      let forms ← batch.bit_forms r place key1 s s1 count
      let r1 ← seed_engine.run.Run.hand_k r place forms
      ok (cont (iter1, r1))
    else ok (cont (iter1, r))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::bit_tags]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.bit_tags_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (i : Std.U32) (i1 : Std.U32) (v : alloc.vec.Vec Std.Usize)
  (v1 : alloc.vec.Vec layout.Tags) (f : profile.Form) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i9 : Std.Usize) (i10 : Std.Usize) (b : Bool) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v2 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (i11 : Std.Usize)
  (v3 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v4 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (v8 : alloc.vec.Vec seed_engine.k.K)
  (v9 : alloc.vec.Vec seed_engine.fq.F) (a5 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a6 : Array Std.U8 64#usize)
  (count : Std.Usize) (words : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.Usize) (all : Std.Usize)
  (packed : zeroize.Zeroizing (alloc.vec.Vec seed_engine.k.K)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1) => batch.Batch.bit_tags_loop1.body i i1 v v1 f i2 i3 i4 i5
      i6 i7 i8 a i9 i10 b a1 a2 v2 a3 m a4 i11 v3 v4 v5 v6 v7 v8 v9 a5 o a6
      count words signers all packed iter1 r1)
    (iter, r)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::bit_tags]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.bit_tags
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let count := alloc.vec.Vec.len self.layout.from
  let small ← profile.Profile.small share.group.profile
  let words ← profile.Profile.words share.group.profile
  let signers ← seed_engine.program.members self.layout.roles.signers
  let z ← seed_engine.k.K.powers small
  let all ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) words
      share.group.profile.slots
  let i ← all * count
  let v := alloc.vec.Vec.with_capacity seed_engine.k.K i
  let packed ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← count * share.group.profile.slots
  let packed1 ←
    batch.Batch.bit_tags_loop0 { start := 0#usize, «end» := i1 } self.run
      self.layout.slots share.group.profile.stages share.group.profile.slots
      small words z packed
  let i2 := alloc.vec.Vec.len signers
  let r ←
    batch.Batch.bit_tags_loop1 { start := 0#usize, «end» := i2 } self.run
      self.layout.roles.signers self.layout.roles.preparers
      self.layout.roles.order self.layout.tags share.group.profile.form
      share.group.profile.n share.group.profile.f share.group.profile.stages
      share.group.profile.nonce_digits share.group.profile.block_digits
      share.group.profile.middle share.group.profile.cell_bits
      share.group.profile.masks share.group.profile.slots
      share.group.profile.approvers share.group.profile.sealed
      share.group.holders share.group.kid share.group.pk share.group.tr
      share.group.a share.group.t share.me share.s1 share.s2 share.tag
      share.bit_tag share.tags share.bit_tags share.sigmas share.own
      share.origin share.setup count words signers all packed1
  ok { self with run := r }

/-- [nunatak_cores::batch::piece_of]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.piece_of
  (masks : layout.Masks) (j : Std.Usize) (side : Std.Usize) :
  Result layout.Piece
  := do
  if side = 0#usize
  then
    let (p, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (layout.Piece
        × layout.Piece)) masks.pieces j
    ok p
  else
    let (_, p) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (layout.Piece
        × layout.Piece)) masks.pieces j
    ok p

/-- [nunatak_cores::batch::piece_in]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.piece_in_loop0.body
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) digits i
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let run1 ← seed_engine.run.Run.enter_bits run w v2
    let digits1 := index_mut_back v3
    ok (cont (iter1, run1, digits1))

/-- [nunatak_cores::batch::piece_in]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.piece_in_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, digits1) => batch.piece_in_loop0.body v iter1 run1
      digits1)
    (iter, run, digits)

/-- [nunatak_cores::batch::piece_in]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.piece_in_loop1.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec seed_engine.program.Wire)
  (i : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some i1 =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) part
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let s1 ← seed_engine.run.Run.known_bits run w
    let i2 ← i <<< i1
    let s2 ← values.add_plane s s1 i2
    let v2 := deref_mut_back1 s2
    let part1 := deref_mut_back v2
    ok (cont (iter1, part1))

/-- [nunatak_cores::batch::piece_in]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.piece_in_loop1
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Wire) (i : Std.U32)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, part1) => batch.piece_in_loop1.body run v i iter1 part1)
    (iter, part)

/-- [nunatak_cores::batch::piece_in]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.piece_in
  (run : seed_engine.run.Run) (piece : layout.Piece)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) (each : Std.Usize)
  (bits : Slice Std.U32) (sum : Slice Std.U32) :
  Result (seed_engine.run.Run × (Slice Std.U32))
  := do
  let v ← values.gather core.marker.CopyU32 bits each runs
  let part ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) part
  let s := alloc.vec.Vec.deref v1
  let i := alloc.vec.Vec.len piece.inputs
  let digits ← values.planes s i
  let i1 := alloc.vec.Vec.len piece.inputs
  let run1 ←
    batch.piece_in_loop0 { start := 0#usize, «end» := i1 } run piece.inputs
      digits
  let v2 ← values.gather core.marker.CopyU32 sum each runs
  let part1 ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
  let i2 := alloc.vec.Vec.len piece.random
  let part2 ←
    batch.piece_in_loop1 { start := 0#usize, «end» := i2 } run1 piece.random
      piece.odd part1
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) part2
  let s1 := alloc.vec.Vec.deref v3
  let sum1 ← values.scatter core.marker.CopyU32 sum each runs s1
  ok (run1, sum1)

/-- [nunatak_cores::batch::piece]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.piece_loop0.body
  (p : profile.Profile) (a : Array Std.U8 64#usize)
  (a1 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a2 : Array Std.U8 64#usize) (m : mldsa.ring.Matrix)
  (a3 : Array (Array Std.U32 256#usize) 6#usize) (i : Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a4 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a5 : Array Std.U8 64#usize) (side : Std.Usize)
  (rid : Array Std.U8 64#usize) (places : Std.Usize) (odd : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (sum : alloc.vec.Vec Std.U32)
  (bits : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ((alloc.vec.Vec
    Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (sum, bits))
  | some k =>
    let s ←
      batch.stream
        {
          group :=
            {
              profile := p,
              holders := a,
              kid := a1,
              pk := v,
              tr := a2,
              a := m,
              t := a3
            },
          me := i,
          s1 := v1,
          s2 := v2,
          tag := v3,
          bit_tag := v4,
          tags := v5,
          bit_tags := v6,
          sigmas := v7,
          own := a4,
          origin := o,
          setup := a5
        } rid k side
    let (v8, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) bits
    let (sum1, v9) ← batch.draw s odd places sum v8
    let bits1 := deref_mut_back v9
    ok (cont (iter1, sum1, bits1))

/-- [nunatak_cores::batch::piece]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.piece_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a2 : Array Std.U8 64#usize)
  (m : mldsa.ring.Matrix) (a3 : Array (Array Std.U32 256#usize) 6#usize)
  (i : Std.Usize) (v1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v2 : alloc.vec.Vec (Array Std.U32 256#usize))
  (v3 : alloc.vec.Vec seed_engine.fq.F) (v4 : alloc.vec.Vec seed_engine.k.K)
  (v5 : alloc.vec.Vec seed_engine.fq.F) (v6 : alloc.vec.Vec seed_engine.k.K)
  (v7 : alloc.vec.Vec seed_engine.fq.F) (a4 : Array Std.U8 32#usize)
  (o : seed_engine.keys.Origin) (a5 : Array Std.U8 64#usize) (side : Std.Usize)
  (sum : alloc.vec.Vec Std.U32) (rid : Array Std.U8 64#usize)
  (places : Std.Usize) (bits : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (odd : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (zeroize.Zeroizing (alloc.vec.Vec
    Std.U32)))
  := do
  loop
    (fun (iter1, sum1, bits1) => batch.piece_loop0.body p a a1 v a2 m a3 i v1
      v2 v3 v4 v5 v6 v7 a4 o a5 side rid places odd iter1 sum1 bits1)
    (iter, sum, bits)

/-- [nunatak_cores::batch::piece]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.piece_loop1.body
  (v : alloc.vec.Vec layout.Slot) (j : Std.Usize) (side : Std.Usize)
  (each : Std.Usize) (bits : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (sum : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec Std.U32)) (seed_engine.run.Run × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, sum))
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    match s1.masks with
    | none => ok (cont (iter1, run, sum))
    | some masks =>
      let p ← batch.piece_of masks j side
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
          v s
      let v1 ← Array.index_usize s2.runs side
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) bits
      let s3 := alloc.vec.Vec.deref v2
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
      let (run1, s5) ← batch.piece_in run p v1 each s3 s4
      let sum1 := deref_mut_back s5
      ok (cont (iter1, run1, sum1))

/-- [nunatak_cores::batch::piece]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.piece_loop1
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (j : Std.Usize) (side : Std.Usize)
  (sum : alloc.vec.Vec Std.U32) (each : Std.Usize)
  (bits : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (seed_engine.run.Run × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, run1, sum1) => batch.piece_loop1.body v j side each bits iter1
      run1 sum1)
    (iter, run, sum)

/-- [nunatak_cores::batch::piece]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.piece
  (run : seed_engine.run.Run) (share : key.Share) (layout1 : layout.Layout)
  (j : Std.Usize) (side : Std.Usize) (sum : alloc.vec.Vec Std.U32) :
  Result (seed_engine.run.Run × (alloc.vec.Vec Std.U32))
  := do
  let count := alloc.vec.Vec.len layout1.from
  let rid ← seed_engine.run.Run.impl.rid run
  let (places, each) ←
    if side = 0#usize
    then ok (profile.NONCE, profile.NONCE)
    else
      do
      let i ← profile.Profile.block share.group.profile
      ok (profile.CORE, i)
  let i ← count * places
  let v := alloc.vec.Vec.with_capacity Std.U32 i
  let bits ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 ← 2#usize * side
  let i2 ← Array.index_usize share.group.profile.masks i1
  let width ← lift (UScalar.cast .U32 i2)
  let i3 ← core.num.U32.trailing_zeros width
  let odd ← width >>> i3
  let (sum1, bits1) ←
    batch.piece_loop0 { start := 0#usize, «end» := count } share.group.profile
      share.group.holders share.group.kid share.group.pk share.group.tr
      share.group.a share.group.t share.me share.s1 share.s2 share.tag
      share.bit_tag share.tags share.bit_tags share.sigmas share.own
      share.origin share.setup side sum rid places bits odd
  batch.piece_loop1 { start := 0#usize, «end» := share.group.profile.slots }
    run layout1.slots j side sum1 each bits1

/-- [nunatak_cores::batch::read_dithers]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.read_dithers_loop.body
  (run : seed_engine.run.Run) (j : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some e =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) part
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i ← 3#usize * j
    let i1 ← i + e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let s1 ← seed_engine.run.Run.known_bits run w
    let i2 ← 1#u32 <<< e
    let s2 ← values.add_plane s s1 i2
    let v2 := deref_mut_back1 s2
    let part1 := deref_mut_back v2
    ok (cont (iter1, part1))

/-- [nunatak_cores::batch::read_dithers]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.read_dithers_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (j : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, part1) => batch.read_dithers_loop.body run j v iter1 part1)
    (iter, part)

/-- [nunatak_cores::batch::read_dithers]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.read_dithers
  (run : seed_engine.run.Run) (l : layout.Slot) (j : Std.Usize)
  (all : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  match l.nonces with
  | none => ok all
  | some new =>
    let p ← seed_engine.run.Run.impl.plan run
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) new.kept 0#usize
    let i ← seed_engine.program.Plan.count p w
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let part ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
    let part1 ←
      batch.read_dithers_loop { start := 0#usize, «end» := 3#usize } run j
        new.kept part
    let v1 ← Array.index_usize l.runs 0#usize
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) part1
    let s := alloc.vec.Vec.deref v2
    values.scatter core.marker.CopyU32 all profile.NONCE v1 s

/-- [nunatak_cores::batch::enter_dithers]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.enter_dithers_loop.body
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some e =>
    let v ← Array.index_usize a 0#usize
    let i ← 3#usize * j
    let i1 ← i + e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) digits e
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let run1 ← seed_engine.run.Run.enter_bits run w v2
    let digits1 := index_mut_back v3
    ok (cont (iter1, run1, digits1))

/-- [nunatak_cores::batch::enter_dithers]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.enter_dithers_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize) (j : Std.Usize)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, digits1) => batch.enter_dithers_loop.body a j iter1 run1
      digits1)
    (iter, run, digits)

/-- [nunatak_cores::batch::enter_dithers]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.enter_dithers
  (run : seed_engine.run.Run) (l : layout.Slot) (j : Std.Usize)
  (old : Slice Std.U32) :
  Result seed_engine.run.Run
  := do
  let v ← Array.index_usize l.carried 0#usize
  let b ← alloc.vec.Vec.is_empty Global v
  let count ← if b
              then ok 0#usize
              else ok 3#usize
  let v1 ← Array.index_usize l.runs 0#usize
  let v2 ← values.gather core.marker.CopyU32 old profile.NONCE v1
  let part ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) part
  let s := alloc.vec.Vec.deref v3
  let digits ← values.planes s count
  batch.enter_dithers_loop { start := 0#usize, «end» := count } run l.carried j
    digits

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.dithers_loop0.body
  (l : layout.Layout) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (old : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (layout.Layout × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, old))
  | some i =>
    let i1 ← i / profile.NONCE
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) l.from i1
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v 0#usize
    match o1 with
    | layout.Origin.New _ => ok (cont (iter1, old))
    | layout.Origin.Carried _ _ =>
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) old
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v2 i
      let i3 ← lift (UScalar.cast .U32 i2)
      let v3 ← alloc.vec.Vec.push v1 i3
      let old1 := deref_mut_back v3
      ok (cont (iter1, old1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.dithers_loop0
  (iter : core.ops.range.Range Std.Usize) (l : layout.Layout)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (old : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (layout.Layout × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, old1) => batch.Batch.dithers_loop0.body l z iter1 old1)
    (iter, old)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.dithers_loop1.body
  (v : alloc.vec.Vec layout.Slot) (j : Std.Usize)
  (old : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) old
    let s2 := alloc.vec.Vec.deref v1
    let r1 ← batch.enter_dithers r s1 j s2
    ok (cont (iter1, r1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.dithers_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (j : Std.Usize)
  (old : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1) => batch.Batch.dithers_loop1.body v j old iter1 r1)
    (iter, r)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.dithers_loop2.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec layout.Slot) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) all
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let s3 ← batch.read_dithers r s1 j s2
    let v2 := deref_mut_back1 s3
    let all1 := deref_mut_back v2
    ok (cont (iter1, all1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.dithers_loop2
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (j : Std.Usize)
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, all1) => batch.Batch.dithers_loop2.body r v j iter1 all1)
    (iter, all)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.dithers_loop3.body
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some i =>
    let i1 ← i / profile.NONCE
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) v i1
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v1 0#usize
    match o1 with
    | layout.Origin.New x =>
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) all
      let i2 ← x * profile.NONCE
      let i3 ← i % profile.NONCE
      let i4 ← i2 + i3
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2
          i4
      let (v3, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
          v3 i
      let i6 ← lift (UScalar.cast .U8 i5)
      let v4 := index_mut_back i6
      let z1 := deref_mut_back v4
      ok (cont (iter1, z1))
    | layout.Origin.Carried _ _ => ok (cont (iter1, z))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.dithers_loop3
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (all : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, z1) => batch.Batch.dithers_loop3.body v all iter1 z1)
    (iter, z)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::dithers]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.dithers
  (self : batch.Batch) (j : Std.Usize) : Result batch.Batch := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.own
  let i := alloc.vec.Vec.len v
  let v1 := alloc.vec.Vec.with_capacity Std.U32 i
  let old ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let v2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.own
  let i1 := alloc.vec.Vec.len v2
  let (l, old1) ←
    batch.Batch.dithers_loop0 { start := 0#usize, «end» := i1 } self.layout
      self.own old
  let i2 := alloc.vec.Vec.len l.slots
  let r ←
    batch.Batch.dithers_loop1 { start := 0#usize, «end» := i2 } self.run
      l.slots j old1
  let (r1, r2) ← seed_engine.run.Run.settle r
  let b ← core.result.Result.is_err r1
  if b
  then ok { self with run := r2, layout := l }
  else
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.own
    let i3 := alloc.vec.Vec.len v3
    let v4 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) old1
    let i4 := alloc.vec.Vec.len v4
    let i5 ← i3 - i4
    let v5 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i5
    let all ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v5
    let i6 := alloc.vec.Vec.len l.slots
    let all1 ←
      batch.Batch.dithers_loop2 { start := 0#usize, «end» := i6 } r2 
        l.slots j all
    let v6 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) self.own
    let i7 := alloc.vec.Vec.len v6
    let z ←
      batch.Batch.dithers_loop3 { start := 0#usize, «end» := i7 } l.from
        self.own all1
    ok { self with run := r2, layout := l, own := z }

/-- [nunatak_cores::batch::elements]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.elements_loop.body
  (first : Array (Array Std.U32 256#usize) 5#usize)
  (second : Array (Array Std.U32 256#usize) 6#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F)) (alloc.vec.Vec seed_engine.fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some s =>
    let s1 ← lift (Array.to_slice first)
    let s2 ← lift (Array.to_slice second)
    let f ← key.slot s1 s2 s
    let out1 ← alloc.vec.Vec.push out f
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::elements]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.elements_loop
  (iter : core.ops.range.Range Std.Usize)
  (first : Array (Array Std.U32 256#usize) 5#usize)
  (second : Array (Array Std.U32 256#usize) 6#usize)
  (out : alloc.vec.Vec seed_engine.fq.F) :
  Result (alloc.vec.Vec seed_engine.fq.F)
  := do
  loop
    (fun (iter1, out1) => batch.elements_loop.body first second iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::elements]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.elements
  (nonce : Slice Std.U32) (core1 : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F))
  := do
  let first ← batch.polys 5#usize nonce
  let second ← batch.polys 6#usize core1
  let out := alloc.vec.Vec.with_capacity seed_engine.fq.F key.SLOTS
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut first)
  let s1 ← mldsa.ring.vector_ntt s 5#usize
  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut second)
  let s3 ← mldsa.ring.vector_ntt s2 6#usize
  let second1 := to_slice_mut_back1 s3
  let first1 := to_slice_mut_back s1
  let out1 ←
    batch.elements_loop { start := 0#usize, «end» := key.SLOTS } first1 second1
      out
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) first1
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) second1
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes))
    out1

/-- [nunatak_cores::batch::residue_forms]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.residue_forms_loop0.body
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.fq.F))) (alloc.vec.Vec (alloc.vec.Vec
    seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some _ =>
    let v := alloc.vec.Vec.with_capacity seed_engine.fq.F count
    let forms1 ← alloc.vec.Vec.push forms v
    ok (cont (iter1, forms1))

/-- [nunatak_cores::batch::residue_forms]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.residue_forms_loop0
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, forms1) => batch.residue_forms_loop0.body count iter1 forms1)
    (iter, forms)

/-- [nunatak_cores::batch::residue_forms]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.residue_forms_loop1_loop0.body
  (share : key.Share) (i : Std.U32) (i1 : Std.U32)
  (v : alloc.vec.Vec Std.Usize) (signers : alloc.vec.Vec Std.Usize)
  (slots : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F))
  (iter : core.ops.range.Range Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.fq.F))) (key.Share × (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.fq.F))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, forms))
  | some v1 =>
    let b ←
      batch.tags_of share { signers := i, preparers := i1, order := v } v1
    if b
    then
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec seed_engine.fq.F)) forms v1
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          signers v1
      let i3 ← key.SLOTS * i2
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
          seed_engine.fq.F) share.tags { start := i3 }
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice seed_engine.fq.F) s
          { «end» := key.SLOTS }
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes)) slots
      let s2 := alloc.vec.Vec.deref v3
      let f ← seed_engine.fq.F.dot s1 s2
      let v4 ← alloc.vec.Vec.push v2 f
      let forms1 := index_mut_back v4
      ok (cont (iter1, forms1))
    else ok (cont (iter1, forms))

/-- [nunatak_cores::batch::residue_forms]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.residue_forms_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (share : key.Share) (i : Std.U32)
  (i1 : Std.U32) (v : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  (slots : zeroize.Zeroizing (alloc.vec.Vec seed_engine.fq.F)) :
  Result (key.Share × (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)))
  := do
  loop
    (fun (iter1, forms1) => batch.residue_forms_loop1_loop0.body share i i1 v
      signers slots iter1 forms1)
    (iter, forms)

/-- [nunatak_cores::batch::residue_forms]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.residue_forms_loop1.body
  (i : Std.U32) (i1 : Std.U32) (v : alloc.vec.Vec Std.Usize)
  (nonce : Slice Std.U32) (core1 : Slice Std.U32)
  (signers : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (share : key.Share) (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × key.Share ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))) (alloc.vec.Vec
    (alloc.vec.Vec seed_engine.fq.F)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done forms)
  | some k =>
    let i2 ← profile.NONCE * k
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) nonce
        { start := i2 }
    let i3 ← profile.CORE * k
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32) core1
        { start := i3 }
    let slots ← batch.elements s s1
    let i4 := alloc.vec.Vec.len signers
    let (share1, forms1) ←
      batch.residue_forms_loop1_loop0 { start := 0#usize, «end» := i4 } share i
        i1 v signers forms slots
    ok (cont (iter1, share1, forms1))

/-- [nunatak_cores::batch::residue_forms]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.residue_forms_loop1
  (iter : core.ops.range.Range Std.Usize) (share : key.Share) (i : Std.U32)
  (i1 : Std.U32) (v : alloc.vec.Vec Std.Usize) (nonce : Slice Std.U32)
  (core1 : Slice Std.U32) (signers : alloc.vec.Vec Std.Usize)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  := do
  loop
    (fun (iter1, share1, forms1) => batch.residue_forms_loop1.body i i1 v nonce
      core1 signers iter1 share1 forms1)
    (iter, share, forms)

/-- [nunatak_cores::batch::residue_forms]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.residue_forms
  (share : key.Share) (roles : profile.Roles) (nonce : Slice Std.U32)
  (core1 : Slice Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))
  := do
  let i := Slice.len nonce
  let count ← i / profile.NONCE
  let signers ← seed_engine.program.members roles.signers
  let i1 := alloc.vec.Vec.len signers
  let forms ←
    batch.residue_forms_loop0 { start := 0#usize, «end» := i1 } count
      (alloc.vec.Vec.new (alloc.vec.Vec seed_engine.fq.F))
  batch.residue_forms_loop1 { start := 0#usize, «end» := count } share
    roles.signers roles.preparers roles.order nonce core1 signers forms

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::residue_tags]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.residue_tags_loop.body
  (r : profile.Roles) (v : alloc.vec.Vec layout.Tags) (share : key.Share)
  (iter : core.ops.range.Range Std.Usize) (r1 : seed_engine.run.Run)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F))) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r1)
  | some v1 =>
    let b ← batch.tags_of share r v1
    if b
    then
      let t ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Tags)
          v v1
      let (p, _) := t.residues
      let (v2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec seed_engine.fq.F)) forms v1
      let (v3, v4) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault seed_engine.fq.F)
          v2
      let r2 ← seed_engine.run.Run.hand_f r1 p v3
      let forms1 := index_mut_back v4
      ok (cont (iter1, r2, forms1))
    else ok (cont (iter1, r1, forms))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::residue_tags]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.residue_tags_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (r1 : profile.Roles) (v : alloc.vec.Vec layout.Tags) (share : key.Share)
  (forms : alloc.vec.Vec (alloc.vec.Vec seed_engine.fq.F)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r2, forms1) => batch.Batch.residue_tags_loop.body r1 v share
      iter1 r2 forms1)
    (iter, r, forms)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::residue_tags]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.residue_tags
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.nonce
  let s := alloc.vec.Vec.deref v
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let s1 := alloc.vec.Vec.deref v1
  let forms ← batch.residue_forms share self.layout.roles s s1
  let i := alloc.vec.Vec.len forms
  let r ←
    batch.Batch.residue_tags_loop { start := 0#usize, «end» := i } self.run
      self.layout.roles self.layout.tags share forms
  ok { self with run := r }

/-- [nunatak_cores::batch::summed]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.summed_loop0_loop0_loop0.body
  (xi : Slice Std.U32) (sign1 : Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (line : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done line)
  | some l =>
    let i ←
      if sign1 > 0#i32
      then
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) line
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            l
        let i2 ← Slice.index_usize xi l
        mldsa.ring.add i1 i2
      else
        do
        let v ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) line
        let i1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
            l
        let i2 ← Slice.index_usize xi l
        mldsa.ring.sub i1 i2
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) line
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        l
    let v1 := index_mut_back i
    let line1 := deref_mut_back v1
    ok (cont (iter1, line1))

/-- [nunatak_cores::batch::summed]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.summed_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (line : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (xi : Slice Std.U32)
  (sign1 : Std.I32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, line1) => batch.summed_loop0_loop0_loop0.body xi sign1 iter1
      line1)
    (iter, line)

/-- [nunatak_cores::batch::summed]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.summed_loop0_loop0.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec seed_engine.program.Wire)
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (lanes : Std.Usize)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (line : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done line)
  | some i =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i
    let xi ← seed_engine.run.Run.residues run w
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I32)) matrix r
    let sign1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I32) v1 i
    let i1 ← if sign1 = 0#i32
             then ok 0#usize
             else ok lanes
    let line1 ←
      batch.summed_loop0_loop0_loop0 { start := 0#usize, «end» := i1 } line xi
        sign1
    ok (cont (iter1, line1))

/-- [nunatak_cores::batch::summed]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.summed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (lanes : Std.Usize)
  (r : Std.Usize) (line : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, line1) => batch.summed_loop0_loop0.body run v matrix lanes r
      iter1 line1)
    (iter, line)

/-- [nunatak_cores::batch::summed]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.summed_loop0_loop1.body
  (i : Std.Usize) (i1 : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (r : Std.Usize) (line : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some x =>
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) out
    let i2 ← x * i
    let i3 ← i2 + «at»
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v { start := i3 }
    let (_, i4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let (s1, index_mut_back1) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s
        { «end» := i4 }
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) line
    let i5 ← x * i1
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v1 { start := i5 }
    let (_, i6) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let s3 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s2
        { «end» := i6 }
    let s4 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s1 s3
    let s5 := index_mut_back1 s4
    let v2 := index_mut_back s5
    let out1 := deref_mut_back v2
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::summed]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.summed_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) («at» : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (r : Std.Usize)
  (line : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => batch.summed_loop0_loop1.body i i1 runs «at» r line
      iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::summed]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.summed_loop0.body
  (run : seed_engine.run.Run) (i : Std.Usize) (i1 : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (lanes : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 lanes
    let line ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
    let i2 := alloc.vec.Vec.len v
    let line1 ←
      batch.summed_loop0_loop0 { start := 0#usize, «end» := i2 } run v matrix
        lanes r line
    let i3 ← lanes / i1
    let out1 ←
      batch.summed_loop0_loop1 { start := 0#usize, «end» := i3 } i i1 runs «at»
        out r line1
    let (_, i4) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.Usize ×
        Std.Usize)) runs r
    let at1 ← «at» + i4
    ok (cont (iter1, at1, out1))

/-- [nunatak_cores::batch::summed]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.summed_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (i : Std.Usize) (i1 : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize))
  (matrix : alloc.vec.Vec (alloc.vec.Vec Std.I32)) (lanes : Std.Usize)
  («at» : Std.Usize) (out : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, at1, out1) => batch.summed_loop0.body run i i1 v runs matrix
      lanes iter1 at1 out1)
    (iter, «at», out)

/-- [nunatak_cores::batch::summed]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.summed
  (run : seed_engine.run.Run) (p : profile.Profile) (new : layout.Fresh)
  (runs : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  let c ← profile.Profile.chain p
  let (matrix, _) ← profile.Chain.matrix c
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) new.xi 0#usize
  let s ← seed_engine.run.Run.residues run w
  let lanes := Slice.len s
  let i ← lanes / new.groups
  let i1 ← i * new.places
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i1
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i2 := alloc.vec.Vec.len matrix
  batch.summed_loop0 { start := 0#usize, «end» := i2 } run new.places
    new.groups new.xi runs matrix lanes 0#usize out

/-- [nunatak_cores::batch::digits_of]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.digits_of_loop.body
  (xi : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (both : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done both)
  | some l =>
    let i ← Slice.index_usize xi l
    let i1 ← values.preimage i
    let i2 ← Slice.index_usize xi l
    let i3 ← core.num.U32.wrapping_neg i2
    let i4 ← i3 <<< 23#i32
    let (v, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) both
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        l
    let i5 ← lift (i1 ||| i4)
    let v1 := index_mut_back i5
    let both1 := deref_mut_back v1
    ok (cont (iter1, both1))

/-- [nunatak_cores::batch::digits_of]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.digits_of_loop
  (iter : core.ops.range.Range Std.Usize) (xi : Slice Std.U32)
  (both : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, both1) => batch.digits_of_loop.body xi iter1 both1)
    (iter, both)

/-- [nunatak_cores::batch::digits_of]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.digits_of
  (xi : Slice Std.U32) (count : Std.Usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let i := Slice.len xi
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let both ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
  let i1 := Slice.len xi
  let both1 ← batch.digits_of_loop { start := 0#usize, «end» := i1 } xi both
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) both1
  let s := alloc.vec.Vec.deref v1
  let v2 ← values.planes s count
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
    U64.Insts.ZeroizeDefaultIsZeroes))) v2

/-- [nunatak_cores::batch::deal_one]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.deal_one_loop0.body
  (v : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (digits : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some b =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        seed_engine.program.Wire)) v i
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v1 b
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) digits
    let i1 ← lift (UScalar.cast_fromBool .Usize (b > 22#usize))
    let i2 ← b + i1
    let (v3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v2 i2
    let (v4, v5) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v3
    let run1 ← seed_engine.run.Run.enter_bits run w v4
    let v6 := index_mut_back v5
    let digits1 := deref_mut_back v6
    ok (cont (iter1, run1, digits1))

/-- [nunatak_cores::batch::deal_one]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.deal_one_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire)) (i : Std.Usize)
  (digits : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, digits1) => batch.deal_one_loop0.body v i iter1 run1
      digits1)
    (iter, run, digits)

/-- [nunatak_cores::batch::deal_one]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.deal_one_loop1.body
  (i : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (digits : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some d =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v d
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) digits
    let i1 ← 23#usize - i
    let i2 ← i1 + d
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v1 i2
    let (v3, v4) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v2
    let run1 ← seed_engine.run.Run.enter_bits run w v3
    let v5 := index_mut_back v4
    let digits1 := deref_mut_back v5
    ok (cont (iter1, run1, digits1))

/-- [nunatak_cores::batch::deal_one]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.deal_one_loop1
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (i : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  (digits : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1, digits1) => batch.deal_one_loop1.body i v iter1 run1
      digits1)
    (iter, run, digits)

/-- [nunatak_cores::batch::deal_one]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.deal_one
  (run : seed_engine.run.Run) (new : layout.Fresh) (i : Std.Usize) :
  Result seed_engine.run.Run
  := do
  let w ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Wire) new.xi i
  let s ← seed_engine.run.Run.known_residues run w
  let b ← core.slice.Slice.is_empty s
  if b
  then ok run
  else
    let w1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) new.xi i
    let s1 ← seed_engine.run.Run.known_residues run w1
    let i1 ← 23#usize + new.top
    let digits ← batch.digits_of s1 i1
    let i2 := alloc.vec.Vec.len new.inputs
    if i < i2
    then
      let i3 ← 22#usize + new.top
      batch.deal_one_loop0 { start := 0#usize, «end» := i3 } run new.inputs i
        digits
    else
      let i3 ← new.digits + new.top
      batch.deal_one_loop1 { start := 0#usize, «end» := i3 } run new.digits
        new.set digits

/-- [nunatak_cores::batch::deal]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.deal_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (v3 : alloc.vec.Vec seed_engine.program.Wire)
  (v4 : alloc.vec.Vec seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i4 =>
    let run1 ←
      batch.deal_one run
        {
          places := i,
          groups := i1,
          digits := i2,
          top := i3,
          xi := v,
          inputs := v1,
          set := v2,
          kept := v3,
          g := v4
        } i4
    ok (cont (iter1, run1))

/-- [nunatak_cores::batch::deal]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.deal_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (v1 : alloc.vec.Vec (alloc.vec.Vec seed_engine.program.Wire))
  (v2 : alloc.vec.Vec seed_engine.program.Wire)
  (v3 : alloc.vec.Vec seed_engine.program.Wire)
  (v4 : alloc.vec.Vec seed_engine.program.Public) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => batch.deal_loop.body i i1 i2 i3 v v1 v2 v3 v4 iter1
      run1)
    (iter, run)

/-- [nunatak_cores::batch::deal]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.deal
  (run : seed_engine.run.Run) (new : layout.Fresh) :
  Result seed_engine.run.Run
  := do
  let i := alloc.vec.Vec.len new.xi
  batch.deal_loop { start := 0#usize, «end» := i } run new.places new.groups
    new.digits new.top new.xi new.inputs new.set new.kept new.g

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::items]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.items_loop0_loop0.body
  (side : Std.Usize) (s : Std.Usize)
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
    Std.U64))) 2#usize))) (seed_engine.run.Run × (alloc.vec.Vec (Array
    (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) 2#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, v))
  | some i =>
    let v1 ← Array.index_usize a side
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v1 i
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U64))) 2#usize)) v
        s
    let (z, index_mut_back1) ← Array.index_mut_usize a1 side
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes))) z
    let (v3, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) v2 i
    let (v4, v5) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v3
    let r1 ← seed_engine.run.Run.give_bits r w v4
    let v6 := index_mut_back2 v5
    let z1 := deref_mut_back v6
    let a2 := index_mut_back1 z1
    let v7 := index_mut_back a2
    ok (cont (iter1, r1, v7))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::items]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.items_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) (side : Std.Usize) (s : Std.Usize)
  (a : Array (alloc.vec.Vec seed_engine.program.Wire) 2#usize) :
  Result (seed_engine.run.Run × (alloc.vec.Vec (Array (zeroize.Zeroizing
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) 2#usize)))
  := do
  loop
    (fun (iter1, r1, v1) => batch.Batch.items_loop0_loop0.body side s a iter1
      r1 v1)
    (iter, r, v)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::items]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.items_loop0.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (side : Std.Usize) (places : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × batch.Batch ×
    (zeroize.Zeroizing (alloc.vec.Vec Std.U32))) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × batch.Batch))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sums, self))
  | some s =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        self.layout.slots s
    let o1 ← layout.Slot.new_items l side
    let (r, sums1, r1, l1) ←
      match o1 with
      | none => ok (self.run, sums, iter1, l)
      | some new =>
        do
        let r2 ← batch.deal self.run new
        let v ← Array.index_usize l.runs side
        let part ←
          batch.summed r2
            {
              form := f,
              n := i,
              f := i1,
              stages := i2,
              nonce_digits := i3,
              block_digits := i4,
              middle := i5,
              cell_bits := i6,
              masks := a,
              slots := i7,
              approvers := i8,
              sealed := b
            } new v
        let sums2 ←
          if s = 0#usize
          then
            do
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U32.Insts.ZeroizeDefaultIsZeroes)) part
            let i9 := alloc.vec.Vec.len v1
            let i10 ← i9 / new.places
            let i11 ← i10 * places
            let v2 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i11
            zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
              (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v2
          else ok sums
        let (v1, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) sums2
        let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
        let v2 ← Array.index_usize l.runs side
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) part
        let s2 := alloc.vec.Vec.deref v3
        let s3 ← values.scatter core.marker.CopyU32 s1 places v2 s2
        let v4 := deref_mut_back1 s3
        let sums3 := deref_mut_back v4
        ok (r2, sums3, iter1, l)
    let v ← Array.index_usize l1.carried side
    let i9 := alloc.vec.Vec.len v
    let (r2, v1) ←
      batch.Batch.items_loop0_loop0 { start := 0#usize, «end» := i9 } r
        self.carried side s l1.carried
    ok (cont (r1, { self with run := r2, carried := v1 }, sums1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::items]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.items_loop0
  (iter : core.ops.range.Range Std.Usize) (self : batch.Batch)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (side : Std.Usize) (places : Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × batch.Batch)
  := do
  loop
    (fun (iter1, self1, sums1) => batch.Batch.items_loop0.body f i i1 i2 i3 i4
      i5 i6 a i7 i8 b side places iter1 self1 sums1)
    (iter, self, sums)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::items]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.items
  (self : batch.Batch) (p : profile.Profile) (side : Std.Usize)
  (places : Std.Usize) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × batch.Batch)
  := do
  let sums ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      (alloc.vec.Vec.new Std.U32)
  batch.Batch.items_loop0 { start := 0#usize, «end» := p.slots } self 
    p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle p.cell_bits
    p.masks p.slots p.approvers p.sealed side places sums

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::joined]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.joined
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let (sums, self1) ←
    batch.Batch.items self share.group.profile 0#usize profile.NONCE
  let s := alloc.vec.Vec.deref self1.layout.from
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) sums
  let s1 := alloc.vec.Vec.deref v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self1.nonce
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ← batch.place core.marker.CopyU32 s 0#usize profile.NONCE s1 s2
  let v2 := deref_mut_back1 s3
  let z := deref_mut_back v2
  let i ← profile.Profile.block share.group.profile
  let (sums1, self2) ←
    batch.Batch.items { self1 with nonce := z } share.group.profile 1#usize i
  let s4 := alloc.vec.Vec.deref self2.layout.from
  let i1 ← profile.Profile.block share.group.profile
  let v3 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) sums1
  let s5 := alloc.vec.Vec.deref v3
  let (v4, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self2.core
  let (s6, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
  let s7 ← batch.place core.marker.CopyU32 s4 1#usize i1 s5 s6
  let self3 ←
    match self2.rank with
    | none =>
      let v5 := deref_mut_back3 s7
      let z1 := deref_mut_back2 v5
      ok { self2 with core := z1 }
    | some j =>
      let v5 := deref_mut_back3 s7
      let z1 := deref_mut_back2 v5
      batch.Batch.dithers { self2 with core := z1 } j
  let (r, o, z1, z2) ←
    match self3.rank with
    | none => ok (self3.run, none, self3.mask, self3.low)
    | some j =>
      do
      let (r1, z3, z4) ←
        match share.group.profile.form with
        | profile.Form.Exact =>
          do
          let (v5, deref_mut_back4) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) self3.mask
          let (r2, v6) ← batch.piece self3.run share self3.layout j 0#usize v5
          let (v7, deref_mut_back5) ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U32.Insts.ZeroizeDefaultIsZeroes)) self3.low
          let (r3, v8) ← batch.piece r2 share self3.layout j 1#usize v7
          let z5 := deref_mut_back5 v8
          let z6 := deref_mut_back4 v6
          ok (r3, z6, z5)
        | profile.Form.Coarse => ok (self3.run, self3.mask, self3.low)
      ok (r1, self3.rank, z3, z4)
  batch.Batch.residue_tags
    { self3 with run := r, rank := o, mask := z1, low := z2 } share

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::round]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.round_loop.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec layout.Slot)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some s =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    match l.nonces with
    | none => ok (cont (iter1, all))
    | some new =>
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Public) new.g 0#usize
      let low ← seed_engine.run.Run.public_bits run p
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Public) new.g 1#usize
      let middle ← seed_engine.run.Run.public_bits run p1
      let p2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Public) new.g 2#usize
      let s1 ← seed_engine.run.Run.public_bits run p2
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut all)
      let s3 ← batch.rounding l count low middle s1 s2
      let all1 := deref_mut_back s3
      ok (cont (iter1, all1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::round]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.round_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (count : Std.Usize)
  (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => batch.Batch.round_loop.body run v count iter1 all1)
    (iter, all)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::round]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.round (self : batch.Batch) : Result batch.Batch := do
  let count ← batch.new_nonces self.layout
  let i ← count * profile.NONCE
  let all ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 := alloc.vec.Vec.len self.layout.slots
  let all1 ←
    batch.Batch.round_loop { start := 0#usize, «end» := i1 } self.run
      self.layout.slots count all
  let s := alloc.vec.Vec.deref self.layout.from
  let s1 := alloc.vec.Vec.deref all1
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.g)
  let s3 ← batch.place core.marker.CopyU8 s 0#usize profile.NONCE s1 s2
  let v := deref_mut_back s3
  ok { self with g := v }

/-- [nunatak_cores::batch::read_weights]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.read_weights
  (run : seed_engine.run.Run) (p : profile.Profile) (l : layout.Slot)
  (t : Std.Usize) (weights : Slice Std.U32) :
  Result (Slice Std.U32)
  := do
  match l.ties with
  | none => ok weights
  | some ties =>
    let i ← profile.Profile.block p
    let v ← Array.index_usize l.runs 1#usize
    let s ← seed_engine.run.Run.weights run ties.tie
    let v1 ← Slice.index_usize s t
    let s1 := alloc.vec.Vec.deref v1
    values.scatter core.marker.CopyU32 weights i v s1

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.factors_loop0_loop0.body
  (r : seed_engine.run.Run) (slots : alloc.vec.Vec layout.Slot)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (t : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (weights : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weights)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        slots s
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut weights)
    let s3 ←
      batch.read_weights r
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } s1 t s2
    let weights1 := deref_mut_back s3
    ok (cont (iter1, weights1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.factors_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (slots : alloc.vec.Vec layout.Slot) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (weights : alloc.vec.Vec Std.U32) (t : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, weights1) => batch.Batch.factors_loop0_loop0.body r slots f i
      i1 i2 i3 i4 i5 i6 a i7 i8 b t iter1 weights1)
    (iter, weights)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.factors_loop0_loop1.body
  (m : mldsa.ring.Matrix) (weights : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let i ← profile.CORE * k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) weights { start := i }
    let all1 ← batch.transposed m s all
    ok (cont (iter1, all1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.factors_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (m : mldsa.ring.Matrix)
  (weights : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, all1) => batch.Batch.factors_loop0_loop1.body m weights iter1
      all1)
    (iter, all)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.factors_loop0_loop2.body
  (slots : alloc.vec.Vec layout.Slot) (all : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U32)))) (alloc.vec.Vec (alloc.vec.Vec
    (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some s =>
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec (alloc.vec.Vec Std.U32))) factors s
    let s1 := alloc.vec.Vec.deref all
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        slots s
    let v1 ← Array.index_usize s2.runs 0#usize
    let v2 ← values.gather core.marker.CopyU32 s1 profile.NONCE v1
    let v3 ← alloc.vec.Vec.push v v2
    let factors1 := index_mut_back v3
    ok (cont (iter1, factors1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.factors_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (slots : alloc.vec.Vec layout.Slot)
  (factors : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (all : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, factors1) => batch.Batch.factors_loop0_loop2.body slots all
      iter1 factors1)
    (iter, factors)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.factors_loop0.body
  (r : seed_engine.run.Run) (slots : alloc.vec.Vec layout.Slot)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (m : mldsa.ring.Matrix)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (factors : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (weights : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (alloc.vec.Vec Std.U32))) × (alloc.vec.Vec Std.U32))
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some t =>
    let weights1 ←
      batch.Batch.factors_loop0_loop0 { start := 0#usize, «end» := i7 } r slots
        f i i1 i2 i3 i4 i5 i6 a i7 i8 b weights t
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i9 := alloc.vec.Vec.len v
    let all := alloc.vec.Vec.with_capacity Std.U32 i9
    let i10 := alloc.vec.Vec.len weights1
    let i11 ← i10 / profile.CORE
    let all1 ←
      batch.Batch.factors_loop0_loop1 { start := 0#usize, «end» := i11 } m
        weights1 all
    let factors1 ←
      batch.Batch.factors_loop0_loop2 { start := 0#usize, «end» := i7 } slots
        factors all1
    ok (cont (iter1, factors1, weights1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.factors_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (slots : alloc.vec.Vec layout.Slot)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (m : mldsa.ring.Matrix)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (factors : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  (weights : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32)))
  := do
  loop
    (fun (iter1, factors1, weights1) => batch.Batch.factors_loop0.body r slots
      z m f i i1 i2 i3 i4 i5 i6 a i7 i8 b iter1 factors1 weights1)
    (iter, factors, weights)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop body 4:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.factors_loop1.body
  (slots : alloc.vec.Vec layout.Slot) (iter : core.ops.range.Range Std.Usize)
  (r : seed_engine.run.Run)
  (factors : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))))
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        slots s
    match s1.ties with
    | none => ok (cont (iter1, r, factors))
    | some ties =>
      let (v, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec (alloc.vec.Vec Std.U32))) factors s
      let (v1, v2) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec
          Std.U32)) v
      let r1 ← seed_engine.run.Run.give_factors r ties.factors v1
      let factors1 := index_mut_back v2
      ok (cont (iter1, r1, factors1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]: loop 4:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.factors_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (slots : alloc.vec.Vec layout.Slot)
  (factors : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U32))) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1, factors1) => batch.Batch.factors_loop1.body slots iter1 r1
      factors1)
    (iter, r, factors)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::factors]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.factors
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let factors ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec
      (core.clone.CloneallocvecVec core.clone.CloneU32)) (alloc.vec.Vec.new
      (alloc.vec.Vec Std.U32)) share.group.profile.slots
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let i := alloc.vec.Vec.len v
  let weights ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let factors1 ←
    batch.Batch.factors_loop0
      { start := 0#usize, «end» := seed_engine.program.SUMS } self.run
      self.layout.slots self.nonce share.group.a share.group.profile.form
      share.group.profile.n share.group.profile.f share.group.profile.stages
      share.group.profile.nonce_digits share.group.profile.block_digits
      share.group.profile.middle share.group.profile.cell_bits
      share.group.profile.masks share.group.profile.slots
      share.group.profile.approvers share.group.profile.sealed factors weights
  let r ←
    batch.Batch.factors_loop1
      { start := 0#usize, «end» := share.group.profile.slots } self.run
      self.layout.slots factors1
  ok { self with run := r }

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::sides]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.sides_loop0.body
  (reply : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z)
  | some l =>
    let i ← Slice.index_usize reply l
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
    let i2 ← mldsa.ring.sub i i1
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v1 l
    let v2 := index_mut_back i2
    let z1 := deref_mut_back v2
    ok (cont (iter1, z1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::sides]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.sides_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (reply : Slice Std.U32) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, z1) => batch.Batch.sides_loop0.body reply iter1 z1)
    (iter, z)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::sides]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.sides_loop1.body
  (v : alloc.vec.Vec layout.Slot)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (f : profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    match s1.ties with
    | none => ok (cont (iter1, r))
    | some ties =>
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z
      let s2 := alloc.vec.Vec.deref v1
      let i9 ←
        profile.Profile.block
          {
            form := f,
            n := i,
            f := i1,
            stages := i2,
            nonce_digits := i3,
            block_digits := i4,
            middle := i5,
            cell_bits := i6,
            masks := a,
            slots := i7,
            approvers := i8,
            sealed := b
          }
      let s3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
          v s
      let v2 ← Array.index_usize s3.runs 1#usize
      let part ← values.gather core.marker.CopyU32 s2 i9 v2
      let r1 ← seed_engine.run.Run.give_residues r ties.side part
      ok (cont (iter1, r1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::sides]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.sides_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (f : profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1) => batch.Batch.sides_loop1.body v z f i i1 i2 i3 i4 i5 i6
      a i7 i8 b iter1 r1)
    (iter, r)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::sides]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.sides
  (self : batch.Batch) (p : profile.Profile) : Result batch.Batch := do
  let (_, p1) := self.layout.difference
  let reply ← seed_engine.run.Run.public_residues self.run p1
  let i := Slice.len reply
  let z ←
    batch.Batch.sides_loop0 { start := 0#usize, «end» := i } self.shared reply
  let r ←
    batch.Batch.sides_loop1 { start := 0#usize, «end» := p.slots } self.run
      self.layout.slots z p.form p.n p.f p.stages p.nonce_digits p.block_digits
      p.middle p.cell_bits p.masks p.slots p.approvers p.sealed
  let z1 ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) z
  ok { self with run := r, shared := z1 }

/-- [nunatak_cores::batch::nearest]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.nearest_loop.body
  (i : Std.Usize) (difference : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (index : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done index)
  | some l =>
    let i1 ← Slice.index_usize difference l
    let (i2, _) ← values.grid i1 i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        index l
    let index1 := index_mut_back i2
    ok (cont (iter1, index1))

/-- [nunatak_cores::batch::nearest]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.nearest_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (difference : Slice Std.U32) (index : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, index1) => batch.nearest_loop.body i difference iter1 index1)
    (iter, index)

/-- [nunatak_cores::batch::nearest]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.nearest
  (p : profile.Profile) (reply : Slice Std.U32) (difference : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let index ← alloc.slice.Slice.to_vec core.clone.CloneU32 reply
  let b ← profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Exact
  let i ← if b
          then ok (alloc.vec.Vec.len index)
          else ok 0#usize
  batch.nearest_loop { start := 0#usize, «end» := i } p.middle difference index

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::cells]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.cells_loop0_loop0.body
  (v : alloc.vec.Vec seed_engine.program.Public)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) v i
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) digits i
    let (v2, v3) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let r1 ← seed_engine.run.Run.give_public r p v2
    let digits1 := index_mut_back v3
    ok (cont (iter1, r1, digits1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::cells]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.cells_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Public)
  (digits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1, digits1) => batch.Batch.cells_loop0_loop0.body v iter1 r1
      digits1)
    (iter, r, digits)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::cells]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.cells_loop0.body
  (v : alloc.vec.Vec layout.Slot) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (index : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some s =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let s1 := alloc.vec.Vec.deref index
    let i9 ←
      profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let v1 ← Array.index_usize l.runs 1#usize
    let v2 ← values.gather core.marker.CopyU32 s1 i9 v1
    let s2 := alloc.vec.Vec.deref v2
    let digits ← values.planes s2 i5
    let r1 ←
      batch.Batch.cells_loop0_loop0 { start := 0#usize, «end» := i5 } r 
        l.j digits
    ok (cont (iter1, r1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::cells]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.cells_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (index : alloc.vec.Vec Std.U32)
  :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, r1) => batch.Batch.cells_loop0.body v f i i1 i2 i3 i4 i5 i6 a
      i7 i8 b index iter1 r1)
    (iter, r)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::cells]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.cells
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let (_, p) := self.layout.difference
  let reply ← seed_engine.run.Run.public_residues self.run p
  let s := alloc.vec.Vec.deref self.g
  let v ← batch.differences share.group reply s
  let s1 := alloc.vec.Vec.deref v
  let index ← batch.nearest share.group.profile reply s1
  let r ←
    batch.Batch.cells_loop0
      { start := 0#usize, «end» := share.group.profile.slots } self.run
      self.layout.slots share.group.profile.form share.group.profile.n
      share.group.profile.f share.group.profile.stages
      share.group.profile.nonce_digits share.group.profile.block_digits
      share.group.profile.middle share.group.profile.cell_bits
      share.group.profile.masks share.group.profile.slots
      share.group.profile.approvers share.group.profile.sealed index
  ok { self with run := r, difference := v }

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::after_sum]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.after_sum
  (self : batch.Batch) (share : key.Share) (done1 : Std.Usize) :
  Result batch.Batch
  := do
  let exact ←
    profile.Form.Insts.CoreCmpPartialEqForm.eq share.group.profile.form
      profile.Form.Exact
  let self1 ←
    if exact
    then
      do
      let p ← seed_engine.run.Run.impl.plan self.run
      let (p1, _) := self.layout.difference
      let i ← seed_engine.program.Plan.round p p1
      if done1 = i
      then batch.Batch.sides self share.group.profile
      else ok self
    else ok self
  let self2 ←
    if exact
    then
      do
      let p ← seed_engine.run.Run.impl.plan self1.run
      let o ← seed_engine.program.Plan.weights_ready p
      let b ←
        core.option.Option.Insts.CoreCmpPartialEqOption.eq
          core.cmp.PartialEqUsize (some done1) o
      if b
      then batch.Batch.factors self1 share
      else ok self1
    else ok self1
  let p ← seed_engine.run.Run.impl.plan self2.run
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
      self2.layout.slots 0#usize
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      seed_engine.program.Public) s.j 0#usize
  let i ← seed_engine.program.Plan.ready_public p p1
  if done1 = i
  then let self3 ← batch.Batch.round self2
       batch.Batch.cells self3 share
  else ok self2

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.share_part_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (iter : core.ops.range.Range Std.Usize)
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z1)
  | some l =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 l
    let i2 ← mldsa.ring.mul i1 batch.SIXTEENTH
    let i3 ← mldsa.ring.sub i i2
    let (v2, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        v2 l
    let v3 := index_mut_back i3
    let z2 := deref_mut_back v3
    ok (cont (iter1, z2))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.share_part_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, z2) => batch.Batch.share_part_loop0.body z iter1 z2)
    (iter, z1)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.share_part_loop1_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← profile.NONCE * k
    let i1 ← i + l
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i1
    let i3 ← mldsa.ring.mul i2 batch.EIGHTH
    let i4 ← l / 256#usize
    let i5 ← l % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize v i4
    let a1 ← Array.update a i5 i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.share_part_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, v1) => batch.Batch.share_part_loop1_loop0.body z k iter1 v1)
    (iter, v)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.share_part_loop1_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let i ← l / 256#usize
    let i1 ← l % 256#usize
    let a ← Array.index_usize v i
    let i2 ← Array.index_usize a i1
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i3 ← profile.NONCE * k
    let i4 ← i3 + l
    let i5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 i4
    let i6 ← mldsa.ring.sub i2 i5
    let i7 ← l / 256#usize
    let i8 ← l % 256#usize
    let (a1, index_mut_back) ← Array.index_mut_usize v i7
    let a2 ← Array.update a1 i8 i6
    let a3 := index_mut_back a2
    ok (cont (iter1, a3))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.share_part_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, v1) => batch.Batch.share_part_loop1_loop1.body z k iter1 v1)
    (iter, v)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.share_part_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (share : key.Share)
  (iter : core.ops.range.Range Std.Usize)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done z2)
  | some k =>
    let a := Array.repeat 256#usize 0#u32
    let v := Array.repeat 5#usize a
    let v1 ←
      batch.Batch.share_part_loop1_loop0
        { start := 0#usize, «end» := profile.NONCE } z k v
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let b ← alloc.vec.Vec.is_empty Global v2
    let i ← if b
            then ok 0#usize
            else ok profile.NONCE
    let v3 ←
      batch.Batch.share_part_loop1_loop1 { start := 0#usize, «end» := i } z1 k
        v1
    let (v4, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z2
    let i1 ← profile.CORE * k
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) v4 { start := i1 }
    let s1 ← batch.add_times share.group.a v3 s
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
    let v5 := index_mut_back s1
    let z3 := deref_mut_back v5
    ok (cont (iter1, z3))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.share_part_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (share : key.Share) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, z3) => batch.Batch.share_part_loop1.body z z1 share iter1 z3)
    (iter, z2)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::share_part]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.share_part
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let i := alloc.vec.Vec.len v
  let z ←
    batch.Batch.share_part_loop0 { start := 0#usize, «end» := i } self.core
      self.shared
  let v1 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let i1 := alloc.vec.Vec.len v1
  let i2 ← i1 / profile.CORE
  let z1 ←
    batch.Batch.share_part_loop1 { start := 0#usize, «end» := i2 } self.nonce
      self.joint z share
  ok { self with shared := z1 }

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.terms_loop0_loop0.body
  (r : seed_engine.run.Run) (j : Std.Usize)
  (v : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32))) (zeroize.Zeroizing (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some e =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) part
    let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
    let i ← 4#usize * j
    let i1 ← i + e
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v i1
    let s1 ← seed_engine.run.Run.known_bits r w
    let i2 ← 1#u32 <<< e
    let s2 ← values.add_plane s s1 i2
    let v2 := deref_mut_back1 s2
    let part1 := deref_mut_back v2
    ok (cont (iter1, part1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.terms_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (j : Std.Usize) (v : alloc.vec.Vec seed_engine.program.Wire)
  (part : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, part1) => batch.Batch.terms_loop0_loop0.body r j v iter1
      part1)
    (iter, part)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.terms_loop0.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec layout.Slot) (g : key.Group)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (key.Group × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (g, out))
  | some s =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let p ← seed_engine.run.Run.impl.plan r
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.dithers 0#usize
    let i ← seed_engine.program.Plan.count p w
    let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let part ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
    let part1 ←
      batch.Batch.terms_loop0_loop0 { start := 0#usize, «end» := 4#usize } r j
        l.dithers part
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let i1 ← profile.Profile.block g.profile
    let v2 ← Array.index_usize l.runs 1#usize
    let v3 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) part1
    let s2 := alloc.vec.Vec.deref v3
    let s3 ← values.scatter core.marker.CopyU32 s1 i1 v2 s2
    let out1 := deref_mut_back s3
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.terms_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (g : key.Group) (j : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (key.Group × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, out1) => batch.Batch.terms_loop0.body r v g j iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.terms_loop1.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out l
    let i1 ← mldsa.ring.mul i batch.SIXTEENTH
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v l
    let own ← mldsa.ring.add i1 i2
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 l
    let i4 ← mldsa.ring.mul weight i3
    let i5 ← mldsa.ring.add own i4
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out l
    let out1 := index_mut_back i5
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.terms_loop1
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (weight : Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.Batch.terms_loop1.body z z1 weight iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop body 4:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.terms_loop2_loop0.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (Array (Array Std.U32 256#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some l =>
    let v1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let i ← profile.NONCE * k
    let i1 ← i + l
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1 i1
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← mldsa.ring.Q - batch.EIGHTH
    let part ← mldsa.ring.mul i3 i4
    let v2 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z1
    let i5 ← profile.NONCE * k
    let i6 ← i5 + l
    let i7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i6
    let i8 ← mldsa.ring.sub part i7
    let i9 ← l / 256#usize
    let i10 ← l % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize v i9
    let a1 ← Array.update a i10 i8
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop 4:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.terms_loop2_loop0
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (v : Array (Array Std.U32 256#usize) 5#usize) :
  Result (Array (Array Std.U32 256#usize) 5#usize)
  := do
  loop
    (fun (iter1, v1) => batch.Batch.terms_loop2_loop0.body z z1 k iter1 v1)
    (iter, v)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.terms_loop2.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (g : key.Group)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let a := Array.repeat 256#usize 0#u32
    let v := Array.repeat 5#usize a
    let v1 ←
      batch.Batch.terms_loop2_loop0
        { start := 0#usize, «end» := profile.NONCE } z z1 k v
    let i ← profile.CORE * k
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) out { start := i }
    let s1 ← batch.add_times g.a v1 s
    let _ ←
      Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
    let out1 := index_mut_back s1
    ok (cont (iter1, out1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.terms_loop2
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (g : key.Group)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => batch.Batch.terms_loop2.body z z1 g iter1 out1)
    (iter, out)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::terms]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.terms
  (self : batch.Batch) (share : key.Share) (j : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × batch.Batch)
  := do
  let weight ← seed_engine.fq.lagrange self.layout.roles.signers share.me
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let i := alloc.vec.Vec.len v
  let out ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let i1 := alloc.vec.Vec.len self.layout.slots
  let (g, out1) ←
    batch.Batch.terms_loop0 { start := 0#usize, «end» := i1 } self.run
      self.layout.slots share.group j out
  let i2 := alloc.vec.Vec.len out1
  let out2 ←
    batch.Batch.terms_loop1 { start := 0#usize, «end» := i2 } self.low
      self.shared weight out1
  let i3 := alloc.vec.Vec.len out2
  let i4 ← i3 / profile.CORE
  let out3 ←
    batch.Batch.terms_loop2 { start := 0#usize, «end» := i4 } self.own
      self.mask g out2
  let z ←
    zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.low
  ok (out3, { self with low := z })

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::coarse_terms]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.coarse_terms_loop0.body
  (v : alloc.vec.Vec Std.U8) (share : key.Share)
  (centres : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (key.Share × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (share, terms))
  | some k =>
    let i ← profile.NONCE * k
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i }
    let s1 := alloc.vec.Vec.deref centres
    let i1 ← profile.CORE * k
    let (s2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U32) terms { start := i1 }
    let s3 ← batch.add_rounding share.group.a s s1 s2
    let terms1 := index_mut_back s3
    ok (cont (iter1, terms1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::coarse_terms]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.coarse_terms_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (share : key.Share) (terms : alloc.vec.Vec Std.U32)
  (centres : alloc.vec.Vec Std.U32) :
  Result (key.Share × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, terms1) => batch.Batch.coarse_terms_loop0.body v share centres
      iter1 terms1)
    (iter, terms)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::coarse_terms]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.coarse_terms_loop1.body
  (share : key.Share) (iter : core.ops.range.Range Std.Usize)
  (terms : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some l =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) terms
        l
    let i1 ← profile.Profile.centre share.group.profile
    let i2 ← mldsa.ring.add i i1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        terms l
    let terms1 := index_mut_back i2
    ok (cont (iter1, terms1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::coarse_terms]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.coarse_terms_loop1
  (iter : core.ops.range.Range Std.Usize) (share : key.Share)
  (terms : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, terms1) => batch.Batch.coarse_terms_loop1.body share iter1
      terms1)
    (iter, terms)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::coarse_terms]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.coarse_terms
  (self : batch.Batch) (share : key.Share) : Result batch.Batch := do
  match self.rank with
  | none => ok self
  | some j =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.core
    let i := alloc.vec.Vec.len v
    let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
    let z ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
    let self1 ← batch.Batch.share_part { self with shared := z } share
    let (terms, self2) ← batch.Batch.terms self1 share j
    let i1 ← lift (IScalar.hcast .U32 profile.G)
    let i2 ← mldsa.ring.Q - i1
    let centres ← alloc.vec.from_elem core.clone.CloneU32 i2 profile.NONCE
    let z1 ←
      zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self2.shared
    let i3 ←
      if j = 0#usize
      then let i4 := alloc.vec.Vec.len terms
           i4 / profile.CORE
      else ok 0#usize
    let (share1, terms1) ←
      batch.Batch.coarse_terms_loop0 { start := 0#usize, «end» := i3 } 
        self2.g share terms centres
    let i4 ← if j = 0#usize
             then ok (alloc.vec.Vec.len terms1)
             else ok 0#usize
    let terms2 ←
      batch.Batch.coarse_terms_loop1 { start := 0#usize, «end» := i4 } share1
        terms1
    let (p, _) := self2.layout.difference
    let r ← seed_engine.run.Run.hand_residues self2.run p terms2
    ok { self2 with run := r, shared := z1 }

/-- [nunatak_cores::batch::weigh]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.weigh_loop.body
  (bits : Slice Std.U32) (width : Std.U32)
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U32))
    (Slice Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «to»)
  | some i =>
    let i1 := Slice.len «to»
    let l ← i % i1
    let i2 := Slice.len «to»
    let d ← i / i2
    let i3 ← Slice.index_usize «to» l
    let i4 ← Slice.index_usize bits i
    let i5 ← width <<< d
    let i6 ← mldsa.ring.mul i4 i5
    let i7 ← mldsa.ring.add i3 i6
    let s ← Slice.update «to» l i7
    ok (cont (iter1, s))

/-- [nunatak_cores::batch::weigh]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.weigh_loop
  (iter : core.ops.range.Range Std.Usize) («to» : Slice Std.U32)
  (bits : Slice Std.U32) (width : Std.U32) :
  Result (Slice Std.U32)
  := do
  loop
    (fun (iter1, to1) => batch.weigh_loop.body bits width iter1 to1)
    (iter, «to»)

/-- [nunatak_cores::batch::weigh]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.weigh
  («to» : Slice Std.U32) (bits : Slice Std.U32) (width : Std.U32) :
  Result (Slice Std.U32)
  := do
  let i := Slice.len bits
  batch.weigh_loop { start := 0#usize, «end» := i } «to» bits width

/-- [nunatak_cores::batch::joint_part]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.joint_part
  (run : seed_engine.run.Run) (p : profile.Profile) (l : layout.Slot)
  (count : Std.Usize) (joint : Slice Std.U32) (shared : Slice Std.U32) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U32) ×
    (Slice Std.U32))
  := do
  match l.masks with
  | none => ok (core.result.Result.Ok (), joint, shared)
  | some masks =>
    match masks.joint with
    | none => ok (core.result.Result.Ok (), joint, shared)
    | some p1 =>
      let (a, squares) := p1
      let i ← Array.index_usize l.counts 0#usize
      let first ← count * i
      let i1 ← count * p.stages
      let i2 ← Array.index_usize l.counts 1#usize
      let second ← i1 * i2
      let all ← profile.Profile.joint_bits p first second
      let i3 ← Array.index_usize p.masks 1#usize
      let i4 ← core.num.Usize.trailing_zeros i3
      let digits ← lift (UScalar.cast .Usize i4)
      let s ← seed_engine.run.Run.residues run a
      let s1 ← seed_engine.run.Run.public_residues run squares
      let r ← seed_engine.roots.bits s s1 all
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 first
        let m ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v
        let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 second
        let m2 ←
          zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
        let (v2, deref_mut_back) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) m
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
        let v3 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) val
        let i5 ← digits * first
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            Std.U32) v3 { «end» := i5 }
        let i6 ← Array.index_usize p.masks 0#usize
        let i7 ← lift (UScalar.cast .U32 i6)
        let s4 ← batch.weigh s2 s3 i7
        let (v4, deref_mut_back2) ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) m2
        let (s5, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v4)
        let v5 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) val
        let i8 ← digits * first
        let s6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U32) v5 { start := i8, «end» := all }
        let i9 ← Array.index_usize p.masks 2#usize
        let i10 ← lift (UScalar.cast .U32 i9)
        let s7 ← batch.weigh s5 s6 i10
        let v6 ← Array.index_usize l.runs 0#usize
        let v7 := deref_mut_back1 s4
        let m1 := deref_mut_back v7
        let v8 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) m1
        let s8 := alloc.vec.Vec.deref v8
        let joint1 ←
          values.scatter core.marker.CopyU32 joint profile.NONCE v6 s8
        let i11 ← profile.Profile.block p
        let v9 ← Array.index_usize l.runs 1#usize
        let v10 := deref_mut_back3 s7
        let m21 := deref_mut_back2 v10
        let v11 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U32.Insts.ZeroizeDefaultIsZeroes)) m21
        let s9 := alloc.vec.Vec.deref v11
        let shared1 ← values.scatter core.marker.CopyU32 shared i11 v9 s9
        ok (core.result.Result.Ok (), joint1, shared1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r1, joint, shared)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::exact_terms]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.exact_terms_loop.body
  (r : seed_engine.run.Run) (v : alloc.vec.Vec layout.Slot) (f : profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (core.result.Result Unit seed_engine.Abort)) ((zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing (alloc.vec.Vec Std.U32)) ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, z1, state))
  | some s =>
    let b1 ← core.result.Result.is_ok state
    if b1
    then
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
          v s
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z
      let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let (v2, deref_mut_back2) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) z1
      let (s2, deref_mut_back3) ← lift (alloc.vec.Vec.deref_mut v2)
      let (state1, s3, s4) ←
        batch.joint_part r
          {
            form := f,
            n := i,
            f := i1,
            stages := i2,
            nonce_digits := i3,
            block_digits := i4,
            middle := i5,
            cell_bits := i6,
            masks := a,
            slots := i7,
            approvers := i8,
            sealed := b
          } l count s1 s2
      let v3 := deref_mut_back3 s4
      let z2 := deref_mut_back2 v3
      let v4 := deref_mut_back1 s3
      let z3 := deref_mut_back v4
      ok (cont (iter1, z3, z2, state1))
    else ok (cont (iter1, z, z1, state))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::exact_terms]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.exact_terms_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (f : profile.Form)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (count : Std.Usize) (state : core.result.Result Unit seed_engine.Abort) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U32)) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U32)) × (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, z2, z3, state1) => batch.Batch.exact_terms_loop.body r v f i
      i1 i2 i3 i4 i5 i6 a i7 i8 b count iter1 z2 z3 state1)
    (iter, z, z1, state)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::exact_terms]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.exact_terms
  (self : batch.Batch) (share : key.Share) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let count := alloc.vec.Vec.len self.layout.from
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.core
  let i := alloc.vec.Vec.len v
  let v1 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i
  let z ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v1
  let i1 ← Array.index_usize share.group.profile.masks 1#usize
  let i2 ← core.num.Usize.trailing_zeros i1
  let z1 ←
    if i2 > 0#u32
    then
      do
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) self.nonce
      let i3 := alloc.vec.Vec.len v2
      let v3 ← alloc.vec.from_elem core.clone.CloneU32 0#u32 i3
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) v3
    else ok self.joint
  let (z2, z3, state) ←
    batch.Batch.exact_terms_loop
      { start := 0#usize, «end» := share.group.profile.slots } self.run
      self.layout.slots z1 z share.group.profile.form share.group.profile.n
      share.group.profile.f share.group.profile.stages
      share.group.profile.nonce_digits share.group.profile.block_digits
      share.group.profile.middle share.group.profile.cell_bits
      share.group.profile.masks share.group.profile.slots
      share.group.profile.approvers share.group.profile.sealed count
      (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch state
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let self1 ←
      batch.Batch.share_part { self with joint := z2, shared := z3 } share
    match self1.rank with
    | none => ok (core.result.Result.Ok (), self1)
    | some j =>
      let (terms, self2) ← batch.Batch.terms self1 share j
      let (p, _) := self2.layout.difference
      let r ← seed_engine.run.Run.hand_residues self2.run p terms
      ok (core.result.Result.Ok (), { self2 with run := r })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, { self with joint := z2, shared := z3 })

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::before_sum]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.before_sum
  (self : batch.Batch) (share : key.Share) (done1 : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let i ← done1 + 1#usize
  let p ← seed_engine.run.Run.impl.plan self.run
  let (p1, _) := self.layout.difference
  let i1 ← seed_engine.program.Plan.round p p1
  if i != i1
  then ok (core.result.Result.Ok (), self)
  else
    let b ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq share.group.profile.form
        profile.Form.Coarse
    if b
    then
      let self1 ← batch.Batch.round self
      let self2 ← batch.Batch.coarse_terms self1 share
      ok (core.result.Result.Ok (), self2)
    else
      let (result, self1) ← batch.Batch.exact_terms self share
      let b1 ← core.result.Result.is_err result
      if b1
      then
        let r ← seed_engine.run.Run.stop self1.run
        ok (result, { self1 with run := r })
      else ok (result, self1)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::work]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.work
  (self : batch.Batch) (share : key.Share) :
  Result ((core.result.Result Unit seed_engine.Abort) × batch.Batch)
  := do
  let done1 ← seed_engine.run.Run.impl.done self.run
  let self1 ←
    if done1 = 0#usize
    then batch.Batch.joined self share
    else ok self
  let (r, self2) ← batch.Batch.before_sum self1 share done1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let self3 ← batch.Batch.after_sum self2 share done1
    let i ← done1 + 1#usize
    let p ← seed_engine.run.Run.impl.plan self3.run
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Tags)
        self3.layout.tags 0#usize
    let (p1, _) := t.bits
    let i1 ← seed_engine.program.Plan.round p p1
    if i = i1
    then
      let (r1, r2) ← seed_engine.run.Run.settle self3.run
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let self4 ← batch.Batch.bit_tags { self3 with run := r2 } share
        ok (core.result.Result.Ok (), self4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame seed_engine.Abort) residual
        ok (r3, { self3 with run := r2 })
    else ok (core.result.Result.Ok (), self3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self2)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::step]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.step
  (self : batch.Batch) (share : key.Share) (keys : seed_engine.keys.Keys)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    batch.Batch)
  := do
  let (r, r1) ← seed_engine.run.Run.take self.run keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, self1) ← batch.Batch.work { self with run := r1 } share
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r3, r4) ← seed_engine.run.Run.send self1.run keys
      ok (r3, { self1 with run := r4 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
          residual
      ok (r3, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r2, { self with run := r1 })

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::waits_for_verdict]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.waits_for_verdict (self : batch.Batch) : Result Bool := do
  seed_engine.run.Run.waits_for_verdict self.run

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.attempt_loop0_loop0.body
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (k : Std.Usize) (l : layout.Layout) (m : Std.Usize)
  (run : seed_engine.run.Run) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (layout.Layout × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, planes))
  | some i9 =>
    let i10 ← i9 / i2
    let slot ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        l.slots i10
    let stage ← i9 % i2
    let i11 ← k * i2
    let i12 ← i11 + stage
    let i13 ← Array.index_usize slot.counts 1#usize
    let «from» ← i12 * i13
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut planes)
    let i14 ←
      profile.Profile.block
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        }
    let i15 ← stage * i14
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) slot.w e
    let s1 ← seed_engine.run.Run.bits run w
    let v ← Array.index_usize slot.runs 1#usize
    let s2 ← values.scatter_bits s i15 s1 «from» m v
    let planes1 := deref_mut_back s2
    ok (cont (iter1, planes1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.attempt_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (f : profile.Form) (i : Std.Usize)
  (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (i5 : Std.Usize) (i6 : Std.Usize) (a : Array Std.Usize 4#usize)
  (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool) (k : Std.Usize)
  (l : layout.Layout) (m : Std.Usize) (run : seed_engine.run.Run)
  (e : Std.Usize) (planes : alloc.vec.Vec Std.U64) :
  Result (layout.Layout × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, planes1) => batch.Batch.attempt_loop0_loop0.body f i i1 i2 i3
      i4 i5 i6 a i7 i8 b k l m run e iter1 planes1)
    (iter, planes)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.attempt_loop0.body
  (p : profile.Profile) (k : Std.Usize) (m : Std.Usize)
  (run : seed_engine.run.Run) (iter : core.ops.range.Range Std.Usize)
  (l : layout.Layout) (w : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × layout.Layout ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))) (profile.Profile × layout.Layout ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U64))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, l, w))
  | some e =>
    let i ← m * profile.CORE
    let i1 ← i / 64#usize
    let planes ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
    let i2 ← p.slots * p.stages
    let (l1, planes1) ←
      batch.Batch.attempt_loop0_loop0 { start := 0#usize, «end» := i2 } 
        p.form p.n p.f p.stages p.nonce_digits p.block_digits p.middle
        p.cell_bits p.masks p.slots p.approvers p.sealed k l m run e planes
    let w1 ← alloc.vec.Vec.push w planes1
    ok (cont (iter1, l1, w1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.attempt_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile) (k : Std.Usize)
  (l : layout.Layout) (m : Std.Usize) (run : seed_engine.run.Run)
  (w : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (profile.Profile × layout.Layout × (alloc.vec.Vec (alloc.vec.Vec
    Std.U64)))
  := do
  loop
    (fun (iter1, l1, w1) => batch.Batch.attempt_loop0.body p k m run iter1 l1
      w1)
    (iter, l, w)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop body 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.attempt_loop1.body
  (k : Std.Usize) (l : layout.Layout) (run : seed_engine.run.Run)
  (iter : core.ops.range.Range Std.Usize)
  (zeta : alloc.vec.Vec seed_engine.fq.F)
  (bit_zeta : alloc.vec.Vec seed_engine.k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)) (layout.Layout ×
    (alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec seed_engine.k.K)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, zeta, bit_zeta))
  | some v =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Tags)
        l.tags v
    let (_, w) := t.residues
    let s ← seed_engine.run.Run.f run w
    let f ← Slice.index_usize s k
    let zeta1 ← alloc.vec.Vec.push zeta f
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Tags)
        l.tags v
    let (_, w1) := t1.bits
    let s1 ← seed_engine.run.Run.k run w1
    let k1 ← Slice.index_usize s1 k
    let bit_zeta1 ← alloc.vec.Vec.push bit_zeta k1
    ok (cont (iter1, zeta1, bit_zeta1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop 2:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.attempt_loop1
  (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (l : layout.Layout)
  (run : seed_engine.run.Run) (zeta : alloc.vec.Vec seed_engine.fq.F)
  (bit_zeta : alloc.vec.Vec seed_engine.k.K) :
  Result (layout.Layout × (alloc.vec.Vec seed_engine.fq.F) × (alloc.vec.Vec
    seed_engine.k.K))
  := do
  loop
    (fun (iter1, zeta1, bit_zeta1) => batch.Batch.attempt_loop1.body k l run
      iter1 zeta1 bit_zeta1)
    (iter, zeta, bit_zeta)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop body 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.attempt_loop2.body
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (mask : alloc.vec.Vec Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I32)) (alloc.vec.Vec Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mask)
  | some i =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) z
    let i1 ← profile.NONCE * k
    let i2 ← i1 + i
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let i4 ← mldsa.ring.centre i3
    let mask1 ← alloc.vec.Vec.push mask i4
    ok (cont (iter1, mask1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]: loop 3:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.attempt_loop2
  (iter : core.ops.range.Range Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (k : Std.Usize)
  (mask : alloc.vec.Vec Std.I32) :
  Result (alloc.vec.Vec Std.I32)
  := do
  loop
    (fun (iter1, mask1) => batch.Batch.attempt_loop2.body z k iter1 mask1)
    (iter, mask)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::attempt]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.attempt
  (self : batch.Batch) (p : profile.Profile) (k : Std.Usize) (j : Std.Usize) :
  Result items.Attempt
  := do
  let s ← profile.Profile.small p
  let mask := alloc.vec.Vec.with_capacity Std.I32 profile.NONCE
  let i ← profile.Profile.t p
  let zeta := alloc.vec.Vec.with_capacity seed_engine.fq.F i
  let i1 ← profile.Profile.t p
  let bit_zeta := alloc.vec.Vec.with_capacity seed_engine.k.K i1
  let (p1, l, w) ←
    batch.Batch.attempt_loop0 { start := 0#usize, «end» := 4#usize } p k
      self.layout s.m self.run (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))
  let i2 ← profile.Profile.t p1
  let (l1, zeta1, bit_zeta1) ←
    batch.Batch.attempt_loop1 { start := 0#usize, «end» := i2 } k l self.run
      zeta bit_zeta
  let mask1 ←
    batch.Batch.attempt_loop2 { start := 0#usize, «end» := profile.NONCE }
      self.mask k mask
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes)) self.joint
  let b ← alloc.vec.Vec.is_empty Global v
  let joint ←
    if b
    then ok (alloc.vec.Vec.new Std.U32)
    else
      do
      let v1 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U32.Insts.ZeroizeDefaultIsZeroes)) self.joint
      let i3 ← profile.NONCE * k
      let i4 ← k + 1#usize
      let i5 ← profile.NONCE * i4
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U32) v1 { start := i3, «end» := i5 }
      alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  let listed ←
    match l1.voids with
    | none => ok (Array.to_slice (Std.Array.empty Std.U64))
    | some voids => seed_engine.run.Run.public_bits self.run voids
  let i3 ← profile.Profile.t p1
  let i4 := alloc.vec.Vec.len l1.from
  let b1 ← batch.void listed i3 i4 k
  let i5 ← profile.CORE * k
  let i6 ← k + 1#usize
  let i7 ← profile.CORE * i6
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
      self.difference { start := i5, «end» := i7 }
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s1
  let t ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Tags)
      l1.tags j
  let (p2, _) := t.residues
  let s2 ← seed_engine.run.Run.private_f self.run p2
  let f ← Slice.index_usize s2 k
  let t1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Tags)
      l1.tags j
  let (p3, _) := t1.bits
  let s3 ← seed_engine.run.Run.private_k self.run p3
  let k1 ← Slice.index_usize s3 k
  ok
    {
      void := b1,
      difference := v1,
      w,
      zeta := zeta1,
      bit_zeta := bit_zeta1,
      shown := (f, k1),
      mask := mask1,
      joint
    }

/-- [nunatak_cores::batch::kept]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.kept_loop0_loop0.body
  (run : seed_engine.run.Run) (v : alloc.vec.Vec layout.Slot)
  (side : Std.Usize) (x : Std.Usize) (m : Std.Usize) (s : Std.Usize)
  (i : Std.Usize) (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i1 =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) v1 i1
    let part ← seed_engine.run.Run.bits run w
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    let runs ← Array.index_usize s1.runs side
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U64)) bits i1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let i2 ← x * i
    let s3 ← values.scatter_bits s2 0#usize part i2 m runs
    let v3 := deref_mut_back s3
    let bits1 := index_mut_back v3
    ok (cont (iter1, bits1))

/-- [nunatak_cores::batch::kept]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.kept_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec layout.Slot) (side : Std.Usize) (x : Std.Usize)
  (m : Std.Usize) (bits : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (s : Std.Usize) (i : Std.Usize) (v1 : alloc.vec.Vec seed_engine.program.Wire)
  :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, bits1) => batch.kept_loop0_loop0.body run v side x m s i v1
      iter1 bits1)
    (iter, bits)

/-- [nunatak_cores::batch::kept]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.kept_loop0.body
  (run : seed_engine.run.Run) (layout1 : layout.Layout) (side : Std.Usize)
  (x : Std.Usize) (places : Std.Usize) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
        layout1.slots s
    let o1 ← layout.Slot.new_items s1 side
    match o1 with
    | none => ok (cont (iter1, bits))
    | some new =>
      let i := alloc.vec.Vec.len new.kept
      let i1 ← m * places
      let i2 ← i1 / 64#usize
      let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
      let bits1 ←
        alloc.vec.Vec.resize (core.clone.CloneallocvecVec core.clone.CloneU64)
          bits i v
      let i3 := alloc.vec.Vec.len new.kept
      let bits2 ←
        batch.kept_loop0_loop0 { start := 0#usize, «end» := i3 } run
          layout1.slots side x m bits1 s new.places new.kept
      ok (cont (iter1, bits2))

/-- [nunatak_cores::batch::kept]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.kept_loop0
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (layout1 : layout.Layout) (side : Std.Usize) (x : Std.Usize)
  (places : Std.Usize) (m : Std.Usize)
  (bits : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, bits1) => batch.kept_loop0.body run layout1 side x places m
      iter1 bits1)
    (iter, bits)

/-- [nunatak_cores::batch::kept]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.kept
  (run : seed_engine.run.Run) (p : profile.Profile) (layout1 : layout.Layout)
  (side : Std.Usize) (x : Std.Usize) (places : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let s ← profile.Profile.small p
  batch.kept_loop0 { start := 0#usize, «end» := p.slots } run layout1 side x
    places s.m (alloc.vec.Vec.new (alloc.vec.Vec Std.U64))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::item]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.item
  (self : batch.Batch) (p : profile.Profile) (k : Std.Usize) (part : Std.Usize)
  (x : Std.Usize) :
  Result items.Item
  := do
  let rid ← seed_engine.run.Run.impl.rid self.run
  if part > 0#usize
  then
    let n ← profile.Profile.block p
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.core
    let i ← profile.CORE * k
    let i1 ← part - 1#usize
    let i2 ← n * i1
    let i3 ← i + i2
    let i4 ← profile.CORE * k
    let i5 ← n * part
    let i6 ← i4 + i5
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := i3, «end» := i6 }
    let points ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let bits ← batch.kept self.run p self.layout 1#usize x n
    ok
      {
        rid,
        signers := self.layout.roles.signers,
        preparers := self.layout.roles.preparers,
        part,
        points,
        bits,
        g := (alloc.vec.Vec.new Std.U8),
        own := (alloc.vec.Vec.new Std.U8)
      }
  else
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes)) self.nonce
    let i ← profile.NONCE * k
    let i1 ← k + 1#usize
    let i2 ← profile.NONCE * i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        v { start := i, «end» := i2 }
    let points ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let i3 ← profile.NONCE * k
    let i4 ← k + 1#usize
    let i5 ← profile.NONCE * i4
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.g { start := i3, «end» := i5 }
    let g ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
    let b := core.option.Option.is_some self.rank
    let own ←
      if b
      then
        do
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) self.own
        let i6 ← profile.NONCE * k
        let i7 ← k + 1#usize
        let i8 ← profile.NONCE * i7
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) v1 { start := i6, «end» := i8 }
        alloc.slice.Slice.to_vec core.clone.CloneU8 s2
      else ok (alloc.vec.Vec.new Std.U8)
    let b1 ←
      profile.Form.Insts.CoreCmpPartialEqForm.eq p.form profile.Form.Exact
    if b1
    then
      let bits ← batch.kept self.run p self.layout 0#usize x profile.NONCE
      ok
        {
          rid,
          signers := self.layout.roles.signers,
          preparers := self.layout.roles.preparers,
          part,
          points,
          bits,
          g,
          own
        }
    else
      ok
        {
          rid,
          signers := self.layout.roles.signers,
          preparers := self.layout.roles.preparers,
          part,
          points,
          bits := (alloc.vec.Vec.new (alloc.vec.Vec Std.U64)),
          g,
          own
        }

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::made]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.made_loop0.body
  (r : seed_engine.run.Run) (r1 : profile.Roles)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot)
  (p : (seed_engine.program.Place × seed_engine.program.Public))
  (o : Option seed_engine.program.Public) (v2 : alloc.vec.Vec layout.Tags)
  (o1 : Option Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) (v4 : alloc.vec.Vec Std.U8)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (v5 : alloc.vec.Vec Std.U32)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (parts : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (items1 : alloc.vec.Vec (Std.Usize × items.Item)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.Usize × items.Item))) (alloc.vec.Vec (Std.Usize × items.Item)))
  := do
  let (o2, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o2 with
  | none => ok (done items1)
  | some i9 =>
    let i10 ← i9 / parts
    let v6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) v i10
    let i11 ← i9 % parts
    let o3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v6 i11
    match o3 with
    | layout.Origin.New x =>
      let i12 ← i9 / parts
      let i13 ← i9 % parts
      let i14 ←
        batch.Batch.item
          {
            run := r,
            layout :=
              {
                roles := r1,
                «from» := v,
                slots := v1,
                difference := p,
                voids := o,
                tags := v2
              },
            rank := o1,
            nonce := z,
            core := z1,
            carried := v3,
            g := v4,
            own := z2,
            mask := z3,
            low := z4,
            joint := z5,
            shared := z6,
            difference := v5
          }
          {
            form := f,
            n := i,
            f := i1,
            stages := i2,
            nonce_digits := i3,
            block_digits := i4,
            middle := i5,
            cell_bits := i6,
            masks := a,
            slots := i7,
            approvers := i8,
            sealed := b
          } i12 i13 x
      let items2 ← alloc.vec.Vec.push items1 (i9, i14)
      ok (cont (iter1, items2))
    | layout.Origin.Carried _ _ => ok (cont (iter1, items1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::made]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.made_loop0
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (r1 : profile.Roles) (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot)
  (p : (seed_engine.program.Place × seed_engine.program.Public))
  (o : Option seed_engine.program.Public) (v2 : alloc.vec.Vec layout.Tags)
  (o1 : Option Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) (v4 : alloc.vec.Vec Std.U8)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (v5 : alloc.vec.Vec Std.U32)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (parts : Std.Usize) (items1 : alloc.vec.Vec (Std.Usize × items.Item)) :
  Result (alloc.vec.Vec (Std.Usize × items.Item))
  := do
  loop
    (fun (iter1, items2) => batch.Batch.made_loop0.body r r1 v v1 p o v2 o1 z
      z1 v3 v4 z2 z3 z4 z5 z6 v5 f i i1 i2 i3 i4 i5 i6 a i7 i8 b parts iter1
      items2)
    (iter, items1)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::made]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Batch.made_loop1.body
  (r : seed_engine.run.Run) (r1 : profile.Roles)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot)
  (p : (seed_engine.program.Place × seed_engine.program.Public))
  (o : Option seed_engine.program.Public) (v2 : alloc.vec.Vec layout.Tags)
  (j : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) (v4 : alloc.vec.Vec Std.U8)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (v5 : alloc.vec.Vec Std.U32)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (iter : core.ops.range.Range Std.Usize)
  (attempts : alloc.vec.Vec items.Attempt) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Attempt)) (alloc.vec.Vec items.Attempt))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done attempts)
  | some k =>
    let a1 ←
      batch.Batch.attempt
        {
          run := r,
          layout :=
            {
              roles := r1,
              «from» := v,
              slots := v1,
              difference := p,
              voids := o,
              tags := v2
            },
          rank := (some j),
          nonce := z,
          core := z1,
          carried := v3,
          g := v4,
          own := z2,
          mask := z3,
          low := z4,
          joint := z5,
          shared := z6,
          difference := v5
        }
        {
          form := f,
          n := i,
          f := i1,
          stages := i2,
          nonce_digits := i3,
          block_digits := i4,
          middle := i5,
          cell_bits := i6,
          masks := a,
          slots := i7,
          approvers := i8,
          sealed := b
        } k j
    let attempts1 ← alloc.vec.Vec.push attempts a1
    ok (cont (iter1, attempts1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::made]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Batch.made_loop1
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (r1 : profile.Roles) (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin))
  (v1 : alloc.vec.Vec layout.Slot)
  (p : (seed_engine.program.Place × seed_engine.program.Public))
  (o : Option seed_engine.program.Public) (v2 : alloc.vec.Vec layout.Tags)
  (j : Std.Usize) (z : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z1 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (v3 : alloc.vec.Vec (Array (zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec
  Std.U64))) 2#usize)) (v4 : alloc.vec.Vec Std.U8)
  (z2 : zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  (z3 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z4 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z5 : zeroize.Zeroizing (alloc.vec.Vec Std.U32))
  (z6 : zeroize.Zeroizing (alloc.vec.Vec Std.U32)) (v5 : alloc.vec.Vec Std.U32)
  (f : profile.Form) (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize) (i6 : Std.Usize)
  (a : Array Std.Usize 4#usize) (i7 : Std.Usize) (i8 : Std.Usize) (b : Bool)
  (attempts : alloc.vec.Vec items.Attempt) :
  Result (alloc.vec.Vec items.Attempt)
  := do
  loop
    (fun (iter1, attempts1) => batch.Batch.made_loop1.body r r1 v v1 p o v2 j z
      z1 v3 v4 z2 z3 z4 z5 z6 v5 f i i1 i2 i3 i4 i5 i6 a i7 i8 b iter1
      attempts1)
    (iter, attempts)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::made]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.made
  (self : batch.Batch) (p : profile.Profile) (digest : Array Std.U8 64#usize) :
  Result items.Made
  := do
  let parts ← 1#usize + p.stages
  let i := alloc.vec.Vec.len self.layout.from
  let i1 ← i * parts
  let items1 ←
    batch.Batch.made_loop0 { start := 0#usize, «end» := i1 } self.run
      self.layout.roles self.layout.from self.layout.slots
      self.layout.difference self.layout.voids self.layout.tags self.rank
      self.nonce self.core self.carried self.g self.own self.mask self.low
      self.joint self.shared self.difference p.form p.n p.f p.stages
      p.nonce_digits p.block_digits p.middle p.cell_bits p.masks p.slots
      p.approvers p.sealed parts (alloc.vec.Vec.new (Std.Usize × items.Item))
  match self.rank with
  | none =>
    ok
      { digest, items := items1, attempts := (alloc.vec.Vec.new items.Attempt)
      }
  | some j =>
    let i2 := alloc.vec.Vec.len self.layout.from
    let attempts ←
      batch.Batch.made_loop1 { start := 0#usize, «end» := i2 } self.run
        self.layout.roles self.layout.from self.layout.slots
        self.layout.difference self.layout.voids self.layout.tags j self.nonce
        self.core self.carried self.g self.own self.mask self.low self.joint
        self.shared self.difference p.form p.n p.f p.stages p.nonce_digits
        p.block_digits p.middle p.cell_bits p.masks p.slots p.approvers
        p.sealed (alloc.vec.Vec.new items.Attempt)
    ok { digest, items := items1, attempts }

/-- [nunatak_cores::batch::{nunatak_cores::batch::Batch}::finish]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Batch.finish
  (self : batch.Batch) (share : key.Share) (reply : Slice Std.U8) :
  Result (core.result.Result items.Made seed_engine.Abort)
  := do
  let (r, r1) ← seed_engine.run.Run.finish self.run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let m ← batch.Batch.made { self with run := r1 } share.group.profile val
    ok (core.result.Result.Ok m)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      items.Made (core.convert.FromSame seed_engine.Abort) residual

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::new]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Watch.new_loop.body
  (g : Slice (alloc.vec.Vec Std.U8)) (layout1 : layout.Layout)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Bool) (layout.Layout × (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (layout1, all, good))
  | some k =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) layout1.from k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v 0#usize
    match o1 with
    | layout.Origin.New _ => ok (cont (iter1, all, good))
    | layout.Origin.Carried x _ =>
      let (iter2, good1) ←
        if good
        then
          do
          let i := Slice.len g
          let b : Bool ←
            if x < i
            then
              do
              let v1 ← Slice.index_usize g x
              let i1 := alloc.vec.Vec.len v1
              ok (i1 = profile.NONCE)
            else ok false
          ok (iter1, b)
        else ok (iter1, false)
      if good1
      then
        let i ← profile.NONCE * k
        let i1 ← k + 1#usize
        let i2 ← profile.NONCE * i1
        let (s, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) all { start := i, «end» := i2 }
        let v1 ← Slice.index_usize g x
        let s1 := alloc.vec.Vec.deref v1
        let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
        let all1 := index_mut_back s2
        ok (cont (iter2, all1, true))
      else ok (cont (iter2, all, false))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::new]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Watch.new_loop
  (iter : core.ops.range.Range Std.Usize) (g : Slice (alloc.vec.Vec Std.U8))
  (layout1 : layout.Layout) (all : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (layout.Layout × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => batch.Watch.new_loop.body g layout1 iter1 all1
      good1)
    (iter, all, good)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::new]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Watch.new
  (group : key.Group) (terms : seed_engine.keys.Terms)
  (request : seed_engine.name.Request) (order : items.Order)
  (rids : Slice (Array Std.U8 64#usize)) (g : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result batch.Watch seed_engine.Abort)
  := do
  let r ← layout.Layout.new group.profile terms request.preparers order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout1, plan) := val
    let i := alloc.vec.Vec.len order.attempts
    let i1 ← profile.NONCE * i
    let all ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
    let i2 := alloc.vec.Vec.len order.attempts
    let (layout2, all1, good) ←
      batch.Watch.new_loop { start := 0#usize, «end» := i2 } g layout1 all true
    if good
    then
      let v ← items.held rids g
      let s := alloc.vec.Vec.deref v
      let rid ← seed_engine.name.Request.name request s
      let r1 ← seed_engine.relay.Relay.new plan rid
      ok (core.result.Result.Ok
        { relay := r1, layout := layout2, rid, g := all1, refused := false })
    else ok (core.result.Result.Err seed_engine.Abort.Used)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      batch.Watch (core.convert.FromSame seed_engine.Abort) residual

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::rid]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Watch.impl.rid
  (self : batch.Watch) : Result (Array Std.U8 64#usize) := do
  ok self.rid

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::round]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Watch.round
  (self : batch.Watch) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × batch.Watch)
  := do
  let (out, r) ← seed_engine.relay.Relay.round self.relay messages
  let b ← core.result.Result.is_err out
  ok (out, { self with relay := r, refused := (self.refused || b) })

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::seen]: loop body 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Watch.seen_loop0.body
  (v : alloc.vec.Vec layout.Slot) (relay : seed_engine.relay.Relay)
  (nonces : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rounded : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rounded)
  | some s =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot) v
        s
    match s1.nonces with
    | none => ok (cont (iter1, rounded))
    | some new =>
      let p ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Public) new.g 0#usize
      let low ← seed_engine.relay.Relay.public_bits relay p
      let p1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Public) new.g 1#usize
      let middle ← seed_engine.relay.Relay.public_bits relay p1
      let s2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Slot)
          v s
      let p2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          seed_engine.program.Public) new.g 2#usize
      let s3 ← seed_engine.relay.Relay.public_bits relay p2
      let (s4, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rounded)
      let s5 ← batch.rounding s2 nonces low middle s3 s4
      let rounded1 := deref_mut_back s5
      ok (cont (iter1, rounded1))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::seen]: loop 0:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Watch.seen_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec layout.Slot)
  (relay : seed_engine.relay.Relay) (nonces : Std.Usize)
  (rounded : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, rounded1) => batch.Watch.seen_loop0.body v relay nonces iter1
      rounded1)
    (iter, rounded)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::seen]: loop body 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop_body]
def _root_.nunatak_cores.batch.Watch.seen_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin)) (g : alloc.vec.Vec Std.U8)
  (count : Std.Usize) (all : alloc.vec.Vec Std.U32) (listed : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × profile.Profile ×
    (alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec (Bool
    × (alloc.vec.Vec Std.U32)))) ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec
    Std.U8))) × (alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, v2))
  | some k =>
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        layout.Origin)) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice layout.Origin)
        v3 0#usize
    let (p1, v4) ←
      match o1 with
      | layout.Origin.New _ =>
        do
        let i ← 1#usize + p.stages
        let i1 ← k * i
        let i2 ← profile.NONCE * k
        let i3 ← k + 1#usize
        let i4 ← profile.NONCE * i3
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
            Std.U8) g { start := i2, «end» := i4 }
        let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        let v6 ← alloc.vec.Vec.push v1 (i1, v5)
        ok (p, v6)
      | layout.Origin.Carried _ _ => ok (p, v1)
    let i ← profile.Profile.t p1
    let b ← batch.void listed i count k
    let i1 ← profile.CORE * k
    let i2 ← k + 1#usize
    let i3 ← profile.CORE * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32)
        all { start := i1, «end» := i3 }
    let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    let v6 ← alloc.vec.Vec.push v2 (b, v5)
    ok (cont (iter1, p1, v4, v6))

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::seen]: loop 1:
    Source: 'nunatak-cores/src/batch.rs' -/
@[rust_loop]
def _root_.nunatak_cores.batch.Watch.seen_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec layout.Origin)) (p : profile.Profile)
  (g : alloc.vec.Vec Std.U8) (count : Std.Usize) (all : alloc.vec.Vec Std.U32)
  (listed : Slice Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8)))
  (v2 : alloc.vec.Vec (Bool × (alloc.vec.Vec Std.U32))) :
  Result ((alloc.vec.Vec (Std.Usize × (alloc.vec.Vec Std.U8))) × (alloc.vec.Vec
    (Bool × (alloc.vec.Vec Std.U32))))
  := do
  loop
    (fun (iter1, p1, v3, v4) => batch.Watch.seen_loop1.body v g count all
      listed iter1 p1 v3 v4)
    (iter, p, v1, v2)

/-- [nunatak_cores::batch::{nunatak_cores::batch::Watch}::seen]:
    Source: 'nunatak-cores/src/batch.rs' -/
def _root_.nunatak_cores.batch.Watch.seen
  (self : batch.Watch) (group : key.Group) : Result (Option items.Seen) := do
  if self.refused
  then ok none
  else
    let b ← seed_engine.relay.Relay.ended self.relay
    if b
    then
      let g ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.g
      let nonces ← batch.new_nonces self.layout
      let i ← nonces * profile.NONCE
      let rounded ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
      let i1 := alloc.vec.Vec.len self.layout.slots
      let rounded1 ←
        batch.Watch.seen_loop0 { start := 0#usize, «end» := i1 }
          self.layout.slots self.relay nonces rounded
      let s := alloc.vec.Vec.deref self.layout.from
      let s1 := alloc.vec.Vec.deref rounded1
      let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut g)
      let s3 ← batch.place core.marker.CopyU8 s 0#usize profile.NONCE s1 s2
      let count := alloc.vec.Vec.len self.layout.from
      let (_, p) := self.layout.difference
      let s4 ← seed_engine.relay.Relay.public_residues self.relay p
      let g1 := deref_mut_back s3
      let s5 := alloc.vec.Vec.deref g1
      let all ← batch.differences group s4 s5
      let listed ←
        match self.layout.voids with
        | none => ok (Array.to_slice (Std.Array.empty Std.U64))
        | some voids => seed_engine.relay.Relay.public_bits self.relay voids
      let a ← seed_engine.relay.Relay.digest self.relay
      let (v, v1) ←
        batch.Watch.seen_loop1 { start := 0#usize, «end» := count }
          self.layout.from group.profile g1 count all listed (alloc.vec.Vec.new
          (Std.Usize × (alloc.vec.Vec Std.U8))) (alloc.vec.Vec.new (Bool ×
          (alloc.vec.Vec Std.U32)))
      ok (some { digest := a, g := v, attempts := v1 })
    else ok none

end nunatak_cores
