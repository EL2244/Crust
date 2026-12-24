-- Written by code/translate.sh from the crate glaze. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Glaze.Types
import Rust.Glaze.Ext
import Rust.Glaze.Funs.Fips
import Rust.Glaze.Funs.Params
import Rust.Glaze.Funs.Ring
import Rust.Std.Extra.Euclid
import Rust.Std.Extra.Isqrt
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze

variable [X : Ext]

/-- [glaze::centred::FILE_BYTES]
    Source: 'glaze/core/src/centred.rs' -/
@[global_simps, irreducible] def _root_.glaze.centred.FILE_BYTES : Std.Usize := 619072#usize

/-- [glaze::centred::DIM]
    Source: 'glaze/core/src/centred.rs' -/
@[global_simps, irreducible] def _root_.glaze.centred.DIM : Std.Usize := 512#usize

/-- [glaze::centred::PLANES]
    Source: 'glaze/core/src/centred.rs' -/
@[global_simps, irreducible] def _root_.glaze.centred.PLANES : Std.Usize := 192#usize

/-- [glaze::centred::MU_AT]
    Source: 'glaze/core/src/centred.rs' -/
@[global_simps, irreducible] def _root_.glaze.centred.MU_AT : Std.Usize := 65536#usize

/-- [glaze::centred::Y_AT]
    Source: 'glaze/core/src/centred.rs' -/
@[global_simps, irreducible] def _root_.glaze.centred.Y_AT : Std.Usize := 225088#usize

/-- [glaze::centred::signed24]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.signed24_loop.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← 3#usize * p
    let i1 ← Slice.index_usize b i
    let i2 ← 3#usize * p
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize b i3
    let i5 ← 3#usize * p
    let i6 ← i5 + 2#usize
    let i7 ← Slice.index_usize b i6
    let i8 ←
      lift (core.num.U32.from_le_bytes
        (Array.make 4#usize [ 0#u8, i1, i4, i7 ]))
    let i9 ← lift (UScalar.hcast .I32 i8)
    let i10 ← i9 >>> 8#i32
    let a ← Array.update out p i10
    ok (cont (iter1, a))

/-- [glaze::centred::signed24]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.signed24_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (out : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, out1) => centred.signed24_loop.body b iter1 out1)
    (iter, out)

/-- [glaze::centred::signed24]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.signed24
  (b : Slice Std.U8) : Result (Array Std.I32 256#usize) := do
  let out := Array.repeat 256#usize 0#i32
  centred.signed24_loop { start := 0#usize, «end» := 256#usize } b out

/-- [glaze::centred::{glaze::centred::File}::read]: loop body 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.read_loop0_loop0.body
  (b : Slice Std.U8) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (dual : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done dual)
  | some p =>
    let i ← 128#usize * j
    let i1 ← p / 2#usize
    let i2 ← i + i1
    let i3 ← Slice.index_usize b i2
    let i4 ← p % 2#usize
    let i5 ← 4#usize * i4
    let i6 ← i3 >>> i5
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) dual j
    let i7 ← lift (i6 &&& 15#u8)
    let a1 ← Array.update a p i7
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [glaze::centred::{glaze::centred::File}::read]: loop 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.read_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (dual : alloc.vec.Vec (Array Std.U8 256#usize)) (j : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, dual1) => centred.File.read_loop0_loop0.body b j iter1 dual1)
    (iter, dual)

/-- [glaze::centred::{glaze::centred::File}::read]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.read_loop0.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (dual : alloc.vec.Vec (Array Std.U8 256#usize))
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize)) × (alloc.vec.Vec (Array Std.I32 256#usize)))
    ((alloc.vec.Vec (Array Std.U8 256#usize)) × (alloc.vec.Vec (Array Std.I32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (dual, y))
  | some j =>
    let dual1 ←
      centred.File.read_loop0_loop0 { start := 0#usize, «end» := 256#usize } b
        dual j
    let i ← 768#usize * j
    let i1 ← centred.Y_AT + i
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i1 }
    let a ← centred.signed24 s
    let y1 ← alloc.vec.Vec.push y a
    ok (cont (iter1, dual1, y1))

/-- [glaze::centred::{glaze::centred::File}::read]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.read_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (dual : alloc.vec.Vec (Array Std.U8 256#usize))
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 256#usize)) × (alloc.vec.Vec (Array
    Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, dual1, y1) => centred.File.read_loop0.body b iter1 dual1 y1)
    (iter, dual, y)

/-- [glaze::centred::{glaze::centred::File}::read]: loop body 3:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.read_loop1_loop0.body
  (b : Slice Std.U8) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (mu : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 512#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.I16 512#usize))
    × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (mu, «at»))
  | some i =>
    let i1 ← Slice.index_usize b «at»
    let i2 ← «at» + 1#usize
    let i3 ← Slice.index_usize b i2
    let i4 ← lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i1, i3 ]))
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I16 512#usize)) mu j
    let i5 ← lift (UScalar.hcast .I16 i4)
    let a1 ← Array.update a i i5
    let at1 ← «at» + 2#usize
    let v := index_mut_back a1
    ok (cont (iter1, v, at1))

/-- [glaze::centred::{glaze::centred::File}::read]: loop 3:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.read_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (mu : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize)
  (j : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.I16 512#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, mu1, at1) => centred.File.read_loop1_loop0.body b j iter1 mu1
      at1)
    (iter, mu, «at»)

/-- [glaze::centred::{glaze::centred::File}::read]: loop body 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.read_loop1.body
  (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (mu : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 512#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.I16 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done mu)
  | some j =>
    let i ← j + 1#usize
    let (mu1, at1) ←
      centred.File.read_loop1_loop0 { start := i, «end» := centred.DIM } b mu
        «at» j
    ok (cont (iter1, mu1, at1))

/-- [glaze::centred::{glaze::centred::File}::read]: loop 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.read_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8)
  (mu : alloc.vec.Vec (Array Std.I16 512#usize)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I16 512#usize))
  := do
  loop
    (fun (iter1, mu1, at1) => centred.File.read_loop1.body b iter1 mu1 at1)
    (iter, mu, «at»)

/-- [glaze::centred::{glaze::centred::File}::read]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.File.read (b : Slice Std.U8) : Result (Option centred.File) := do
  let i := Slice.len b
  if i != centred.FILE_BYTES
  then ok none
  else
    let a := Array.repeat 256#usize 0#u8
    let dual ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8)
        a centred.DIM
    let y := alloc.vec.Vec.with_capacity (Array Std.I32 256#usize) centred.DIM
    let (dual1, y1) ←
      centred.File.read_loop0 { start := 0#usize, «end» := centred.DIM } b dual
        y
    let a1 := Array.repeat 512#usize 0#i16
    let mu ←
      alloc.vec.from_elem (core.clone.CloneArray 512#usize core.clone.CloneI16)
        a1 centred.PLANES
    let mu1 ←
      centred.File.read_loop1 { start := 0#usize, «end» := centred.PLANES } b
        mu centred.MU_AT
    let i1 ← 768#usize * centred.DIM
    let i2 ← centred.Y_AT + i1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := i2 }
    let a2 ← centred.signed24 s
    ok (some { dual := dual1, mu := mu1, y := y1, v0 := a2 })

/-- [glaze::centred::{glaze::centred::File}::v0]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.File.impl.v0
  (self : centred.File) : Result (Array Std.I32 256#usize) := do
  ok self.v0

/-- [glaze::steer::phase]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.phase (x : Std.I64) : Result Std.U16 := do
  let i ← x <<< 16#i32
  let i1 ← params.Q / 2#i64
  let i2 ← i + i1
  let i3 ← i2 / params.Q
  ok (IScalar.hcast .U16 i3)

/-- [glaze::centred::{glaze::centred::File}::start]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.start_loop0.body
  (w : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (f : Array Std.U16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    256#usize)) (Array Std.U16 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done f)
  | some p =>
    let i ← Array.index_usize w p
    let i1 ← lift (UScalar.hcast .I64 i)
    let i2 ← steer.phase i1
    let i3 ← lift (core.num.U16.wrapping_add i2 128#u16)
    let i4 ← i3 >>> 8#i32
    let i5 ← lift (i4 &&& 15#u16)
    let a ← Array.update f p i5
    ok (cont (iter1, a))

/-- [glaze::centred::{glaze::centred::File}::start]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.start_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Array Std.U32 256#usize)
  (f : Array Std.U16 256#usize) :
  Result (Array Std.U16 256#usize)
  := do
  loop
    (fun (iter1, f1) => centred.File.start_loop0.body w iter1 f1)
    (iter, f)

/-- [glaze::centred::{glaze::centred::File}::start]: loop body 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.start_loop1_loop0.body
  (self : centred.File) (f : Array Std.U16 256#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16)
    (centred.File × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some p =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        256#usize)) self.dual j
    let i ← Array.index_usize a p
    let i1 ← lift (UScalar.cast .U16 i)
    let i2 ← Array.index_usize f p
    let i3 ← lift (core.num.U16.wrapping_mul i1 i2)
    let sum1 ← lift (core.num.U16.wrapping_add sum i3)
    ok (cont (iter1, sum1))

/-- [glaze::centred::{glaze::centred::File}::start]: loop 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.start_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : centred.File)
  (f : Array Std.U16 256#usize) (j : Std.Usize) (sum : Std.U16) :
  Result (centred.File × Std.U16)
  := do
  loop
    (fun (iter1, sum1) => centred.File.start_loop1_loop0.body self f j iter1
      sum1)
    (iter, sum)

/-- [glaze::centred::{glaze::centred::File}::start]: loop body 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.start_loop1.body
  (f : Array Std.U16 256#usize) (iter : core.ops.range.Range Std.Usize)
  (self : centred.File) (g : Array Std.I16 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × centred.File × (Array
    Std.I16 512#usize)) (Array Std.I16 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some j =>
    let (self1, sum) ←
      centred.File.start_loop1_loop0 { start := 0#usize, «end» := 256#usize }
        self f j 8#u16
    let i ← lift (sum &&& 15#u16)
    let i1 ← lift (UScalar.hcast .I16 i)
    let i2 ← i1 - 8#i16
    let a ← Array.update g j i2
    ok (cont (iter1, self1, a))

/-- [glaze::centred::{glaze::centred::File}::start]: loop 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.start_loop1
  (iter : core.ops.range.Range Std.Usize) (self : centred.File)
  (f : Array Std.U16 256#usize) (g : Array Std.I16 512#usize) :
  Result (Array Std.I16 512#usize)
  := do
  loop
    (fun (iter1, self1, g1) => centred.File.start_loop1.body f iter1 self1 g1)
    (iter, self, g)

/-- [glaze::centred::{glaze::centred::File}::start]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.File.start
  (self : centred.File) (w : Array Std.U32 256#usize) :
  Result (Array Std.I16 512#usize)
  := do
  let f := Array.repeat 256#usize 0#u16
  let f1 ←
    centred.File.start_loop0 { start := 0#usize, «end» := 256#usize } w f
  let g := Array.repeat 512#usize 0#i16
  centred.File.start_loop1 { start := 0#usize, «end» := centred.DIM } self f1 g

/-- [glaze::centred::{glaze::centred::File}::planes]: loop body 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.planes_loop0_loop0.body
  (self : centred.File) (g : Array Std.I16 512#usize) (j : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : Std.I32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I32)
    (centred.File × Std.I32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, a))
  | some i =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I16
        512#usize)) self.mu j
    let i1 ← Array.index_usize a1 i
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← Array.index_usize g i
    let i4 ← lift (IScalar.cast .I32 i3)
    let i5 ← lift (core.num.I32.wrapping_mul i2 i4)
    let a2 ← lift (core.num.I32.wrapping_add a i5)
    ok (cont (iter1, a2))

/-- [glaze::centred::{glaze::centred::File}::planes]: loop 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.planes_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : centred.File)
  (g : Array Std.I16 512#usize) (j : Std.Usize) (a : Std.I32) :
  Result (centred.File × Std.I32)
  := do
  loop
    (fun (iter1, a1) => centred.File.planes_loop0_loop0.body self g j iter1 a1)
    (iter, a)

/-- [glaze::centred::{glaze::centred::File}::planes]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.planes_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : centred.File)
  (g : Array Std.I16 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × centred.File × (Array
    Std.I16 512#usize)) (Array Std.I16 512#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some back =>
    let i ← centred.PLANES - 1#usize
    let j ← i - back
    let i1 ← Array.index_usize g j
    let i2 ← lift (IScalar.cast .I32 i1)
    let i3 ← 512#i32 * i2
    let a ← i3 + 4096#i32
    let i4 ← j + 1#usize
    let i5 ← lift (~~~ 31#usize)
    let i6 ← lift (i4 &&& i5)
    let (self1, a1) ←
      centred.File.planes_loop0_loop0 { start := i6, «end» := centred.DIM }
        self g j a
    let i7 ← Array.index_usize g j
    let i8 ← lift (IScalar.cast .I32 i7)
    let i9 ← a1 >>> 13#i32
    let i10 ← 16#i32 * i9
    let i11 ← lift (core.num.I32.wrapping_sub i8 i10)
    let i12 ← lift (IScalar.cast .I16 i11)
    let a2 ← Array.update g j i12
    ok (cont (iter1, self1, a2))

/-- [glaze::centred::{glaze::centred::File}::planes]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.planes_loop0
  (iter : core.ops.range.Range Std.Usize) (self : centred.File)
  (g : Array Std.I16 512#usize) :
  Result (Array Std.I16 512#usize)
  := do
  loop
    (fun (iter1, self1, g1) => centred.File.planes_loop0.body iter1 self1 g1)
    (iter, self, g)

/-- [glaze::centred::{glaze::centred::File}::planes]:
    Source: 'glaze/core/src/centred.rs' -/
@[reducible]
def _root_.glaze.centred.File.planes
  (self : centred.File) (g : Array Std.I16 512#usize) :
  Result (Array Std.I16 512#usize)
  := do
  centred.File.planes_loop0 { start := 0#usize, «end» := centred.PLANES } self
    g

/-- [glaze::centred::{glaze::centred::File}::centre]: loop body 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.centre_loop0_loop0.body
  (self : centred.File) (j : Std.Usize) (c : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (centred.File × (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, y))
  | some p =>
    let i ← Array.index_usize y p
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) self.y j
    let i1 ← Array.index_usize a p
    let i2 ← lift (core.num.I32.wrapping_mul c i1)
    let i3 ← lift (core.num.I32.wrapping_add i i2)
    let a1 ← Array.update y p i3
    ok (cont (iter1, a1))

/-- [glaze::centred::{glaze::centred::File}::centre]: loop 1:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.centre_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : centred.File)
  (y : Array Std.I32 256#usize) (j : Std.Usize) (c : Std.I32) :
  Result (centred.File × (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, y1) => centred.File.centre_loop0_loop0.body self j c iter1 y1)
    (iter, y)

/-- [glaze::centred::{glaze::centred::File}::centre]: loop body 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.centre_loop0.body
  (g : Array Std.I16 512#usize) (iter : core.ops.range.Range Std.Usize)
  (self : centred.File) (y : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × centred.File × (Array
    Std.I32 256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some j =>
    let i ← Array.index_usize g j
    let c ← lift (IScalar.cast .I32 i)
    let (self1, y1) ←
      centred.File.centre_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        self y j c
    ok (cont (iter1, self1, y1))

/-- [glaze::centred::{glaze::centred::File}::centre]: loop 0:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.centre_loop0
  (iter : core.ops.range.Range Std.Usize) (self : centred.File)
  (g : Array Std.I16 512#usize) (y : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, self1, y1) => centred.File.centre_loop0.body g iter1 self1 y1)
    (iter, self, y)

/-- [glaze::centred::{glaze::centred::File}::centre]: loop body 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop_body]
def _root_.glaze.centred.File.centre_loop1.body
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some p =>
    let i ← Array.index_usize y p
    let i1 ← lift (core.num.I32.wrapping_shl i 8#u32)
    let i2 ← i1 >>> 12#i32
    let a ← Array.update y p i2
    ok (cont (iter1, a))

/-- [glaze::centred::{glaze::centred::File}::centre]: loop 2:
    Source: 'glaze/core/src/centred.rs' -/
@[rust_loop]
def _root_.glaze.centred.File.centre_loop1
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, y1) => centred.File.centre_loop1.body iter1 y1)
    (iter, y)

/-- [glaze::centred::{glaze::centred::File}::centre]:
    Source: 'glaze/core/src/centred.rs' -/
def _root_.glaze.centred.File.centre
  (self : centred.File) (w : Array Std.U32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  let g ← centred.File.start self w
  let g1 ← centred.File.planes self g
  let y := Array.repeat 256#usize 0#i32
  let y1 ←
    centred.File.centre_loop0 { start := 0#usize, «end» := centred.DIM } self
      g1 y
  centred.File.centre_loop1 { start := 0#usize, «end» := 256#usize } y1

/-- [glaze::steer::offset]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.offset
  (format : params.Format) (p : steer.Pick) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let a := Array.repeat 256#usize 0#i64
  let i ← params.Format.l format
  let u ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let (e, b) := p.offset
  let u1 ←
    if e >= 256#usize
    then
      do
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) u 0#usize
      let i1 ← e - 256#usize
      let a2 ← Array.update a1 i1 (-1)#i64
      ok (index_mut_back a2)
    else
      do
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) u 0#usize
      let a2 ← Array.update a1 e 1#i64
      ok (index_mut_back a2)
  let u2 ←
    match p.first with
    | none => ok u1
    | some first =>
      do
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) u1 0#usize
      ok (index_mut_back first)
  let (a1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
      Std.I64 256#usize)) u2 1#usize
  let a2 ← Array.update a1 b 1#i64
  ok (index_mut_back a2)

/-- [glaze::steer::nearest]: loop body 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.nearest_loop0_loop0_loop0.body
  (lo : Slice (Array Std.I64 256#usize))
  (taken : alloc.vec.Vec (Array Bool 256#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (size : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × Std.I64) (Std.Usize × Std.Usize × Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, i1, size))
  | some i2 =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Bool
        256#usize)) taken k
    let b ← Array.index_usize a i2
    if b
    then ok (cont (iter1, i, i1, size))
    else
      let a1 ← Slice.index_usize lo k
      let i3 ← Array.index_usize a1 i2
      let i4 ← core.num.I64.abs i3
      if i4 > size
      then
        let a2 ← Slice.index_usize lo k
        let i5 ← Array.index_usize a2 i2
        let size1 ← core.num.I64.abs i5
        ok (cont (iter1, k, i2, size1))
      else ok (cont (iter1, i, i1, size))

/-- [glaze::steer::nearest]: loop 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.nearest_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lo : Slice (Array Std.I64 256#usize))
  (taken : alloc.vec.Vec (Array Bool 256#usize)) (i : Std.Usize)
  (i1 : Std.Usize) (size : Std.I64) (k : Std.Usize) :
  Result (Std.Usize × Std.Usize × Std.I64)
  := do
  loop
    (fun (iter1, i2, i3, size1) => steer.nearest_loop0_loop0_loop0.body lo
      taken k iter1 i2 i3 size1)
    (iter, i, i1, size)

/-- [glaze::steer::nearest]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.nearest_loop0_loop0.body
  (lo : Slice (Array Std.I64 256#usize))
  (taken : alloc.vec.Vec (Array Bool 256#usize))
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (size : Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Std.Usize
    × Std.I64) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, i1))
  | some k =>
    let (i2, i3, size1) ←
      steer.nearest_loop0_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        lo taken i i1 size k
    ok (cont (iter1, i2, i3, size1))

/-- [glaze::steer::nearest]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.nearest_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lo : Slice (Array Std.I64 256#usize))
  (taken : alloc.vec.Vec (Array Bool 256#usize)) (i : Std.Usize)
  (i1 : Std.Usize) (size : Std.I64) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, i2, i3, size1) => steer.nearest_loop0_loop0.body lo taken
      iter1 i2 i3 size1)
    (iter, i, i1, size)

/-- [glaze::steer::nearest]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.nearest_loop0.body
  (lo : Slice (Array Std.I64 256#usize)) (k_rows : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (near : Array (Std.Usize × Std.Usize) 6#usize)
  (taken : alloc.vec.Vec (Array Bool 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Std.Usize ×
    Std.Usize) 6#usize) × (alloc.vec.Vec (Array Bool 256#usize))) (Array
    (Std.Usize × Std.Usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done near)
  | some n =>
    let (i, i1) ←
      steer.nearest_loop0_loop0 { start := 0#usize, «end» := k_rows } lo taken
        0#usize 0#usize (-1)#i64
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Bool 256#usize)) taken i
    let a1 ← Array.update a i1 true
    let a2 ← Array.update near n (i, i1)
    let v := index_mut_back a1
    ok (cont (iter1, a2, v))

/-- [glaze::steer::nearest]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.nearest_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lo : Slice (Array Std.I64 256#usize)) (k_rows : Std.Usize)
  (near : Array (Std.Usize × Std.Usize) 6#usize)
  (taken : alloc.vec.Vec (Array Bool 256#usize)) :
  Result (Array (Std.Usize × Std.Usize) 6#usize)
  := do
  loop
    (fun (iter1, near1, taken1) => steer.nearest_loop0.body lo k_rows iter1
      near1 taken1)
    (iter, near, taken)

/-- [glaze::steer::nearest]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.nearest
  (lo : Slice (Array Std.I64 256#usize)) :
  Result (Array (Std.Usize × Std.Usize) 6#usize)
  := do
  let k_rows := Slice.len lo
  let near := Array.repeat 6#usize (0#usize, 0#usize)
  let a := Array.repeat 256#usize false
  let taken ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneBool)
      a k_rows
  steer.nearest_loop0 { start := 0#usize, «end» := 6#usize } lo k_rows near
    taken

/-- [glaze::steer::admissible]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.admissible_loop.body
  (u : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (s : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let i1 ← Array.index_usize u i
    let i2 ← Array.index_usize u i
    let i3 ← i1 * i2
    let i4 ← lift (IScalar.cast .I128 i3)
    let s1 ← s + i4
    ok (cont (iter1, s1))

/-- [glaze::steer::admissible]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.admissible_loop
  (iter : core.ops.range.Range Std.Usize) (u : Array Std.I64 256#usize)
  (s : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, s1) => steer.admissible_loop.body u iter1 s1)
    (iter, s)

/-- [glaze::steer::admissible]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.admissible
  (format : params.Format) (c : Array Std.I64 256#usize) : Result Bool := do
  let i ← params.Format.tau format
  let tau ← lift (UScalar.hcast .I128 i)
  let i1 ← params.Format.spread_hundredths format
  let spread ← lift (IScalar.cast .I128 i1)
  let a ← ring.adjoint_int c
  let u ← ring.mul_sparse c a
  let s ← steer.admissible_loop { start := 0#usize, «end» := ring.N } u 0#i128
  let i2 ← tau * tau
  let var ← s - i2
  let i3 ← 10000#i128 * var
  let i4 ← spread * spread
  ok (i3 <= i4)

/-- [glaze::steer::GAMMA2]
    Source: 'glaze/core/src/steer.rs' -/
@[global_simps, irreducible]
def _root_.glaze.steer.GAMMA2 : Result Std.I64 := do let i ← params.Q - 1#i64
                                                     i / 32#i64

/-- [glaze::steer::choose]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.choose_loop0_loop0.body
  (f : params.Format) (wd : Slice (Array Std.I64 256#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (hi : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (hi, lo))
  | some i =>
    let s ← params.Format.set f
    let a ← Slice.index_usize wd k
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.hcast .U32 i1)
    let (a1, l) ← mldsa.round.decompose s i2
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) hi k
    let a3 ← Array.update a2 i a1
    let (a4, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) lo k
    let i3 ← lift (IScalar.cast .I64 l)
    let a5 ← Array.update a4 i i3
    let v := index_mut_back1 a5
    let v1 := index_mut_back a3
    ok (cont (iter1, v1, v))

/-- [glaze::steer::choose]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.choose_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (f : params.Format)
  (wd : Slice (Array Std.I64 256#usize))
  (hi : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I64 256#usize)) (k : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, hi1, lo1) => steer.choose_loop0_loop0.body f wd k iter1 hi1
      lo1)
    (iter, hi, lo)

/-- [glaze::steer::choose]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.choose_loop0.body
  (f : params.Format) (wd : Slice (Array Std.I64 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (hi : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (hi, lo))
  | some k =>
    let (hi1, lo1) ←
      steer.choose_loop0_loop0 { start := 0#usize, «end» := 256#usize } f wd hi
        lo k
    ok (cont (iter1, hi1, lo1))

/-- [glaze::steer::choose]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.choose_loop0
  (iter : core.ops.range.Range Std.Usize) (f : params.Format)
  (wd : Slice (Array Std.I64 256#usize))
  (hi : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, hi1, lo1) => steer.choose_loop0.body f wd iter1 hi1 lo1)
    (iter, hi, lo)

/-- [glaze::steer::choose]: loop body 3:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.choose_loop1_loop0.body
  (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (near : Array (Std.Usize × Std.Usize) 6#usize) (choice : Std.I32)
  (iter : core.ops.range.Range Std.Usize)
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (m : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64 256#usize)))
    ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (w1, m))
  | some n =>
    let i ← choice >>> n
    let i1 ← lift (i &&& 1#i32)
    if i1 = 1#i32
    then
      let (k, _) ← Array.index_usize near n
      let (_, i2) ← Array.index_usize near n
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) lo k
      let i3 ← Array.index_usize a i2
      let (up, i4) ←
        if i3 >= 0#i64
        then ok (true, 1#i64)
        else ok (false, (-1)#i64)
      let (a1, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.I64 256#usize)) m k
      let a2 ← Array.update a1 i2 i4
      let i5 ←
        if up
        then
          do
          let a3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U32 256#usize)) w1 k
          let i6 ← Array.index_usize a3 i2
          let i7 ← i6 + 1#u32
          i7 % 16#u32
        else
          do
          let a3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
              Std.U32 256#usize)) w1 k
          let i6 ← Array.index_usize a3 i2
          let i7 ← i6 + 15#u32
          i7 % 16#u32
      let (a3, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U32 256#usize)) w1 k
      let a4 ← Array.update a3 i2 i5
      let v := index_mut_back a2
      let v1 := index_mut_back1 a4
      ok (cont (iter1, v1, v))
    else ok (cont (iter1, w1, m))

/-- [glaze::steer::choose]: loop 3:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.choose_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (near : Array (Std.Usize × Std.Usize) 6#usize) (choice : Std.I32)
  (w1 : alloc.vec.Vec (Array Std.U32 256#usize))
  (m : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result ((alloc.vec.Vec (Array Std.U32 256#usize)) × (alloc.vec.Vec (Array
    Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, w11, m1) => steer.choose_loop1_loop0.body lo near choice iter1
      w11 m1)
    (iter, w1, m)

/-- [glaze::steer::choose]: loop body 5:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.choose_loop1_loop1_loop0.body
  (r2 : Std.I64) (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (m : alloc.vec.Vec (Array Std.I64 256#usize)) (k : Std.Usize)
  (ct0 : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (score1 : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done score1)
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) lo k
    let i1 ← Array.index_usize a i
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) m k
    let i2 ← Array.index_usize a1 i
    let i3 ← i2 * 2#i64
    let i4 ← steer.GAMMA2
    let i5 ← i3 * i4
    let i6 ← i1 - i5
    let i7 ← Array.index_usize ct0 i
    let x ← i6 + i7
    let i8 ← core.num.I64.abs x
    let i9 ← steer.GAMMA2
    let g ← i9 - i8
    let i10 ← core.num.I64.abs g
    let i11 ← r2 - i10
    let i12 ← core.cmp.Ord.max.trait_default core.cmp.OrdI64 i11 0#i64
    let close ← lift (IScalar.cast .I128 i12)
    let i13 ←
      if g >= 0#i64
      then close * close
      else
        do
        let i14 ← lift (IScalar.cast .I128 r2)
        let i15 ← 2#i128 * i14
        let i16 ← lift (IScalar.cast .I128 r2)
        let i17 ← i15 * i16
        let i18 ← close * close
        i17 - i18
    let score2 ← score1 + i13
    ok (cont (iter1, score2))

/-- [glaze::steer::choose]: loop 5:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.choose_loop1_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (r2 : Std.I64)
  (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (m : alloc.vec.Vec (Array Std.I64 256#usize)) (score1 : Std.I128)
  (k : Std.Usize) (ct0 : Array Std.I64 256#usize) :
  Result Std.I128
  := do
  loop
    (fun (iter1, score2) => steer.choose_loop1_loop1_loop0.body r2 lo m k ct0
      iter1 score2)
    (iter, score1)

/-- [glaze::steer::choose]: loop body 4:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.choose_loop1_loop1.body
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (r2 : Std.I64)
  (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (m : alloc.vec.Vec (Array Std.I64 256#usize)) (c : Array Std.I64 256#usize)
  (iter : core.ops.range.Range Std.Usize) (score1 : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done score1)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v k
    let ct0 ← ring.mul_sparse c a
    let score2 ←
      steer.choose_loop1_loop1_loop0 { start := 0#usize, «end» := 256#usize }
        r2 lo m score1 k ct0
    ok (cont (iter1, score2))

/-- [glaze::steer::choose]: loop 4:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.choose_loop1_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (r2 : Std.I64)
  (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (m : alloc.vec.Vec (Array Std.I64 256#usize)) (c : Array Std.I64 256#usize)
  (score1 : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, score2) => steer.choose_loop1_loop1.body v r2 lo m c iter1
      score2)
    (iter, score1)

/-- [glaze::steer::choose]: loop body 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.choose_loop1.body
  (f : params.Format) (v : alloc.vec.Vec (Array Std.I64 256#usize))
  (r2 : Std.I64) (mu : Array Std.U8 64#usize) (e : Std.Usize) (b : Std.Usize)
  (k_rows : Std.Usize) (hi : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (near : Array (Std.Usize × Std.Usize) 6#usize)
  (iter : core.ops.range.Range Std.I32) (first_only : Bool)
  (best : Option steer.Pick) (least : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × Bool × (Option
    steer.Pick) × Std.I128) (Option steer.Pick))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done best)
  | some choice =>
    let w1 ←
      alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
        core.clone.CloneU32) hi
    let a := Array.repeat 256#usize 0#i64
    let m ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
        a k_rows
    let (w11, m1) ←
      steer.choose_loop1_loop0 { start := 0#usize, «end» := 6#usize } lo near
        choice w1 m
    let s := alloc.vec.Vec.deref w11
    let (c_tilde, c) ← fips.challenge f mu s
    let b1 ← steer.admissible f c
    if b1
    then
      if first_only
      then
        ok (done (some
          { offset := (e, b), first := none, w1 := w11, c_tilde, c }))
      else
        let score1 ←
          steer.choose_loop1_loop1 { start := 0#usize, «end» := k_rows } v r2
            lo m1 c 0#i128
        let b2 := core.option.Option.is_none best
        if b2
        then
          ok (cont (iter1, false, some
            { offset := (e, b), first := none, w1 := w11, c_tilde, c },
            score1))
        else
          if score1 < least
          then
            ok (cont (iter1, false, some
              { offset := (e, b), first := none, w1 := w11, c_tilde, c },
              score1))
          else ok (cont (iter1, false, best, least))
    else ok (cont (iter1, first_only, best, least))

/-- [glaze::steer::choose]: loop 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.choose_loop1
  (iter : core.ops.range.Range Std.I32) (f : params.Format)
  (v : alloc.vec.Vec (Array Std.I64 256#usize)) (r2 : Std.I64)
  (mu : Array Std.U8 64#usize) (first_only : Bool) (e : Std.Usize)
  (b : Std.Usize) (k_rows : Std.Usize)
  (hi : alloc.vec.Vec (Array Std.U32 256#usize))
  (lo : alloc.vec.Vec (Array Std.I64 256#usize))
  (near : Array (Std.Usize × Std.Usize) 6#usize) (best : Option steer.Pick)
  (least : Std.I128) :
  Result (Option steer.Pick)
  := do
  loop
    (fun (iter1, first_only1, best1, least1) => steer.choose_loop1.body f v r2
      mu e b k_rows hi lo near iter1 first_only1 best1 least1)
    (iter, first_only, best, least)

/-- [glaze::steer::choose]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.choose
  (table : steer.Table) (mu : Array Std.U8 64#usize)
  (wd : Slice (Array Std.I64 256#usize)) (first_only : Bool) (e : Std.Usize)
  (b : Std.Usize) :
  Result (Option steer.Pick)
  := do
  let k_rows ← params.Format.k table.format
  let a := Array.repeat 256#usize 0#u32
  let hi ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      k_rows
  let a1 := Array.repeat 256#usize 0#i64
  let lo ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64)
      a1 k_rows
  let (hi1, lo1) ←
    steer.choose_loop0 { start := 0#usize, «end» := k_rows } table.format wd hi
      lo
  let s := alloc.vec.Vec.deref lo1
  let near ← steer.nearest s
  let (_, r2) := table.reach
  steer.choose_loop1 { start := 0#i32, «end» := 64#i32 } table.format 
    table.t0 r2 mu first_only e b k_rows hi1 lo1 near none 0#i128

/-- [glaze::steer::summed]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.summed_loop0_loop0.body
  (cell : Std.I64) (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize)
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize cells r
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← i2 * cell
    let i4 ← lift (UScalar.hcast .I64 t)
    let i5 ← i4 * cell
    let i6 ← i5 / 2#i64
    let i7 ← i3 + i6
    let i8 ← i7 % params.Q
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out r
    let i9 ← lift (IScalar.hcast .U32 i8)
    let a2 ← Array.update a1 i i9
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [glaze::steer::summed]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.summed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cell : Std.I64)
  (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) (r : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => steer.summed_loop0_loop0.body cell cells t r iter1
      out1)
    (iter, out)

/-- [glaze::steer::summed]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.summed_loop0.body
  (cell : Std.I64) (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let out1 ←
      steer.summed_loop0_loop0 { start := 0#usize, «end» := 256#usize } cell
        cells t out r
    ok (cont (iter1, out1))

/-- [glaze::steer::summed]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.summed_loop0
  (iter : core.ops.range.Range Std.Usize) (cell : Std.I64)
  (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => steer.summed_loop0.body cell cells t iter1 out1)
    (iter, out)

/-- [glaze::steer::summed]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.summed
  (cell : Std.I64) (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len cells
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let i1 := Slice.len cells
  steer.summed_loop0 { start := 0#usize, «end» := i1 } cell cells t out

/-- [glaze::steer::{glaze::steer::Table}::shifted]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.shifted_loop0_loop0.body
  (self : steer.Table) (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (sign : Std.I64) (ex : Std.Usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I64 256#usize))) (steer.Table × (alloc.vec.Vec (Array Std.I64
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let a ← Slice.index_usize w k
    let i1 ← Array.index_usize a i
    let v ← lift (UScalar.hcast .I64 i1)
    let v1 ← Array.index_usize self.cols 0#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v1 k
    let i2 ← i + 256#usize
    let i3 ← i2 - ex
    let i4 ← i3 % 256#usize
    let a2 ← Array.index_usize a1 i4
    let a3 ← if i >= ex
             then ok a2
             else -. a2
    let i5 ← sign * a3
    let v2 ← v + i5
    let v3 ← Array.index_usize self.cols 1#usize
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v3 k
    let i6 ← i + 256#usize
    let i7 ← i6 - b
    let i8 ← i7 % 256#usize
    let a5 ← Array.index_usize a4 i8
    let a6 ← if i >= b
             then ok a5
             else -. a5
    let v4 ← v2 + a6
    let i9 ← core.num.I64.rem_euclid v4 params.Q
    let (a7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I64 256#usize)) out k
    let a8 ← Array.update a7 i i9
    let v5 := index_mut_back a8
    ok (cont (iter1, v5))

/-- [glaze::steer::{glaze::steer::Table}::shifted]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.shifted_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize) (sign : Std.I64)
  (ex : Std.Usize) (out : alloc.vec.Vec (Array Std.I64 256#usize))
  (k : Std.Usize) :
  Result (steer.Table × (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, out1) => steer.Table.shifted_loop0_loop0.body self w b sign ex
      k iter1 out1)
    (iter, out)

/-- [glaze::steer::{glaze::steer::Table}::shifted]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.shifted_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize) (sign : Std.I64)
  (ex : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table ×
    (alloc.vec.Vec (Array Std.I64 256#usize))) (alloc.vec.Vec (Array Std.I64
    256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (self1, out1) ←
      steer.Table.shifted_loop0_loop0 { start := 0#usize, «end» := 256#usize }
        self w b sign ex out k
    ok (cont (iter1, self1, out1))

/-- [glaze::steer::{glaze::steer::Table}::shifted]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.shifted_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize) (sign : Std.I64)
  (ex : Std.Usize) (out : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, self1, out1) => steer.Table.shifted_loop0.body w b sign ex
      iter1 self1 out1)
    (iter, self, out)

/-- [glaze::steer::{glaze::steer::Table}::shifted]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.shifted
  (self : steer.Table) (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (e : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I64 256#usize))
  := do
  let (sign, ex) ←
    if e >= 256#usize
    then do
         let i ← e - 256#usize
         ok ((-1)#i64, i)
    else ok (1#i64, e)
  let a := Array.repeat 256#usize 0#i64
  let i := Slice.len w
  let out ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      i
  let i1 := Slice.len w
  steer.Table.shifted_loop0 { start := 0#usize, «end» := i1 } self w b sign ex
    out

/-- [glaze::steer::{glaze::steer::Table}::scan]: loop body 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.scan_loop0_loop0_loop0.body
  (cost : Array Std.U32 256#usize) (a0 : Slice Std.U8)
  (ck : Array Std.U8 256#usize) (iter : core.ops.range.Range Std.Usize)
  (row : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Array.index_usize ck i
    let i2 ← Slice.index_usize a0 i
    let i3 ← lift (core.num.U8.wrapping_add i1 i2)
    let i4 ← lift (UScalar.cast .Usize i3)
    let i5 ← Array.index_usize cost i4
    let row1 ← row + i5
    ok (cont (iter1, row1))

/-- [glaze::steer::{glaze::steer::Table}::scan]: loop 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.scan_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (cost : Array Std.U32 256#usize)
  (a0 : Slice Std.U8) (row : Std.U32) (ck : Array Std.U8 256#usize) :
  Result Std.U32
  := do
  loop
    (fun (iter1, row1) => steer.Table.scan_loop0_loop0_loop0.body cost a0 ck
      iter1 row1)
    (iter, row)

/-- [glaze::steer::{glaze::steer::Table}::scan]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.scan_loop0_loop0.body
  (self : steer.Table) (cost : Array Std.U32 256#usize)
  (c1 : Slice (Array Std.U8 256#usize)) (least : Std.U64) (e : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (score1 : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) (steer.Table
    × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, score1))
  | some k =>
    let a0 ←
      if e < 256#usize
      then
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 768#usize)) self.coarse_pos k
        let i ← 256#usize - e
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
          { start := i }
      else
        do
        let a ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 768#usize)) self.coarse_neg k
        let i ← e - 256#usize
        let i1 ← 256#usize - i
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a
          { start := i1 }
    let ck ← Slice.index_usize c1 k
    let row ←
      steer.Table.scan_loop0_loop0_loop0
        { start := 0#usize, «end» := 256#usize } cost a0 0#u32 ck
    let i ← lift (UScalar.cast .U64 row)
    let score2 ← score1 + i
    if score2 >= least
    then ok (done (self, score2))
    else ok (cont (iter1, score2))

/-- [glaze::steer::{glaze::steer::Table}::scan]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.scan_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (cost : Array Std.U32 256#usize) (c1 : Slice (Array Std.U8 256#usize))
  (least : Std.U64) (e : Std.Usize) (score1 : Std.U64) :
  Result (steer.Table × Std.U64)
  := do
  loop
    (fun (iter1, score2) => steer.Table.scan_loop0_loop0.body self cost c1
      least e iter1 score2)
    (iter, score1)

/-- [glaze::steer::{glaze::steer::Table}::scan]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.scan_loop0.body
  (cost : Array Std.U32 256#usize) (c1 : Slice (Array Std.U8 256#usize))
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (least : Std.U64) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × Std.U64
    × Std.Usize) (Std.U64 × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (least, «at»))
  | some e =>
    let i := Slice.len c1
    let (self1, score1) ←
      steer.Table.scan_loop0_loop0 { start := 0#usize, «end» := i } self cost
        c1 least e 0#u64
    if score1 < least
    then ok (cont (iter1, self1, score1, e))
    else ok (cont (iter1, self1, least, «at»))

/-- [glaze::steer::{glaze::steer::Table}::scan]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.scan_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (cost : Array Std.U32 256#usize) (c1 : Slice (Array Std.U8 256#usize))
  (least : Std.U64) («at» : Std.Usize) :
  Result (Std.U64 × Std.Usize)
  := do
  loop
    (fun (iter1, self1, least1, at1) => steer.Table.scan_loop0.body cost c1
      iter1 self1 least1 at1)
    (iter, self, least, «at»)

/-- [glaze::steer::{glaze::steer::Table}::scan]:
    Source: 'glaze/core/src/steer.rs' -/
@[reducible]
def _root_.glaze.steer.Table.scan
  (self : steer.Table) (cost : Array Std.U32 256#usize)
  (c1 : Slice (Array Std.U8 256#usize)) («from» : Std.U64) :
  Result (Std.U64 × Std.Usize)
  := do
  steer.Table.scan_loop0 { start := 0#usize, «end» := 512#usize } self cost c1
    «from» 0#usize

/-- [glaze::steer::{glaze::steer::Table}::costs]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.costs_loop.body
  (r : Std.I64) (iter : core.ops.range.Range Std.I64)
  (cost : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I64) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI64 iter
  match o with
  | none => ok (done cost)
  | some u =>
    let i ← 256#i64 - u
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdI64 u i
    let i2 ← r - i1
    let x ← core.cmp.Ord.max.trait_default core.cmp.OrdI64 i2 0#i64
    let i3 ← x * x
    let i4 ← lift (IScalar.hcast .Usize u)
    let i5 ← lift (IScalar.hcast .U32 i3)
    let a ← Array.update cost i4 i5
    ok (cont (iter1, a))

/-- [glaze::steer::{glaze::steer::Table}::costs]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.costs_loop
  (iter : core.ops.range.Range Std.I64) (r : Std.I64)
  (cost : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, cost1) => steer.Table.costs_loop.body r iter1 cost1)
    (iter, cost)

/-- [glaze::steer::{glaze::steer::Table}::costs]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.costs
  (self : steer.Table) : Result (Array Std.U32 256#usize) := do
  let (i, _) := self.reach
  let i1 ← i <<< 16#i32
  let i2 ← i1 / params.Q
  let r ← i2 >>> 4#i32
  let cost := Array.repeat 256#usize 0#u32
  steer.Table.costs_loop { start := 0#i64, «end» := 256#i64 } r cost

/-- [glaze::steer::image]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.image_loop0.body
  (y : Array Std.I32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (hat : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done hat)
  | some i =>
    let i1 ← Array.index_usize y i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← mldsa.ring.reduce_signed i2
    let a ← Array.update hat i i3
    ok (cont (iter1, a))

/-- [glaze::steer::image]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.image_loop0
  (iter : core.ops.range.Range Std.Usize) (y : Array Std.I32 256#usize)
  (hat : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, hat1) => steer.image_loop0.body y iter1 hat1)
    (iter, hat)

/-- [glaze::steer::image]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.image_loop1.body
  (first : Slice (Array Std.U32 256#usize)) (hat : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some r =>
    let a ← Slice.index_usize first r
    let p ← mldsa.ring.product a hat
    let p1 ← mldsa.ring.intt p
    let out1 ← alloc.vec.Vec.push out p1
    ok (cont (iter1, out1))

/-- [glaze::steer::image]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.image_loop1
  (iter : core.ops.range.Range Std.Usize)
  (first : Slice (Array Std.U32 256#usize)) (hat : Array Std.U32 256#usize)
  (out : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, out1) => steer.image_loop1.body first hat iter1 out1)
    (iter, out)

/-- [glaze::steer::image]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.image
  (first : Slice (Array Std.U32 256#usize)) (y : Array Std.I32 256#usize) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let hat := Array.repeat 256#usize 0#u32
  let hat1 ← steer.image_loop0 { start := 0#usize, «end» := 256#usize } y hat
  let hat2 ← mldsa.ring.ntt hat1
  let i := Slice.len first
  let out := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i
  let i1 := Slice.len first
  steer.image_loop1 { start := 0#usize, «end» := i1 } first hat2 out

/-- [glaze::steer::turned]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.turned
  (a : Array Std.I64 256#usize) (e : Std.Usize) (i : Std.Usize) :
  Result Std.I64
  := do
  if i >= e
  then let i1 ← i - e
       Array.index_usize a i1
  else
    let i1 ← i + 256#usize
    let i2 ← i1 - e
    let i3 ← Array.index_usize a i2
    -. i3

/-- [glaze::steer::coarse]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.coarse (v : Std.U16) : Result Std.U8 := do
  let i ← lift (core.num.U16.wrapping_add v 8#u16)
  let i1 ← i >>> 4#i32
  ok (UScalar.cast .U8 i1)

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_centred_loop0_loop0.body
  (self : steer.Table) (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (top : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (steer.Table × (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, top))
  | some i =>
    let a ← Slice.index_usize w 0#usize
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let v ← Array.index_usize self.cols 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v 0#usize
    let i3 ← steer.turned a1 b i
    let i4 ← i2 + i3
    let i5 ← core.num.I64.rem_euclid i4 params.Q
    let i6 ← lift (IScalar.hcast .U32 i5)
    let a2 ← Array.update top i i6
    ok (cont (iter1, a2))

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_centred_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (top : Array Std.U32 256#usize) :
  Result (steer.Table × (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, top1) => steer.Table.best_centred_loop0_loop0.body self w b
      iter1 top1)
    (iter, top)

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop body 3:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_centred_loop0_loop1_loop0.body
  (self : steer.Table) (b : Std.Usize)
  (moved : alloc.vec.Vec (Array Std.U32 256#usize)) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (steer.Table × (alloc.vec.Vec (Array Std.U8
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, c1))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) moved k
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let v ← Array.index_usize self.cols 1#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) v k
    let i3 ← steer.turned a1 b i
    let i4 ← i2 + i3
    let v1 ← core.num.I64.rem_euclid i4 params.Q
    let i5 ← steer.phase v1
    let i6 ← lift (core.num.U16.wrapping_add i5 2048#u16)
    let i7 ← steer.coarse i6
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) c1 k
    let a3 ← Array.update a2 i i7
    let v2 := index_mut_back a3
    ok (cont (iter1, v2))

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop 3:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_centred_loop0_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) (b : Std.Usize)
  (moved : alloc.vec.Vec (Array Std.U32 256#usize)) (k : Std.Usize) :
  Result (steer.Table × (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  loop
    (fun (iter1, c11) => steer.Table.best_centred_loop0_loop1_loop0.body self b
      moved k iter1 c11)
    (iter, c1)

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop body 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_centred_loop0_loop1.body
  (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize))
  (moved : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table ×
    (alloc.vec.Vec (Array Std.U8 256#usize)) × (alloc.vec.Vec (Array Std.U32
    256#usize))) (steer.Table × (alloc.vec.Vec (Array Std.U8 256#usize)) ×
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, c1, moved))
  | some k =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) moved k
    let a1 ← Slice.index_usize w k
    let a2 ← mldsa.ring.add_assign a a1
    let moved1 := index_mut_back a2
    let (self1, c11) ←
      steer.Table.best_centred_loop0_loop1_loop0
        { start := 0#usize, «end» := 256#usize } self c1 b moved1 k
    ok (cont (iter1, self1, c11, moved1))

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_centred_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (w : Slice (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) (b : Std.Usize)
  (moved : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (steer.Table × (alloc.vec.Vec (Array Std.U8 256#usize)) ×
    (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, self1, c11, moved1) =>
      steer.Table.best_centred_loop0_loop1.body w b iter1 self1 c11 moved1)
    (iter, self, c1, moved)

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_centred_loop0.body
  (file : centred.File) (first : Slice (Array Std.U32 256#usize))
  (w : Slice (Array Std.U32 256#usize)) (cost : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (least : Std.U64) (at_b : Std.Usize) (at_e : Std.Usize)
  (y : Array Std.I32 256#usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × Std.U64
    × Std.Usize × Std.Usize × (Array Std.I32 256#usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize)) × (alloc.vec.Vec (Array Std.U8 256#usize)))
    (steer.Table × Std.Usize × Std.Usize × (Array Std.I32 256#usize) ×
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, at_b, at_e, y, base))
  | some b =>
    let top := Array.repeat 256#usize 0#u32
    let (self1, top1) ←
      steer.Table.best_centred_loop0_loop0
        { start := 0#usize, «end» := 256#usize } self w b top
    let y_b ← centred.File.centre file top1
    let moved ← steer.image first y_b
    let i := Slice.len w
    let (self2, c11, moved1) ←
      steer.Table.best_centred_loop0_loop1 { start := 0#usize, «end» := i }
        self1 w c1 b moved
    let s := alloc.vec.Vec.deref c11
    let (score1, e) ← steer.Table.scan self2 cost s least
    if score1 < least
    then ok (cont (iter1, self2, score1, b, e, y_b, moved1, c11))
    else ok (cont (iter1, self2, least, at_b, at_e, y, base, c11))

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_centred_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (file : centred.File) (first : Slice (Array Std.U32 256#usize))
  (w : Slice (Array Std.U32 256#usize)) (cost : Array Std.U32 256#usize)
  (least : Std.U64) (at_b : Std.Usize) (at_e : Std.Usize)
  (y : Array Std.I32 256#usize)
  (base : alloc.vec.Vec (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (steer.Table × Std.Usize × Std.Usize × (Array Std.I32 256#usize) ×
    (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, self1, least1, at_b1, at_e1, y1, base1, c11) =>
      steer.Table.best_centred_loop0.body file first w cost iter1 self1 least1
      at_b1 at_e1 y1 base1 c11)
    (iter, self, least, at_b, at_e, y, base, c1)

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop body 4:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_centred_loop1.body
  (file : centred.File) (iter : core.ops.range.Range Std.Usize)
  (v0 : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v0)
  | some i =>
    let a ← centred.File.impl.v0 file
    let i1 ← Array.index_usize a i
    let i2 ← lift (IScalar.cast .I64 i1)
    let a1 ← Array.update v0 i i2
    ok (cont (iter1, a1))

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop 4:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_centred_loop1
  (iter : core.ops.range.Range Std.Usize) (file : centred.File)
  (v0 : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, v01) => steer.Table.best_centred_loop1.body file iter1 v01)
    (iter, v0)

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop body 5:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_centred_loop2.body
  (at_e : Std.Usize) (y : Array Std.I32 256#usize)
  (v0 : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (u : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done u)
  | some i =>
    let step ←
      if at_e < 256#usize
      then steer.turned v0 at_e i
      else do
           let i1 ← at_e - 256#usize
           let i2 ← steer.turned v0 i1 i
           -. i2
    let i1 ← Array.index_usize y i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← i2 + step
    let i4 ← mldsa.ring.reduce_signed i3
    let i5 ← mldsa.ring.centre i4
    let i6 ← lift (IScalar.cast .I64 i5)
    let a ← Array.update u i i6
    ok (cont (iter1, a))

/-- [glaze::steer::{glaze::steer::Table}::best_centred]: loop 5:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_centred_loop2
  (iter : core.ops.range.Range Std.Usize) (at_e : Std.Usize)
  (y : Array Std.I32 256#usize) (v0 : Array Std.I64 256#usize)
  (u : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, u1) => steer.Table.best_centred_loop2.body at_e y v0 iter1 u1)
    (iter, u)

/-- [glaze::steer::{glaze::steer::Table}::best_centred]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.best_centred
  (self : steer.Table) (file : centred.File)
  (first : Slice (Array Std.U32 256#usize))
  (w : Slice (Array Std.U32 256#usize)) :
  Result (Std.Usize × Std.Usize × (alloc.vec.Vec (Array Std.I64 256#usize)) ×
    (Array Std.I64 256#usize))
  := do
  let cost ← steer.Table.costs self
  let y := Array.repeat 256#usize 0#i32
  let base ←
    alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
      core.clone.CloneU32) w
  let a := Array.repeat 256#usize 0#u8
  let i := Slice.len w
  let c1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8) a
      i
  let (self1, at_b, at_e, y1, base1) ←
    steer.Table.best_centred_loop0 { start := 0#usize, «end» := 8#usize } self
      file first w cost core.num.U64.MAX 0#usize 0#usize y base c1
  let v0 := Array.repeat 256#usize 0#i64
  let v01 ←
    steer.Table.best_centred_loop1 { start := 0#usize, «end» := 256#usize }
      file v0
  let u := Array.repeat 256#usize 0#i64
  let u1 ←
    steer.Table.best_centred_loop2 { start := 0#usize, «end» := 256#usize }
      at_e y1 v01 u
  let s := alloc.vec.Vec.deref base1
  let v ← steer.Table.shifted self1 s at_b at_e
  ok (at_b, at_e, v, u1)

/-- [glaze::steer::{glaze::steer::Table}::best_offset]: loop body 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_offset_loop0_loop0_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (k : Std.Usize) (a1 : Slice Std.U16)
  (iter : core.ops.range.Range Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c1)
  | some i =>
    let a ← Slice.index_usize w k
    let i1 ← Array.index_usize a i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← steer.phase i2
    let i4 ← Slice.index_usize a1 i
    let i5 ← lift (core.num.U16.wrapping_add i3 i4)
    let i6 ← lift (core.num.U16.wrapping_add i5 2048#u16)
    let i7 ← steer.coarse i6
    let (a2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 256#usize)) c1 k
    let a3 ← Array.update a2 i i7
    let v := index_mut_back a3
    ok (cont (iter1, v))

/-- [glaze::steer::{glaze::steer::Table}::best_offset]: loop 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_offset_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (w : Slice (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) (k : Std.Usize)
  (a1 : Slice Std.U16) :
  Result (alloc.vec.Vec (Array Std.U8 256#usize))
  := do
  loop
    (fun (iter1, c11) => steer.Table.best_offset_loop0_loop0_loop0.body w k a1
      iter1 c11)
    (iter, c1)

/-- [glaze::steer::{glaze::steer::Table}::best_offset]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_offset_loop0_loop0.body
  (self : steer.Table) (w : Slice (Array Std.U32 256#usize)) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 256#usize))) (steer.Table × (alloc.vec.Vec (Array Std.U8
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, c1))
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U16
        768#usize)) self.second k
    let i ← 256#usize - b
    let a1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U16)) a
        { start := i }
    let c11 ←
      steer.Table.best_offset_loop0_loop0_loop0
        { start := 0#usize, «end» := 256#usize } w c1 k a1
    ok (cont (iter1, c11))

/-- [glaze::steer::{glaze::steer::Table}::best_offset]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_offset_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (w : Slice (Array Std.U32 256#usize))
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) (b : Std.Usize) :
  Result (steer.Table × (alloc.vec.Vec (Array Std.U8 256#usize)))
  := do
  loop
    (fun (iter1, c11) => steer.Table.best_offset_loop0_loop0.body self w b
      iter1 c11)
    (iter, c1)

/-- [glaze::steer::{glaze::steer::Table}::best_offset]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.best_offset_loop0.body
  (w : Slice (Array Std.U32 256#usize)) (cost : Array Std.U32 256#usize)
  (rows : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : steer.Table) (least : Std.U64) (at_b : Std.Usize) (at_e : Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × steer.Table × Std.U64
    × Std.Usize × Std.Usize × (alloc.vec.Vec (Array Std.U8 256#usize)))
    (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (at_b, at_e))
  | some b =>
    let (self1, c11) ←
      steer.Table.best_offset_loop0_loop0 { start := 0#usize, «end» := rows }
        self w c1 b
    let s := alloc.vec.Vec.deref c11
    let (score1, e) ← steer.Table.scan self1 cost s least
    if score1 < least
    then ok (cont (iter1, self1, score1, b, e, c11))
    else ok (cont (iter1, self1, least, at_b, at_e, c11))

/-- [glaze::steer::{glaze::steer::Table}::best_offset]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.best_offset_loop0
  (iter : core.ops.range.Range Std.Usize) (self : steer.Table)
  (w : Slice (Array Std.U32 256#usize)) (cost : Array Std.U32 256#usize)
  (least : Std.U64) (at_b : Std.Usize) (at_e : Std.Usize) (rows : Std.Usize)
  (c1 : alloc.vec.Vec (Array Std.U8 256#usize)) :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, self1, least1, at_b1, at_e1, c11) =>
      steer.Table.best_offset_loop0.body w cost rows iter1 self1 least1 at_b1
      at_e1 c11)
    (iter, self, least, at_b, at_e, c1)

/-- [glaze::steer::{glaze::steer::Table}::best_offset]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.best_offset
  (self : steer.Table) (w : Slice (Array Std.U32 256#usize)) :
  Result (Std.Usize × Std.Usize)
  := do
  let cost ← steer.Table.costs self
  let rows := Slice.len w
  let a := Array.repeat 256#usize 0#u8
  let c1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU8) a
      rows
  steer.Table.best_offset_loop0 { start := 0#usize, «end» := 8#usize } self w
    cost core.num.U64.MAX 0#usize 0#usize rows c1

/-- [glaze::steer::steer_with_image]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.steer_with_image
  (table : steer.Table) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize) :
  Result (Option (steer.Pick × (alloc.vec.Vec (Array Std.I64 256#usize))))
  := do
  let i := Slice.len cells
  let i1 ← params.Format.k table.format
  if i != i1
  then ok none
  else
    let w ← steer.summed table.cell cells t
    let (o, b, e, wd, first) ←
      match table.centred with
      | none =>
        do
        let s := alloc.vec.Vec.deref w
        let (b1, e1) ← steer.Table.best_offset table s
        let s1 := alloc.vec.Vec.deref w
        let v ← steer.Table.shifted table s1 b1 e1
        ok (none, b1, e1, v, none)
      | some both =>
        do
        let (file, column) := both
        let s := alloc.vec.Vec.deref column
        let s1 := alloc.vec.Vec.deref w
        let (b1, e1, wd1, u) ← steer.Table.best_centred table file s s1
        ok (table.centred, b1, e1, wd1, some u)
    let s := alloc.vec.Vec.deref wd
    let a ← Slice.index_usize cells 0#usize
    let i2 ← Array.index_usize a 0#usize
    let i3 ← lift (i2 &&& 15#u16)
    let o1 ← steer.choose { table with centred := o } mu s (i3 = 0#u16) e b
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (some ({ val with first }, wd))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (steer.Pick × (alloc.vec.Vec (Array Std.I64 256#usize))) residual

/-- [glaze::steer::{glaze::steer::Table}::set_t0]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.set_t0
  (self : steer.Table) (t0 : alloc.vec.Vec (Array Std.I64 256#usize)) :
  Result steer.Table
  := do
  ok { self with t0 }

/-- [glaze::steer::entry]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.entry_loop.body
  (p : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [glaze::steer::entry]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.entry_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => steer.entry_loop.body p iter1 out1)
    (iter, out)

/-- [glaze::steer::entry]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.entry
  (a : mldsa.ring.Matrix) (r : Std.Usize) (s : Std.Usize) :
  Result (Array Std.I64 256#usize)
  := do
  let a1 ← Array.index_usize a.rows r
  let p ← Array.index_usize a1 s
  let p1 ← mldsa.ring.intt p
  let out := Array.repeat 256#usize 0#i64
  steer.entry_loop { start := 0#usize, «end» := 256#usize } p1 out

/-- [glaze::steer::wide]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.wide_loop.body
  (p : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I64 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    256#usize)) (Array Std.I64 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let a ← Array.update out i i2
    ok (cont (iter1, a))

/-- [glaze::steer::wide]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.wide_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.U32 256#usize)
  (out : Array Std.I64 256#usize) :
  Result (Array Std.I64 256#usize)
  := do
  loop
    (fun (iter1, out1) => steer.wide_loop.body p iter1 out1)
    (iter, out)

/-- [glaze::steer::wide]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.wide
  (p : Array Std.U32 256#usize) : Result (Array Std.I64 256#usize) := do
  let out := Array.repeat 256#usize 0#i64
  steer.wide_loop { start := 0#usize, «end» := 256#usize } p out

/-- [glaze::steer::{glaze::steer::Table}::build]: loop body 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.build_loop0_loop0_loop0.body
  (a : Array Std.I64 256#usize) (iter : core.ops.range.Range Std.Usize)
  (row : Array Std.U16 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U16
    768#usize)) (Array Std.U16 768#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let i1 ← Array.index_usize a i
    let ph ← steer.phase i1
    let i2 ← lift (core.num.U16.wrapping_sub 0#u16 ph)
    let row1 ← Array.update row i i2
    let i3 ← 256#usize + i
    let row2 ← Array.update row1 i3 ph
    let i4 ← lift (core.num.U16.wrapping_sub 0#u16 ph)
    let i5 ← 512#usize + i
    let a1 ← Array.update row2 i5 i4
    ok (cont (iter1, a1))

/-- [glaze::steer::{glaze::steer::Table}::build]: loop 2:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.build_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.I64 256#usize)
  (row : Array Std.U16 768#usize) :
  Result (Array Std.U16 768#usize)
  := do
  loop
    (fun (iter1, row1) => steer.Table.build_loop0_loop0_loop0.body a iter1
      row1)
    (iter, row)

/-- [glaze::steer::{glaze::steer::Table}::build]: loop body 3:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.build_loop0_loop0_loop1.body
  (row : Array Std.U16 768#usize) (iter : core.ops.range.Range Std.Usize)
  (pos : Array Std.U8 768#usize) (neg : Array Std.U8 768#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    768#usize) × (Array Std.U8 768#usize)) ((Array Std.U8 768#usize) × (Array
    Std.U8 768#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pos, neg))
  | some i =>
    let i1 ← Array.index_usize row i
    let i2 ← steer.coarse i1
    let a ← Array.update pos i i2
    let i3 ← Array.index_usize row i
    let i4 ← lift (core.num.U16.wrapping_sub 0#u16 i3)
    let i5 ← steer.coarse i4
    let a1 ← Array.update neg i i5
    ok (cont (iter1, a, a1))

/-- [glaze::steer::{glaze::steer::Table}::build]: loop 3:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.build_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U16 768#usize)
  (pos : Array Std.U8 768#usize) (neg : Array Std.U8 768#usize) :
  Result ((Array Std.U8 768#usize) × (Array Std.U8 768#usize))
  := do
  loop
    (fun (iter1, pos1, neg1) => steer.Table.build_loop0_loop0_loop1.body row
      iter1 pos1 neg1)
    (iter, pos, neg)

/-- [glaze::steer::{glaze::steer::Table}::build]: loop body 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.build_loop0_loop0.body
  (m : mldsa.ring.Matrix) (moved : alloc.vec.Vec (Array Std.U32 256#usize))
  (r : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (coarse_pos : alloc.vec.Vec (Array Std.U8 768#usize))
  (coarse_neg : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 768#usize))
  (cols : Array (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U8 768#usize)) ×
    (alloc.vec.Vec (Array Std.U16 768#usize)) × (Array (alloc.vec.Vec (Array
    Std.I64 256#usize)) 2#usize)) ((alloc.vec.Vec (Array Std.U8 768#usize)) ×
    (alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16
    768#usize)) × (Array (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coarse_pos, coarse_neg, second, cols))
  | some s =>
    let (r1, a) ←
      if s = 0#usize
      then
        do
        let b ← alloc.vec.Vec.is_empty Global moved
        let a1 ←
          if b
          then steer.entry m r s
          else
            do
            let a2 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
                Std.U32 256#usize)) moved r
            steer.wide a2
        ok (iter1, a1)
      else do
           let a1 ← steer.entry m r s
           ok (iter1, a1)
    let row := Array.repeat 768#usize 0#u16
    let row1 ←
      steer.Table.build_loop0_loop0_loop0
        { start := 0#usize, «end» := 256#usize } a row
    if s = 0#usize
    then
      let pos := Array.repeat 768#usize 0#u8
      let neg := Array.repeat 768#usize 0#u8
      let (pos1, neg1) ←
        steer.Table.build_loop0_loop0_loop1
          { start := 0#usize, «end» := 768#usize } row1 pos neg
      let coarse_pos1 ← alloc.vec.Vec.push coarse_pos pos1
      let coarse_neg1 ← alloc.vec.Vec.push coarse_neg neg1
      let (v, index_mut_back) ← Array.index_mut_usize cols s
      let v1 ← alloc.vec.Vec.push v a
      let a1 := index_mut_back v1
      ok (cont (r1, coarse_pos1, coarse_neg1, second, a1))
    else
      let second1 ← alloc.vec.Vec.push second row1
      let (v, index_mut_back) ← Array.index_mut_usize cols s
      let v1 ← alloc.vec.Vec.push v a
      let a1 := index_mut_back v1
      ok (cont (r1, coarse_pos, coarse_neg, second1, a1))

/-- [glaze::steer::{glaze::steer::Table}::build]: loop 1:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.build_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (m : mldsa.ring.Matrix)
  (moved : alloc.vec.Vec (Array Std.U32 256#usize))
  (coarse_pos : alloc.vec.Vec (Array Std.U8 768#usize))
  (coarse_neg : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 768#usize))
  (cols : Array (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize)
  (r : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array
    Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16 768#usize)) × (Array
    (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize))
  := do
  loop
    (fun (iter1, coarse_pos1, coarse_neg1, second1, cols1) =>
      steer.Table.build_loop0_loop0.body m moved r iter1 coarse_pos1
      coarse_neg1 second1 cols1)
    (iter, coarse_pos, coarse_neg, second, cols)

/-- [glaze::steer::{glaze::steer::Table}::build]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.build_loop0.body
  (m : mldsa.ring.Matrix) (moved : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (coarse_pos : alloc.vec.Vec (Array Std.U8 768#usize))
  (coarse_neg : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 768#usize))
  (cols : Array (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U8 768#usize)) ×
    (alloc.vec.Vec (Array Std.U16 768#usize)) × (Array (alloc.vec.Vec (Array
    Std.I64 256#usize)) 2#usize)) ((alloc.vec.Vec (Array Std.U8 768#usize)) ×
    (alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16
    768#usize)) × (Array (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (coarse_pos, coarse_neg, second, cols))
  | some r =>
    let (coarse_pos1, coarse_neg1, second1, cols1) ←
      steer.Table.build_loop0_loop0 { start := 0#usize, «end» := 2#usize } m
        moved coarse_pos coarse_neg second cols r
    ok (cont (iter1, coarse_pos1, coarse_neg1, second1, cols1))

/-- [glaze::steer::{glaze::steer::Table}::build]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.build_loop0
  (iter : core.ops.range.Range Std.Usize) (m : mldsa.ring.Matrix)
  (moved : alloc.vec.Vec (Array Std.U32 256#usize))
  (coarse_pos : alloc.vec.Vec (Array Std.U8 768#usize))
  (coarse_neg : alloc.vec.Vec (Array Std.U8 768#usize))
  (second : alloc.vec.Vec (Array Std.U16 768#usize))
  (cols : Array (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize) :
  Result ((alloc.vec.Vec (Array Std.U8 768#usize)) × (alloc.vec.Vec (Array
    Std.U8 768#usize)) × (alloc.vec.Vec (Array Std.U16 768#usize)) × (Array
    (alloc.vec.Vec (Array Std.I64 256#usize)) 2#usize))
  := do
  loop
    (fun (iter1, coarse_pos1, coarse_neg1, second1, cols1) =>
      steer.Table.build_loop0.body m moved iter1 coarse_pos1 coarse_neg1
      second1 cols1)
    (iter, coarse_pos, coarse_neg, second, cols)

/-- [glaze::steer::{glaze::steer::Table}::build]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.build
  (p : fips.Public) (hidden : Std.I64) (cell : Std.I64)
  (centred1 : Option (centred.File × (alloc.vec.Vec (Array Std.U32
  256#usize)))) :
  Result steer.Table
  := do
  let k ← params.Format.k p.format
  let (centred2, moved) ←
    match centred1 with
    | none => ok (none, alloc.vec.Vec.new (Array Std.U32 256#usize))
    | some both =>
      do
      let (file, first) := both
      let s := alloc.vec.Vec.deref first
      let a ← centred.File.impl.v0 file
      let moved1 ← steer.image s a
      ok (centred1, moved1)
  let coarse_pos := alloc.vec.Vec.with_capacity (Array Std.U8 768#usize) k
  let coarse_neg := alloc.vec.Vec.with_capacity (Array Std.U8 768#usize) k
  let second := alloc.vec.Vec.with_capacity (Array Std.U16 768#usize) k
  let v := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) k
  let v1 := alloc.vec.Vec.with_capacity (Array Std.I64 256#usize) k
  let (coarse_pos1, coarse_neg1, second1, cols) ←
    steer.Table.build_loop0 { start := 0#usize, «end» := k } p.a moved
      coarse_pos coarse_neg second (Array.make 2#usize [ v, v1 ])
  let t0 ←
    alloc.vec.CloneVec.clone (core.clone.CloneArray 256#usize
      core.clone.CloneI64) p.t0
  let i ← params.Format.tau p.format
  let tau ← lift (UScalar.hcast .I128 i)
  let i1 ← lift (IScalar.cast .I128 hidden)
  let i2 ← lift (IScalar.cast .I128 hidden)
  let i3 ← i1 * i2
  let i4 ← 1#i128 <<< 26#i32
  let i5 ← tau * i4
  let i6 ← i5 / 12#i128
  let i7 ← i3 + i6
  let w ← lift (IScalar.hcast .U128 i7)
  let i8 ← core.num.U128.isqrt w
  let wid ← lift (UScalar.hcast .I64 i8)
  let i9 ← wid * 24#i64
  let i10 ← i9 / 10#i64
  let i11 ← hidden * 24#i64
  let i12 ← i11 / 10#i64
  ok
    {
      format := p.format,
      cell,
      coarse_pos := coarse_pos1,
      coarse_neg := coarse_neg1,
      second := second1,
      cols,
      t0,
      reach := (i10, i12),
      centred := centred2
    }

/-- [glaze::steer::{glaze::steer::Table}::centred]: loop body 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop_body]
def _root_.glaze.steer.Table.impl.centred_loop.body
  (m : mldsa.ring.Matrix) (iter : core.ops.range.Range Std.Usize)
  (first : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (mldsa.ring.Matrix × (alloc.vec.Vec (Array Std.U32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (m, first))
  | some r =>
    let a ← Array.index_usize m.rows r
    let a1 ← Array.index_usize a 0#usize
    let first1 ← alloc.vec.Vec.push first a1
    ok (cont (iter1, first1))

/-- [glaze::steer::{glaze::steer::Table}::centred]: loop 0:
    Source: 'glaze/core/src/steer.rs' -/
@[rust_loop]
def _root_.glaze.steer.Table.impl.centred_loop
  (iter : core.ops.range.Range Std.Usize) (m : mldsa.ring.Matrix)
  (first : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (mldsa.ring.Matrix × (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, first1) => steer.Table.impl.centred_loop.body m iter1 first1)
    (iter, first)

/-- [glaze::steer::{glaze::steer::Table}::centred]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.impl.centred
  (p : fips.Public) (hidden : Std.I64) (cell : Std.I64) (file : centred.File) :
  Result steer.Table
  := do
  let i ← params.Format.k p.format
  let first := alloc.vec.Vec.with_capacity (Array Std.U32 256#usize) i
  let i1 ← params.Format.k p.format
  let (m, first1) ←
    steer.Table.impl.centred_loop { start := 0#usize, «end» := i1 } p.a first
  steer.Table.build { p with a := m } hidden cell (some (file, first1))

/-- [glaze::steer::steer]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.steer
  (table : steer.Table) (mu : Array Std.U8 64#usize)
  (cells : Slice (Array Std.U16 256#usize)) (t : Std.Usize) :
  Result (Option steer.Pick)
  := do
  let o ← steer.steer_with_image table mu cells t
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (p, _) := val
    ok (some p)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      steer.Pick residual

/-- [glaze::steer::{glaze::steer::Table}::new]:
    Source: 'glaze/core/src/steer.rs' -/
def _root_.glaze.steer.Table.new
  (p : fips.Public) (hidden : Std.I64) (cell : Std.I64) :
  Result steer.Table
  := do
  steer.Table.build p hidden cell none

end glaze
