-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::capped::spectrum::ROOTS]
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.capped.spectrum.ROOTS : Std.Usize := 128#usize

/-- [rime_earned::capped::spectrum::QUARTER]
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.capped.spectrum.QUARTER : Array Std.I32 129#usize :=
  Array.make 129#usize [
    16777216#i32, 16775953#i32, 16772163#i32, 16765847#i32, 16757007#i32,
    16745643#i32, 16731757#i32, 16715352#i32, 16696429#i32, 16674992#i32,
    16651044#i32, 16624588#i32, 16595628#i32, 16564169#i32, 16530216#i32,
    16493773#i32, 16454846#i32, 16413442#i32, 16369565#i32, 16323224#i32,
    16274424#i32, 16223173#i32, 16169479#i32, 16113350#i32, 16054795#i32,
    15993821#i32, 15930439#i32, 15864658#i32, 15796488#i32, 15725939#i32,
    15653022#i32, 15577747#i32, 15500126#i32, 15420172#i32, 15337895#i32,
    15253308#i32, 15166424#i32, 15077256#i32, 14985817#i32, 14892122#i32,
    14796184#i32, 14698017#i32, 14597637#i32, 14495059#i32, 14390298#i32,
    14283370#i32, 14174291#i32, 14063077#i32, 13949745#i32, 13834313#i32,
    13716797#i32, 13597215#i32, 13475586#i32, 13351928#i32, 13226258#i32,
    13098597#i32, 12968963#i32, 12837376#i32, 12703856#i32, 12568423#i32,
    12431097#i32, 12291899#i32, 12150850#i32, 12007971#i32, 11863283#i32,
    11716809#i32, 11568571#i32, 11418590#i32, 11266890#i32, 11113493#i32,
    10958422#i32, 10801701#i32, 10643353#i32, 10483403#i32, 10321873#i32,
    10158790#i32, 9994176#i32, 9828057#i32, 9660458#i32, 9491405#i32,
    9320922#i32, 9149035#i32, 8975771#i32, 8801154#i32, 8625213#i32,
    8447972#i32, 8269459#i32, 8089701#i32, 7908725#i32, 7726557#i32,
    7543226#i32, 7358759#i32, 7173184#i32, 6986529#i32, 6798821#i32,
    6610090#i32, 6420363#i32, 6229669#i32, 6038037#i32, 5845495#i32,
    5652074#i32, 5457801#i32, 5262706#i32, 5066819#i32, 4870169#i32,
    4672785#i32, 4474698#i32, 4275936#i32, 4076531#i32, 3876512#i32,
    3675909#i32, 3474752#i32, 3273072#i32, 3070900#i32, 2868265#i32,
    2665197#i32, 2461729#i32, 2257890#i32, 2053710#i32, 1849222#i32,
    1644455#i32, 1439440#i32, 1234209#i32, 1028791#i32, 823219#i32, 617523#i32,
    411733#i32, 205882#i32, 0#i32
    ]

/-- [rime_earned::capped::spectrum::cosine]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.cosine (i : Std.Usize) : Result Std.I32 := do
  if i <= 128#usize
  then Array.index_usize capped.spectrum.QUARTER i
  else
    if i <= 256#usize
    then
      let i1 ← 256#usize - i
      let i2 ← Array.index_usize capped.spectrum.QUARTER i1
      -. i2
    else
      if i <= 384#usize
      then
        let i1 ← i - 256#usize
        let i2 ← Array.index_usize capped.spectrum.QUARTER i1
        -. i2
      else let i1 ← 512#usize - i
           Array.index_usize capped.spectrum.QUARTER i1

/-- [rime_earned::capped::spectrum::power_row]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.power_row_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i1 ← 2#usize * t
    let i2 ← i1 + 1#usize
    let i3 ← i * i2
    let i4 ← i3 % 512#usize
    let i5 ← capped.spectrum.cosine i4
    let out1 ← Array.update out t i5
    let i6 ← 2#usize * t
    let i7 ← i6 + 1#usize
    let i8 ← i * i7
    let i9 ← i8 + 384#usize
    let i10 ← i9 % 512#usize
    let i11 ← capped.spectrum.cosine i10
    let i12 ← 64#usize + t
    let a ← Array.update out1 i12 i11
    ok (cont (iter1, a))

/-- [rime_earned::capped::spectrum::power_row]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.power_row_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : Array Std.I32 128#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, out1) => capped.spectrum.power_row_loop.body i iter1 out1)
    (iter, out)

/-- [rime_earned::capped::spectrum::power_row]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.power_row
  (i : Std.Usize) : Result (Array Std.I32 128#usize) := do
  let out := Array.repeat 128#usize 0#i32
  capped.spectrum.power_row_loop { start := 0#usize, «end» := 64#usize } i out

/-- [rime_earned::capped::spectrum::kernel_row]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.kernel_row_loop.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let i ← 2#usize * t
    let i1 ← i + 1#usize
    let i2 ← j * i1
    let i3 ← i2 % 512#usize
    let i4 ← capped.spectrum.cosine i3
    let a ← Array.update out t i4
    ok (cont (iter1, a))

/-- [rime_earned::capped::spectrum::kernel_row]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.kernel_row_loop
  (iter : core.ops.range.Range Std.Usize) (j : Std.Usize)
  (out : Array Std.I32 128#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, out1) => capped.spectrum.kernel_row_loop.body j iter1 out1)
    (iter, out)

/-- [rime_earned::capped::spectrum::kernel_row]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.kernel_row
  (j : Std.Usize) : Result (Array Std.I32 128#usize) := do
  let out := Array.repeat 128#usize 0#i32
  capped.spectrum.kernel_row_loop
    { start := 0#usize, «end» := capped.spectrum.ROOTS } j out

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Tables}::new]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Tables.new_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (powers : alloc.vec.Vec (Array Std.I32 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 128#usize))) (alloc.vec.Vec (Array Std.I32 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done powers)
  | some i =>
    let a ← capped.spectrum.power_row i
    let powers1 ← alloc.vec.Vec.push powers a
    ok (cont (iter1, powers1))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Tables}::new]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Tables.new_loop0
  (iter : core.ops.range.Range Std.Usize)
  (powers : alloc.vec.Vec (Array Std.I32 128#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 128#usize))
  := do
  loop
    (fun (iter1, powers1) => capped.spectrum.Tables.new_loop0.body iter1
      powers1)
    (iter, powers)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Tables}::new]: loop body 1:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Tables.new_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (kernel : alloc.vec.Vec (Array Std.I32 128#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 128#usize))) (alloc.vec.Vec (Array Std.I32 128#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kernel)
  | some j =>
    let a ← capped.spectrum.kernel_row j
    let kernel1 ← alloc.vec.Vec.push kernel a
    ok (cont (iter1, kernel1))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Tables}::new]: loop 1:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Tables.new_loop1
  (iter : core.ops.range.Range Std.Usize)
  (kernel : alloc.vec.Vec (Array Std.I32 128#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 128#usize))
  := do
  loop
    (fun (iter1, kernel1) => capped.spectrum.Tables.new_loop1.body iter1
      kernel1)
    (iter, kernel)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Tables}::new]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.Tables.new : Result capped.spectrum.Tables := do
  let powers := alloc.vec.Vec.with_capacity (Array Std.I32 128#usize) 256#usize
  let kernel :=
    alloc.vec.Vec.with_capacity (Array Std.I32 128#usize) capped.spectrum.ROOTS
  let powers1 ←
    capped.spectrum.Tables.new_loop0 { start := 0#usize, «end» := 256#usize }
      powers
  let kernel1 ←
    capped.spectrum.Tables.new_loop1
      { start := 0#usize, «end» := capped.spectrum.ROOTS } kernel
  ok { powers := powers1, kernel := kernel1 }

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::of_signs]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Sparse.of_signs_loop.body
  (c : Array Std.I16 256#usize) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × (Array
    Std.U8 64#usize) × (Array Std.I16 512#usize)) (Std.Usize × (Array Std.U8
    64#usize) × (Array Std.I16 512#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, a, a1))
  | some i1 =>
    let i2 ← Array.index_usize c i1
    let i3 ← 255#usize - i1
    let a2 ← Array.update a1 i3 i2
    let i4 ← Array.index_usize c i1
    let i5 ← lift (core.num.I16.wrapping_sub 0#i16 i4)
    let i6 ← 511#usize - i1
    let a3 ← Array.update a2 i6 i5
    let i7 ← i % 64#usize
    let i8 ← lift (UScalar.cast .U8 i1)
    let a4 ← Array.update a i7 i8
    let i9 ← Array.index_usize c i1
    let b ← if i9 != 0#i16
            then ok (i < 63#usize)
            else ok false
    let i10 ← lift (core.convert.num.FromUsizeBool.from b)
    let i11 ← i + i10
    ok (cont (iter1, i11, a4, a3))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::of_signs]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Sparse.of_signs_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.I16 256#usize)
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize) :
  Result (Std.Usize × (Array Std.U8 64#usize) × (Array Std.I16 512#usize))
  := do
  loop
    (fun (iter1, i1, a2, a3) => capped.spectrum.Sparse.of_signs_loop.body c
      iter1 i1 a2 a3)
    (iter, i, a, a1)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::of_signs]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.Sparse.of_signs
  (c : Array Std.I16 256#usize) : Result capped.spectrum.Sparse := do
  let a := Array.repeat 64#usize 0#u8
  let a1 := Array.repeat 512#usize 0#i16
  let (i, a2, a3) ←
    capped.spectrum.Sparse.of_signs_loop
      { start := 0#usize, «end» := 256#usize } c 0#usize a a1
  ok { len := i, «at» := a2, back := a3 }

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::of]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Sparse.of_loop.body
  (c : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (signs : Array Std.I16 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    256#usize)) (Array Std.I16 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signs)
  | some i =>
    let i1 ← Array.index_usize c i
    let i2 ← lift (core.convert.num.FromI16Bool.from (i1 = 1#u32))
    let i3 ← Array.index_usize c i
    let i4 ← mldsa.ring.Q - 1#u32
    let i5 ← lift (core.convert.num.FromI16Bool.from (i3 = i4))
    let i6 ← i2 - i5
    let a ← Array.update signs i i6
    ok (cont (iter1, a))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::of]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Sparse.of_loop
  (iter : core.ops.range.Range Std.Usize) (c : Array Std.U32 256#usize)
  (signs : Array Std.I16 256#usize) :
  Result (Array Std.I16 256#usize)
  := do
  loop
    (fun (iter1, signs1) => capped.spectrum.Sparse.of_loop.body c iter1 signs1)
    (iter, signs)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::of]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.Sparse.of
  (c : Array Std.U32 256#usize) : Result capped.spectrum.Sparse := do
  let signs := Array.repeat 256#usize 0#i16
  let signs1 ←
    capped.spectrum.Sparse.of_loop { start := 0#usize, «end» := 256#usize } c
      signs
  capped.spectrum.Sparse.of_signs signs1

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::sign]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.Sparse.sign
  (self : capped.spectrum.Sparse) (a : Std.Usize) : Result Std.I16 := do
  let i ← Array.index_usize self.at a
  let i1 ← lift (core.convert.num.FromUsizeU8.from i)
  let i2 ← 255#usize - i1
  Array.index_usize self.back i2

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::row]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.Sparse.row
  (self : capped.spectrum.Sparse) (i : Std.U8) : Result (Slice Std.I16) := do
  let i1 ← lift (core.convert.num.FromUsizeU8.from i)
  let «from» ← 255#usize - i1
  let i2 ← «from» + 256#usize
  core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice Std.I16)) self.back
    { start := «from», «end» := i2 }

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::auto]: loop body 1:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Sparse.auto_loop0_loop0.body
  (sign : Std.I16) (window : Slice Std.I16)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← Slice.index_usize window j
    let i2 ← lift (core.num.I16.wrapping_mul i1 sign)
    let i3 ← lift (core.num.I16.wrapping_add i i2)
    let a ← Array.update sum j i3
    ok (cont (iter1, a))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::auto]: loop 1:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Sparse.auto_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I16 128#usize)
  (sign : Std.I16) (window : Slice Std.I16) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, sum1) => capped.spectrum.Sparse.auto_loop0_loop0.body sign
      window iter1 sum1)
    (iter, sum)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::auto]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Sparse.auto_loop0.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I16 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I16
    128#usize)) (Array Std.I16 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some a2 =>
    let i1 ← Array.index_usize a a2
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    let «from» ← 255#usize - i2
    let sign ←
      capped.spectrum.Sparse.sign { len := i, «at» := a, back := a1 } a2
    let i3 ← «from» + capped.spectrum.ROOTS
    let window ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.I16)) a1
        { start := «from», «end» := i3 }
    let sum1 ←
      capped.spectrum.Sparse.auto_loop0_loop0
        { start := 0#usize, «end» := capped.spectrum.ROOTS } sum sign window
    ok (cont (iter1, sum1))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::auto]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Sparse.auto_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize)
  (sum : Array Std.I16 128#usize) :
  Result (Array Std.I16 128#usize)
  := do
  loop
    (fun (iter1, sum1) => capped.spectrum.Sparse.auto_loop0.body i a a1 iter1
      sum1)
    (iter, sum)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::auto]: loop body 2:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Sparse.auto_loop1.body
  (sum : Array Std.I16 128#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize sum j
    let i1 ← lift (core.convert.num.FromI32I16.from i)
    let a ← Array.update out j i1
    ok (cont (iter1, a))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::auto]: loop 2:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Sparse.auto_loop1
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I16 128#usize)
  (out : Array Std.I32 128#usize) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, out1) => capped.spectrum.Sparse.auto_loop1.body sum iter1
      out1)
    (iter, out)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::auto]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.Sparse.auto
  (self : capped.spectrum.Sparse) : Result (Array Std.I32 128#usize) := do
  let sum := Array.repeat 128#usize 0#i16
  let sum1 ←
    capped.spectrum.Sparse.auto_loop0 { start := 0#usize, «end» := self.len }
      self.len self.at self.back sum
  let out := Array.repeat 128#usize 0#i32
  capped.spectrum.Sparse.auto_loop1
    { start := 0#usize, «end» := capped.spectrum.ROOTS } sum1 out

/-- [rime_earned::capped::spectrum::square]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.square (re : Std.I32) (im : Std.I32) : Result Std.U32 := do
  let i ← core.num.I32.unsigned_abs re
  let i1 ← lift (core.convert.num.FromU64U32.from i)
  let a ← i1 + 49#u64
  let i2 ← core.num.I32.unsigned_abs im
  let i3 ← lift (core.convert.num.FromU64U32.from i2)
  let b ← i3 + 49#u64
  let i4 ← lift (core.num.U64.wrapping_mul a a)
  let i5 ← lift (core.num.U64.wrapping_mul b b)
  let i6 ← lift (core.num.U64.wrapping_add i4 i5)
  let i7 ← i6 >>> 40#i32
  let i8 ← lift (UScalar.cast .U32 i7)
  i8 + 1#u32

/-- [rime_earned::capped::spectrum::add_signed]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.add_signed_loop.body
  (x : Array Std.I32 128#usize) (mask : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    128#usize)) (Array Std.I32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some t =>
    let i ← Array.index_usize sum t
    let i1 ← Array.index_usize x t
    let i2 ← lift (i1 ^^^ mask)
    let i3 ← lift (core.num.I32.wrapping_sub i2 mask)
    let i4 ← lift (core.num.I32.wrapping_add i i3)
    let a ← Array.update sum t i4
    ok (cont (iter1, a))

/-- [rime_earned::capped::spectrum::add_signed]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.add_signed_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.I32 128#usize)
  (x : Array Std.I32 128#usize) (mask : Std.I32) :
  Result (Array Std.I32 128#usize)
  := do
  loop
    (fun (iter1, sum1) => capped.spectrum.add_signed_loop.body x mask iter1
      sum1)
    (iter, sum)

/-- [rime_earned::capped::spectrum::add_signed]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[reducible]
def _root_.rime_earned.capped.spectrum.add_signed
  (sum : Array Std.I32 128#usize) (x : Array Std.I32 128#usize)
  (mask : Std.I32) :
  Result (Array Std.I32 128#usize)
  := do
  capped.spectrum.add_signed_loop
    { start := 0#usize, «end» := capped.spectrum.ROOTS } sum x mask

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::spectrum]: loop body 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Sparse.spectrum_loop0.body
  (i : Std.Usize) (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize)
  (tables : capped.spectrum.Tables) (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I32 128#usize) 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.I32
    128#usize) 2#usize)) (Array (Array Std.I32 128#usize) 2#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a2 =>
    let i1 ← Array.index_usize a a2
    let «at» ← lift (core.convert.num.FromUsizeU8.from i1)
    let i2 ← «at» % 2#usize
    let (a3, index_mut_back) ← Array.index_mut_usize sums i2
    let a4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        128#usize)) tables.powers «at»
    let i3 ← capped.spectrum.Sparse.sign { len := i, «at» := a, back := a1 } a2
    let i4 ← lift (core.convert.num.FromI32I16.from i3)
    let i5 ← i4 >>> 1#i32
    let a5 ← capped.spectrum.add_signed a3 a4 i5
    let a6 := index_mut_back a5
    ok (cont (iter1, a6))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::spectrum]: loop 0:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Sparse.spectrum_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (a : Array Std.U8 64#usize) (a1 : Array Std.I16 512#usize)
  (tables : capped.spectrum.Tables)
  (sums : Array (Array Std.I32 128#usize) 2#usize) :
  Result (Array (Array Std.I32 128#usize) 2#usize)
  := do
  loop
    (fun (iter1, sums1) => capped.spectrum.Sparse.spectrum_loop0.body i a a1
      tables iter1 sums1)
    (iter, sums)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::spectrum]: loop body 1:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop_body]
def _root_.rime_earned.capped.spectrum.Sparse.spectrum_loop1.body
  (sums : Array (Array Std.I32 128#usize) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 128#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    128#usize)) (Array Std.U32 128#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some t =>
    let even ← Array.index_usize sums 0#usize
    let odd ← Array.index_usize sums 1#usize
    let i ← Array.index_usize even t
    let i1 ← Array.index_usize odd t
    let i2 ← lift (core.num.I32.wrapping_add i i1)
    let i3 ← 64#usize + t
    let i4 ← Array.index_usize even i3
    let i5 ← 64#usize + t
    let i6 ← Array.index_usize odd i5
    let i7 ← lift (core.num.I32.wrapping_add i4 i6)
    let i8 ← capped.spectrum.square i2 i7
    let out1 ← Array.update out t i8
    let i9 ← Array.index_usize even t
    let i10 ← Array.index_usize odd t
    let i11 ← lift (core.num.I32.wrapping_sub i9 i10)
    let i12 ← 64#usize + t
    let i13 ← Array.index_usize even i12
    let i14 ← 64#usize + t
    let i15 ← Array.index_usize odd i14
    let i16 ← lift (core.num.I32.wrapping_sub i13 i15)
    let i17 ← capped.spectrum.square i11 i16
    let i18 ← 127#usize - t
    let a ← Array.update out1 i18 i17
    ok (cont (iter1, a))

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::spectrum]: loop 1:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
@[rust_loop]
def _root_.rime_earned.capped.spectrum.Sparse.spectrum_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : Array (Array Std.I32 128#usize) 2#usize)
  (out : Array Std.U32 128#usize) :
  Result (Array Std.U32 128#usize)
  := do
  loop
    (fun (iter1, out1) => capped.spectrum.Sparse.spectrum_loop1.body sums iter1
      out1)
    (iter, out)

/-- [rime_earned::capped::spectrum::{rime_earned::capped::spectrum::Sparse}::spectrum]:
    Source: 'rime-earned/src/capped/spectrum.rs' -/
def _root_.rime_earned.capped.spectrum.Sparse.spectrum
  (self : capped.spectrum.Sparse) (tables : capped.spectrum.Tables) :
  Result (Array Std.U32 128#usize)
  := do
  let a := Array.repeat 128#usize 0#i32
  let sums := Array.repeat 2#usize a
  let sums1 ←
    capped.spectrum.Sparse.spectrum_loop0
      { start := 0#usize, «end» := self.len } self.len self.at self.back tables
      sums
  let out := Array.repeat 128#usize 0#u32
  capped.spectrum.Sparse.spectrum_loop1 { start := 0#usize, «end» := 64#usize }
    sums1 out

end rime_earned
