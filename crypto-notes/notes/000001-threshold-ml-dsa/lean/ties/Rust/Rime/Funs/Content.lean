-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Group
import Rust.Rime.Funs.Narrow
import Rust.Rime.Funs.Pack
import Rust.Rime.Funs.Params
import Rust.Rime.Funs.Sets
import Rust.Rime.Funs.Steer
import Rust.Rime.Funs.Wipe
import Rust.Rime.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::content::modulo]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.modulo_loop.body
  (modulus : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (v : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize v i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (IScalar.hcast .U32 i2)
    let i4 ← i3 % modulus
    let i5 ← p / 256#usize
    let i6 ← p % 256#usize
    let (a1, index_mut_back) ← Slice.index_mut_usize v i5
    let i7 ← lift (UScalar.hcast .I32 i4)
    let a2 ← Array.update a1 i6 i7
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime::content::modulo]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.modulo_loop
  (iter : core.ops.range.Range Std.Usize) (modulus : Std.U32)
  (v : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, v1) => content.modulo_loop.body modulus iter1 v1)
    (iter, v)

/-- [rime::content::modulo]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.modulo
  (modulus : Std.U32) (v : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len v
  let i1 ← 256#usize * i
  content.modulo_loop { start := 0#usize, «end» := i1 } modulus v

/-- [rime::content::put_sum]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.put_sum_loop.body
  (all : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (count : Std.Usize)
  (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (sum : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some m =>
    let v ← Slice.index_usize all m
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := «at» }
    let v1 ← pack.take s bits count
    let s1 := alloc.vec.Vec.deref v1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let s3 ← arith.add_times 1#i32 s1 s2
    let sum1 := deref_mut_back s3
    ok (cont (iter1, sum1))

/-- [rime::content::put_sum]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.put_sum_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice (alloc.vec.Vec Std.U8))
  («at» : Std.Usize) (count : Std.Usize) (bits : Std.U32)
  (sum : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1) => content.put_sum_loop.body all «at» count bits iter1
      sum1)
    (iter, sum)

/-- [rime::content::put_sum]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.put_sum
  (all : Slice (alloc.vec.Vec Std.U8)) («at» : Std.Usize) (count : Std.Usize)
  (bits : Std.U32) (modulus : Std.U32) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let sum ← arith.zeros count
  let i := Slice.len all
  let sum1 ←
    content.put_sum_loop { start := 0#usize, «end» := i } all «at» count bits
      sum
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum1)
  let s1 ← content.modulo modulus s
  let sum2 := deref_mut_back s1
  let s2 := alloc.vec.Vec.deref sum2
  pack.put out s2 bits

/-- [rime::content::highs_len]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.highs_len (row : params.Row) : Result Std.Usize := do
  let i ← 320#usize * row.level.k
  i * row.attempts

/-- [rime::content::total_len]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.total_len (row : params.Row) : Result Std.Usize := do
  let i ← content.highs_len row
  let i1 ← 576#usize * row.level.k
  let i2 := alloc.vec.Vec.len row.bases
  let i3 ← i1 * i2
  i + i3

/-- [rime::content::total]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.total
  (row : params.Row) (all : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← content.total_len row
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← row.level.k * row.attempts
  let out1 ← content.put_sum all 0#usize i1 10#u32 1023#u32 out
  let i2 ← content.highs_len row
  let i3 := alloc.vec.Vec.len row.bases
  let i4 ← row.level.k * i3
  content.put_sum all i2 i4 18#u32 261888#u32 out1

/-- [rime::content::batch_digest]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.batch_digest
  (g : group.Group) (s : Std.U16) (listed : Slice Std.U8) (last : Slice Std.U8)
  :
  Result (Array Std.U8 64#usize)
  := do
  let s1 ←
    lift (Array.to_slice
      (Array.make 5#usize [ 98#u8, 97#u8, 116#u8, 99#u8, 104#u8 ]))
  let f ← frame.h g.row s1
  let s2 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s2
  let f2 ← frame.Framed.word f1 s
  let f3 ← frame.Framed.part f2 listed
  let f4 ← frame.Framed.part f3 last
  frame.Framed.public 64#usize f4

/-- [rime::content::opened]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.opened
  (g : group.Group) (j : Std.U16) (sd : Slice Std.U8) :
  Result (wipe.Wiped (Array Std.U8 128#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 99#u8, 111#u8, 109#u8, 109#u8, 105#u8, 116#u8 ]))
  let f ← frame.h g.row s
  let s1 ← lift (Array.to_slice g.gid)
  let f1 ← frame.Framed.part f s1
  let f2 ← frame.Framed.word f1 j
  let f3 ← frame.Framed.part f2 sd
  frame.Framed.secret 128#usize f3

/-- [rime::content::opened_batch]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.opened_batch_loop.body
  (g : group.Group) (listed : Slice Std.U8) (sds : Slice Std.U8)
  (signers : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (pads : alloc.vec.Vec Std.U8) (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U16) ((alloc.vec.Vec Std.U8) × Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pads, failed))
  | some m =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m
    let i1 ← 48#usize * m
    let i2 ← 48#usize * m
    let i3 ← i2 + 48#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) sds { start := i1, «end» := i3 }
    let o1 ← content.opened g i s
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16)
        signers m
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) o1
        { «end» := 64#usize }
    let i5 ← 64#usize * m
    let i6 ← 64#usize * m
    let i7 ← i6 + 64#usize
    let s2 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) listed { start := i5, «end» := i7 }
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s1 s2
    let failed1 ← sets.first failed i4 b
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) o1
        { start := 64#usize }
    let pads1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 pads s3
    ok (cont (iter1, pads1, failed1))

/-- [rime::content::opened_batch]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.opened_batch_loop
  (iter : core.ops.range.Range Std.Usize) (g : group.Group)
  (listed : Slice Std.U8) (sds : Slice Std.U8)
  (signers : alloc.vec.Vec Std.U16) (pads : alloc.vec.Vec Std.U8)
  (failed : Std.U16) :
  Result ((alloc.vec.Vec Std.U8) × Std.U16)
  := do
  loop
    (fun (iter1, pads1, failed1) => content.opened_batch_loop.body g listed sds
      signers iter1 pads1 failed1)
    (iter, pads, failed)

/-- [rime::content::opened_batch]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.opened_batch
  (g : group.Group) (s : Std.U16) (listed : Slice Std.U8) (sds : Slice Std.U8)
  :
  Result ((Array Std.U8 64#usize) × Std.U16)
  := do
  let signers ← sets.members s
  let i := alloc.vec.Vec.len signers
  let (pads, failed) ←
    content.opened_batch_loop { start := 0#usize, «end» := i } g listed sds
      signers (alloc.vec.Vec.new Std.U8) 0#u16
  let s1 := alloc.vec.Vec.deref pads
  let a ← content.batch_digest g s listed s1
  ok (a, failed)

/-- [rime::content::top]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.top_loop.body
  (bases : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (least : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done least)
  | some a =>
    let i ← Slice.index_usize bases a
    let i1 ← lift (UScalar.cast .U32 i)
    let i2 ← 256#u32 / i1
    let i3 ← Slice.index_usize bases a
    let i4 ← lift (UScalar.cast .U32 i3)
    let whole ← i2 * i4
    if whole < least
    then ok (cont (iter1, whole))
    else ok (cont (iter1, least))

/-- [rime::content::top]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.top_loop
  (iter : core.ops.range.Range Std.Usize) (bases : Slice Std.U8)
  (least : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, least1) => content.top_loop.body bases iter1 least1)
    (iter, least)

/-- [rime::content::top]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.top (bases : Slice Std.U8) : Result Std.U32 := do
  let i := Slice.len bases
  content.top_loop { start := 0#usize, «end» := i } bases 256#u32

/-- [rime::content::add_kept]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.add_kept_loop.body
  (bases : Slice Std.U8) (b : Slice Std.U8) (top : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (d : Slice (Array Std.I16 256#usize))
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I16
    256#usize)) × Std.Usize) (Slice (Array Std.I16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some x =>
    let i ← Slice.index_usize b x
    let i1 ← lift (UScalar.cast .U32 i)
    if i1 < top
    then
      let i2 := Slice.len bases
      let i3 ← 256#usize * i2
      if «at» < i3
      then
        let i4 ← Slice.index_usize b x
        let i5 ← «at» / 256#usize
        let i6 ← Slice.index_usize bases i5
        let i7 ← i4 % i6
        let i8 ← lift (UScalar.hcast .I16 i7)
        let i9 ← «at» / 256#usize
        let i10 ← «at» % 256#usize
        let a ← Slice.index_usize d i9
        let i11 ← Array.index_usize a i10
        let i12 ← i11 + i8
        let (a1, index_mut_back) ← Slice.index_mut_usize d i9
        let a2 ← Array.update a1 i10 i12
        let at1 ← «at» + 1#usize
        let s := index_mut_back a2
        ok (cont (iter1, s, at1))
      else ok (cont (iter1, d, «at»))
    else ok (cont (iter1, d, «at»))

/-- [rime::content::add_kept]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.add_kept_loop
  (iter : core.ops.range.Range Std.Usize) (bases : Slice Std.U8)
  (b : Slice Std.U8) (d : Slice (Array Std.I16 256#usize)) (top : Std.U32)
  («at» : Std.Usize) :
  Result (Slice (Array Std.I16 256#usize))
  := do
  loop
    (fun (iter1, d1, at1) => content.add_kept_loop.body bases b top iter1 d1
      at1)
    (iter, d, «at»)

/-- [rime::content::add_kept]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.add_kept
  (bases : Slice Std.U8) (b : Slice Std.U8)
  (d : Slice (Array Std.I16 256#usize)) :
  Result (Slice (Array Std.I16 256#usize))
  := do
  let top ← content.top bases
  let i := Slice.len b
  content.add_kept_loop { start := 0#usize, «end» := i } bases b d top 0#usize

/-- [rime::content::put_least]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.put_least_loop.body
  (bases : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 256#usize))) (alloc.vec.Vec (Array Std.I16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← Slice.index_usize bases a
    let i1 ← i / 2#u8
    let i2 ← lift (UScalar.hcast .I16 i1)
    let i3 ← -. i2
    let a1 := Array.repeat 256#usize i3
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [rime::content::put_least]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.put_least_loop
  (iter : core.ops.range.Range Std.Usize) (bases : Slice Std.U8)
  (out : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I16 256#usize))
  := do
  loop
    (fun (iter1, out1) => content.put_least_loop.body bases iter1 out1)
    (iter, out)

/-- [rime::content::put_least]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.put_least
  (bases : Slice Std.U8) (out : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I16 256#usize))
  := do
  let i := Slice.len bases
  content.put_least_loop { start := 0#usize, «end» := i } bases out

/-- [rime::content::stream]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.stream
  (row : params.Row) (dg : Array Std.U8 64#usize) (key : Slice Std.U8)
  (kind : Std.U8) (k : Std.Usize) :
  Result frame.Framed
  := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let tail ← pack.join key s
  let i ← lift (UScalar.cast .U16 k)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let tail1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 tail s1
  let s2 ←
    lift (Array.to_slice
      (Array.make 7#usize [
        99#u8, 111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8
        ]))
  let f ← frame.h row s2
  let s3 ← lift (Array.to_slice dg)
  let f1 ← frame.Framed.part f s3
  let s4 := alloc.vec.Vec.deref tail1
  frame.Framed.part f1 s4

/-- [rime::content::digits]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.digits_loop.body
  (s : params.Suite) (b : Bool) (b1 : Bool) (l : params.Level) (i : Std.U16)
  (i1 : Std.U16) (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64)
  (i4 : Std.I64) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize)
  (dg : Array Std.U8 64#usize) (key : Slice Std.U8) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I16 256#usize))) (alloc.vec.Vec (Array Std.I16 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← content.put_least s1 out
    let s2 := alloc.vec.Vec.deref v1
    let f ←
      content.stream
        {
          suite := s,
          bound := b,
          wanted := b1,
          level := l,
          t := i,
          n := i1,
          piece := a,
          attempts := i2,
          hidden := i3,
          tilt := i4,
          off := i5,
          filter := i6,
          d := i7,
          places := v,
          estimate := a1,
          wide := a2,
          bases := v1,
          modes := a3,
          shape := a4
        } dg key 1#u8 k
    let i8 ← 280#usize * m
    let w ← frame.Framed.stream f i8
    let s3 := alloc.vec.Vec.deref w
    let i9 ← m * k
    let (s4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
        (Array Std.I16 256#usize)) out1 { start := i9 }
    let s5 ← content.add_kept s2 s3 s4
    let out2 := index_mut_back s5
    ok (cont (iter1, out2))

/-- [rime::content::digits]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.digits_loop
  (iter : core.ops.range.Range Std.Usize) (s : params.Suite) (b : Bool)
  (b1 : Bool) (l : params.Level) (i : Std.U16) (i1 : Std.U16)
  (a : Array Std.U64 2#usize) (i2 : Std.Usize) (i3 : Std.U64) (i4 : Std.I64)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U64) (v : alloc.vec.Vec params.Place)
  (a1 : Array Std.I64 7#usize) (a2 : Array Std.U64 4#usize)
  (v1 : alloc.vec.Vec Std.U8) (a3 : Array Std.Usize 2#usize)
  (a4 : Array Std.I64 5#usize) (dg : Array Std.U8 64#usize)
  (key : Slice Std.U8) (m : Std.Usize)
  (out : alloc.vec.Vec (Array Std.I16 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I16 256#usize))
  := do
  loop
    (fun (iter1, out1) => content.digits_loop.body s b b1 l i i1 a i2 i3 i4 i5
      i6 i7 v a1 a2 v1 a3 a4 dg key m iter1 out1)
    (iter, out)

/-- [rime::content::digits]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.digits
  (row : params.Row) (dg : Array Std.U8 64#usize) (key : Slice Std.U8) :
  Result (alloc.vec.Vec (Array Std.I16 256#usize))
  := do
  let m := alloc.vec.Vec.len row.bases
  content.digits_loop { start := 0#usize, «end» := row.attempts } row.suite
    row.bound row.wanted row.level row.t row.n row.piece row.attempts
    row.hidden row.tilt row.off row.filter row.d row.places row.estimate
    row.wide row.bases row.modes row.shape dg key m (alloc.vec.Vec.new (Array
    Std.I16 256#usize))

/-- [rime::content::content]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.content
  (row : params.Row) (dg : Array Std.U8 64#usize) (key : Slice Std.U8)
  (bits : Std.U32) (stamp : alloc.vec.Vec Std.U8) (mu : Array Std.U8 64#usize)
  :
  Result content.Content
  := do
  let f ← content.stream row dg key 0#u8 0#usize
  let ssid ← frame.Framed.public 64#usize f
  let i ← Array.index_usize ssid 0#usize
  let i1 ← Array.index_usize ssid 1#usize
  let i2 ← Array.index_usize ssid 2#usize
  let i3 ← Array.index_usize ssid 3#usize
  let i4 ←
    lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i1, i2, i3 ]))
  let i5 ← 1#u32 <<< bits
  let i6 ← i5 - 1#u32
  let i7 ← lift (i4 &&& i6)
  let (low, digits) ←
    if i7 = 0#u32
    then do
         let digits1 ← content.digits row dg key
         ok (true, digits1)
    else ok (false, alloc.vec.Vec.new (Array Std.I16 256#usize))
  let passes : Bool ←
    if low
    then
      let i8 := alloc.vec.Vec.len row.bases
      let s := alloc.vec.Vec.deref digits
      narrow.narrow row.attempts i8 row.tilt s
    else ok false
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 key
  ok { dg, key := v, stamp, mu, ssid, digits, passes }

/-- [rime::content::plain]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.plain
  (g : group.Group) (dg : Array Std.U8 64#usize) (salt : Slice Std.U8)
  (mu : Array Std.U8 64#usize) :
  Result content.Content
  := do
  content.content g.row dg salt 17#u32 (alloc.vec.Vec.new Std.U8) mu

/-- [rime::content::stamped]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.stamped
  (g : group.Group) (dg : Array Std.U8 64#usize) (ctr : Std.U16)
  (ctx : Slice Std.U8) (msg : Slice Std.U8) :
  Result content.Content
  := do
  let s ← lift (Array.to_slice dg)
  let a ← lift (core.num.U16.to_le_bytes ctr)
  let s1 ← lift (Array.to_slice a)
  let stamp ← pack.join s s1
  let s2 := alloc.vec.Vec.deref stamp
  let v ← pack.join s2 ctx
  let s3 := alloc.vec.Vec.deref v
  let mu ← group.Group.mu g s3 msg
  let s4 ← lift (Array.to_slice mu)
  content.content g.row dg s4 8#u32 stamp mu

/-- [rime::content::STAMP]
    Source: 'rime/src/content.rs' -/
@[global_simps, irreducible] def _root_.rime.content.STAMP : Std.Usize := 66#usize

/-- [rime::content::CONTEXT]
    Source: 'rime/src/content.rs' -/
@[global_simps, irreducible]
def _root_.rime.content.CONTEXT : Result Std.Usize := 255#usize - content.STAMP

/-- [rime::content::lift]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.lift_loop.body
  (unit : Std.I32) (half : Std.I32) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) v i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let i3 ← i2 * unit
    let i4 ← i3 + half
    let i5 ← fips.freeze i4
    let i6 ← p / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) v i6
    let i7 ← p % 256#usize
    let a2 ← Array.update a1 i7 i5
    let v1 := index_mut_back a2
    ok (cont (iter1, v1))

/-- [rime::content::lift]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.lift_loop
  (iter : core.ops.range.Range Std.Usize) (unit : Std.I32) (half : Std.I32)
  (v : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, v1) => content.lift_loop.body unit half iter1 v1)
    (iter, v)

/-- [rime::content::lift]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.lift
  (b : Slice Std.U8) (bits : Std.U32) (count : Std.Usize) (unit : Std.I32)
  (half : Std.I32) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let v ← pack.take b bits count
  let i ← 256#usize * count
  content.lift_loop { start := 0#usize, «end» := i } unit half v

/-- [rime::content::add_products]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.add_products_loop.body
  (d : Array Std.I32 256#usize) (column : Slice (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I64
    256#usize))) (Slice (Array Std.I64 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some l =>
    let a ← Slice.index_usize column l
    let (a1, index_mut_back) ← Slice.index_mut_usize sums l
    let a2 ← fips.add_product d a a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime::content::add_products]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.add_products_loop
  (iter : core.ops.range.Range Std.Usize) (d : Array Std.I32 256#usize)
  (column : Slice (Array Std.I32 256#usize))
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  loop
    (fun (iter1, sums1) => content.add_products_loop.body d column iter1 sums1)
    (iter, sums)

/-- [rime::content::add_products]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.add_products
  (d : Array Std.I32 256#usize) (column : Slice (Array Std.I32 256#usize))
  (sums : Slice (Array Std.I64 256#usize)) :
  Result (Slice (Array Std.I64 256#usize))
  := do
  let i := Slice.len column
  content.add_products_loop { start := 0#usize, «end» := i } d column sums

/-- [rime::content::widened]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.widened_loop.body
  (d : Array Std.I16 256#usize) (iter : core.ops.range.Range Std.Usize)
  (o : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let i1 ← Array.index_usize d i
    let i2 ← lift (IScalar.cast .I32 i1)
    let a ← Array.update o i i2
    ok (cont (iter1, a))

/-- [rime::content::widened]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.widened_loop
  (iter : core.ops.range.Range Std.Usize) (d : Array Std.I16 256#usize)
  (o : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, o1) => content.widened_loop.body d iter1 o1)
    (iter, o)

/-- [rime::content::widened]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.widened
  (d : Array Std.I16 256#usize) : Result (Array Std.I32 256#usize) := do
  let o := Array.repeat 256#usize 0#i32
  content.widened_loop { start := 0#usize, «end» := 256#usize } d o

/-- [rime::content::mix]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.mix_loop0.body
  (d : Slice (Array Std.I16 256#usize))
  (columns : Slice (Array Std.I32 256#usize)) (width : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (sums : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize)))) (wipe.Wiped (alloc.vec.Vec
    (Array Std.I64 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some a =>
    let a1 ← Slice.index_usize d a
    let a2 ← content.widened a1
    let a3 ← fips.ntt a2
    let i ← width * a
    let i1 ← a + 1#usize
    let i2 ← width * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        (Array Std.I32 256#usize)) columns { start := i, «end» := i2 }
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sums)
    let s2 ← content.add_products a3 s s1
    let v := deref_mut_back s2
    ok (cont (iter1, v))

/-- [rime::content::mix]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.mix_loop0
  (iter : core.ops.range.Range Std.Usize) (d : Slice (Array Std.I16 256#usize))
  (columns : Slice (Array Std.I32 256#usize)) (width : Std.Usize)
  (sums : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  := do
  loop
    (fun (iter1, sums1) => content.mix_loop0.body d columns width iter1 sums1)
    (iter, sums)

/-- [rime::content::mix]: loop body 1:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.mix_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (sums : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (wipe.Wiped
    (alloc.vec.Vec (Array Std.I64 256#usize))) × (wipe.Wiped (alloc.vec.Vec
    (Array Std.I32 256#usize)))) (wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I64
        256#usize)) sums l
    let a1 ← fips.settle a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) out l
    let v := index_mut_back a1
    ok (cont (iter1, sums, v))

/-- [rime::content::mix]: loop 1:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.mix_loop1
  (iter : core.ops.range.Range Std.Usize)
  (sums : wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize)))
  (out : wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  loop
    (fun (iter1, sums1, out1) => content.mix_loop1.body iter1 sums1 out1)
    (iter, sums, out)

/-- [rime::content::mix]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.mix
  (d : Slice (Array Std.I16 256#usize))
  (columns : Slice (Array Std.I32 256#usize)) (width : Std.Usize) :
  Result (wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#i64
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneI64) a
      width
  let sums ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I64.Insts.ZeroizeDefaultIsZeroes))) v
  let v1 ← arith.zeros width
  let out ←
    wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes))) v1
  let i := Slice.len d
  let sums1 ←
    content.mix_loop0 { start := 0#usize, «end» := i } d columns width sums
  content.mix_loop1 { start := 0#usize, «end» := width } sums1 out

/-- [rime::content::put_transforms]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.put_transforms_loop.body
  (v : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize v l
    let a1 ← fips.ntt a
    let out1 ← alloc.vec.Vec.push out a1
    ok (cont (iter1, out1))

/-- [rime::content::put_transforms]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.put_transforms_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, out1) => content.put_transforms_loop.body v iter1 out1)
    (iter, out)

/-- [rime::content::put_transforms]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.put_transforms
  (v : Slice (Array Std.I32 256#usize))
  (out : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let i := Slice.len v
  content.put_transforms_loop { start := 0#usize, «end» := i } v out

/-- [rime::content::word]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.word
  (b : Array Std.U8 816#usize) («at» : Std.Usize) : Result Std.Usize := do
  let i ← 2#usize * «at»
  let i1 ← 10#usize + i
  let i2 ← Array.index_usize b i1
  let i3 ← lift (UScalar.cast .Usize i2)
  let i4 ← 2#usize * «at»
  let i5 ← 11#usize + i4
  let i6 ← Array.index_usize b i5
  let i7 ← lift (UScalar.cast .Usize i6)
  let i8 ← 256#usize * i7
  let i9 ← i3 + i8
  i9 % 2048#usize

/-- [rime::content::WORDS]
    Source: 'rime/src/content.rs' -/
@[global_simps, irreducible] def _root_.rime.content.WORDS : Std.Usize := 403#usize

/-- [rime::content::scan]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.scan_loop.body
  (b : Array Std.U8 816#usize) (last : Std.Usize) (next : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  if next < content.WORDS
  then
    let i ← content.word b next
    if i > last
    then let next1 ← next + 1#usize
         ok (cont next1)
    else ok (done next)
  else ok (done next)

/-- [rime::content::scan]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.scan_loop
  (b : Array Std.U8 816#usize) (last : Std.Usize) (next : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun next1 => content.scan_loop.body b last next1)
    next

/-- [rime::content::scan]:
    Source: 'rime/src/content.rs' -/
@[reducible]
def _root_.rime.content.scan
  (b : Array Std.U8 816#usize) («at» : Std.Usize) (last : Std.Usize) :
  Result Std.Usize
  := do
  content.scan_loop b last «at»

/-- [rime::content::set_entry]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.set_entry
  (b : Array Std.U8 816#usize) (e : Std.Usize) («at» : Std.Usize)
  (y : Slice (Array Std.I32 256#usize)) :
  Result (Std.Usize × (Slice (Array Std.I32 256#usize)))
  := do
  let last ← 1712#usize + e
  let found ← content.scan b «at» last
  let x ← if found < content.WORDS
          then content.word b found
          else ok last
  let i ← x / 256#usize
  let i1 ← x % 256#usize
  let a ← Slice.index_usize y i
  let i2 ← Array.index_usize a i1
  let i3 ← last / 256#usize
  let i4 ← last % 256#usize
  let (a1, index_mut_back) ← Slice.index_mut_usize y i3
  let a2 ← Array.update a1 i4 i2
  let i5 ← e / 8#usize
  let i6 ← Array.index_usize b i5
  let i7 ← e % 8#usize
  let i8 ← i6 >>> i7
  let i9 ← lift (i8 &&& 1#u8)
  let i10 ← lift (UScalar.hcast .I32 i9)
  let i11 ← 2#i32 * i10
  let i12 ← 1#i32 - i11
  let i13 ← x / 256#usize
  let i14 ← x % 256#usize
  let y1 := index_mut_back a2
  let (a3, index_mut_back1) ← Slice.index_mut_usize y1 i13
  let (_, index_mut_back2) ← Array.index_mut_usize a3 i14
  if found < content.WORDS
  then
    let i15 ← found + 1#usize
    let a4 := index_mut_back2 i12
    let y2 := index_mut_back1 a4
    ok (i15, y2)
  else
    let a4 := index_mut_back2 i12
    let y2 := index_mut_back1 a4
    ok (content.WORDS, y2)

/-- [rime::content::fresh]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.fresh_loop.body
  (b : Array Std.U8 816#usize) (iter : core.ops.range.Range Std.Usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize)) × Std.Usize) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some e =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut y)
    let (at1, s1) ← content.set_entry b e «at» s
    let y1 := deref_mut_back s1
    ok (cont (iter1, y1, at1))

/-- [rime::content::fresh]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.fresh_loop
  (iter : core.ops.range.Range Std.Usize) (b : Array Std.U8 816#usize)
  (y : alloc.vec.Vec (Array Std.I32 256#usize)) («at» : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, y1, at1) => content.fresh_loop.body b iter1 y1 at1)
    (iter, y, «at»)

/-- [rime::content::fresh]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.fresh
  (row : params.Row) (c : content.Content) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let s := alloc.vec.Vec.deref c.key
  let f ← content.stream row c.dg s 2#u8 k
  let b ← frame.Framed.public 816#usize f
  let y ← arith.zeros 7#usize
  content.fresh_loop { start := 0#usize, «end» := 80#usize } b y 0#usize

/-- [rime::content::picks]: loop body 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop_body]
def _root_.rime.content.picks_loop.body
  (g : group.Group) (m : mldsa.ring.Matrix) (t : steer.Table)
  (c : content.Content) (s : params.Suite) (b : Bool) (b1 : Bool)
  (k : Std.Usize) (i : Std.Usize) (i1 : Std.I32) (i2 : Std.Usize)
  (i3 : Std.Usize) (i4 : Std.I128) (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U16)
  (i8 : Std.U16) (a : Array Std.U64 2#usize) (i9 : Std.Usize) (i10 : Std.U64)
  (i11 : Std.I64) (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize) (m1 : Std.Usize)
  (choices : Std.Usize) (highs : alloc.vec.Vec (Array Std.I32 256#usize))
  (columns : alloc.vec.Vec (Array Std.I32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Option steer.Pick)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option steer.Pick))) (alloc.vec.Vec (Option steer.Pick)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v2 ←
      content.fresh
        {
          suite := s,
          bound := b,
          wanted := b1,
          level :=
            {
              k,
              l := i,
              eta := i1,
              tau := i2,
              hash := i3,
              spread := i4,
              cap := i5,
              filter := i6
            },
          t := i7,
          n := i8,
          piece := a,
          attempts := i9,
          hidden := i10,
          tilt := i11,
          off := i12,
          filter := i13,
          d := i14,
          places := v,
          estimate := a1,
          wide := a2,
          bases := v1,
          modes := a3,
          shape := a4
        } c j
    let i15 ← g.row.level.k * j
    let i16 ← j + 1#usize
    let i17 ← g.row.level.k * i16
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I32 256#usize)) highs { start := i15, «end» := i17 }
    let v3 ←
      alloc.slice.Slice.to_vec (core.clone.CloneArray 256#usize
        core.clone.CloneI32) s1
    let w ← arith.image m { one := v2, two := v3 }
    let i18 ← m1 * j
    let i19 ← j + 1#usize
    let i20 ← m1 * i19
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.I16 256#usize)) c.digits { start := i18, «end» := i20 }
    let s3 := alloc.vec.Vec.deref columns
    let w1 ← content.mix s2 s3 g.row.level.k
    let s4 := alloc.vec.Vec.deref w1
    let (s5, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut w)
    let s6 ← arith.add_mod 1#i32 s4 s5
    let v4 := deref_mut_back s6
    let s7 := alloc.vec.Vec.deref v4
    let o1 ←
      steer.steer
        {
          k,
          l := i,
          eta := i1,
          tau := i2,
          hash := i3,
          spread := i4,
          cap := i5,
          filter := i6
        } t i10 i13 choices c.mu s7
    let out1 ← alloc.vec.Vec.push out o1
    ok (cont (iter1, out1))

/-- [rime::content::picks]: loop 0:
    Source: 'rime/src/content.rs' -/
@[rust_loop]
def _root_.rime.content.picks_loop
  (g : group.Group) (iter : core.ops.range.Range Std.Usize)
  (m : mldsa.ring.Matrix) (t : steer.Table) (c : content.Content)
  (s : params.Suite) (b : Bool) (b1 : Bool) (k : Std.Usize) (i : Std.Usize)
  (i1 : Std.I32) (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.I128)
  (i5 : Std.I64) (i6 : Std.I64) (i7 : Std.U16) (i8 : Std.U16)
  (a : Array Std.U64 2#usize) (i9 : Std.Usize) (i10 : Std.U64) (i11 : Std.I64)
  (i12 : Std.I64) (i13 : Std.I64) (i14 : Std.U64)
  (v : alloc.vec.Vec params.Place) (a1 : Array Std.I64 7#usize)
  (a2 : Array Std.U64 4#usize) (v1 : alloc.vec.Vec Std.U8)
  (a3 : Array Std.Usize 2#usize) (a4 : Array Std.I64 5#usize) (m1 : Std.Usize)
  (choices : Std.Usize) (highs : alloc.vec.Vec (Array Std.I32 256#usize))
  (columns : alloc.vec.Vec (Array Std.I32 256#usize))
  (out : alloc.vec.Vec (Option steer.Pick)) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  loop
    (fun (iter1, out1) => content.picks_loop.body g m t c s b b1 k i i1 i2 i3
      i4 i5 i6 i7 i8 a i9 i10 i11 i12 i13 i14 v a1 a2 v1 a3 a4 m1 choices highs
      columns iter1 out1)
    (iter, out)

/-- [rime::content::picks]:
    Source: 'rime/src/content.rs' -/
def _root_.rime.content.picks
  (g : group.Group) (total : Slice Std.U8) (c : content.Content) :
  Result (alloc.vec.Vec (Option steer.Pick))
  := do
  let t ← lift (UScalar.hcast .I32 g.row.t)
  let m := alloc.vec.Vec.len g.row.bases
  let f ← params.Row.form g.row
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq f params.Form.Plain
  let choices ← if b
                then ok 16#usize
                else ok 1#usize
  let i ← g.row.level.k * g.row.attempts
  let i1 ← 1#i32 <<< 13#i32
  let i2 ← 4095#i32 * t
  let highs ← content.lift total 10#u32 i i1 i2
  let i3 ← content.highs_len g.row
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) total
      { start := i3 }
  let i4 ← g.row.level.k * m
  let i5 ← 1#i32 <<< 5#i32
  let i6 ← 15#i32 * t
  let v ← content.lift s 18#u32 i4 i5 i6
  let s1 := alloc.vec.Vec.deref v
  let columns ←
    content.put_transforms s1 (alloc.vec.Vec.new (Array Std.I32 256#usize))
  content.picks_loop g { start := 0#usize, «end» := g.row.attempts } 
    g.a g.steer c g.row.suite g.row.bound g.row.wanted g.row.level.k
    g.row.level.l g.row.level.eta g.row.level.tau g.row.level.hash
    g.row.level.spread g.row.level.cap g.row.level.filter g.row.t g.row.n
    g.row.piece g.row.attempts g.row.hidden g.row.tilt g.row.off g.row.filter
    g.row.d g.row.places g.row.estimate g.row.wide g.row.bases g.row.modes
    g.row.shape m choices highs columns (alloc.vec.Vec.new (Option steer.Pick))

end rime
