-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Arith
import Rust.Rime.Funs.Fips
import Rust.Rime.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::pack::join]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.join
  (a : Slice Std.U8) (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len a
  let i1 := Slice.len b
  let i2 ← i + i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out a
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 b

/-- [rime::pack::put_poly]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.put_poly_loop.body
  (p : Array Std.I32 256#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (acc : Std.U64) (n : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U64 × Std.U32) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize p i
    let i2 ← lift (IScalar.hcast .U64 i1)
    let i3 ← 1#u64 <<< bits
    let i4 ← i3 - 1#u64
    let i5 ← lift (i2 &&& i4)
    let i6 ← i5 <<< n
    let acc1 ← lift (acc ||| i6)
    let n1 ← n + bits
    if n1 >= 32#u32
    then
      let i7 ← lift (UScalar.cast .U32 acc1)
      let a ← lift (core.num.U32.to_le_bytes i7)
      let s ← lift (Array.to_slice a)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      let acc2 ← acc1 >>> 32#i32
      let n2 ← n1 - 32#u32
      ok (cont (iter1, out1, acc2, n2))
    else ok (cont (iter1, out, acc1, n1))

/-- [rime::pack::put_poly]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.put_poly_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (p : Array Std.I32 256#usize) (bits : Std.U32) (acc : Std.U64) (n : Std.U32)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, acc1, n1) => pack.put_poly_loop.body p bits iter1 out1
      acc1 n1)
    (iter, out, acc, n)

/-- [rime::pack::put_poly]:
    Source: 'rime/src/pack.rs' -/
@[reducible]
def _root_.rime.pack.put_poly
  (out : alloc.vec.Vec Std.U8) (p : Array Std.I32 256#usize) (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  pack.put_poly_loop { start := 0#usize, «end» := 256#usize } out p bits 0#u64
    0#u32

/-- [rime::pack::put]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.put_loop.body
  (v : Slice (Array Std.I32 256#usize)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    let a ← Slice.index_usize v l
    let out1 ← pack.put_poly out a bits
    ok (cont (iter1, out1))

/-- [rime::pack::put]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.put_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (v : Slice (Array Std.I32 256#usize)) (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.put_loop.body v bits iter1 out1)
    (iter, out)

/-- [rime::pack::put]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.put
  (out : alloc.vec.Vec Std.U8) (v : Slice (Array Std.I32 256#usize))
  (bits : Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len v
  pack.put_loop { start := 0#usize, «end» := i } out v bits

/-- [rime::pack::take_poly]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.take_poly_loop.body
  (b : Slice Std.U8) (bits : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (acc : Std.U64) (n : Std.U32) («at» : Std.Usize)
  (o : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × Std.U32 ×
    Std.Usize × (Array Std.I32 256#usize)) (Array Std.I32 256#usize))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some i =>
    let (acc1, n1, at1) ←
      if n < bits
      then
        do
        let i1 ← Slice.index_usize b «at»
        let i2 ← «at» + 1#usize
        let i3 ← Slice.index_usize b i2
        let i4 ← «at» + 2#usize
        let i5 ← Slice.index_usize b i4
        let i6 ← «at» + 3#usize
        let i7 ← Slice.index_usize b i6
        let i8 ←
          lift (core.num.U32.from_le_bytes
            (Array.make 4#usize [ i1, i3, i5, i7 ]))
        let i9 ← lift (UScalar.cast .U64 i8)
        let i10 ← i9 <<< n
        let acc2 ← lift (acc ||| i10)
        let at2 ← «at» + 4#usize
        let n2 ← n + 32#u32
        ok (acc2, n2, at2)
      else ok (acc, n, «at»)
    let i1 ← 1#u64 <<< bits
    let i2 ← i1 - 1#u64
    let i3 ← lift (acc1 &&& i2)
    let i4 ← lift (UScalar.hcast .I32 i3)
    let a ← Array.update o i i4
    let acc2 ← acc1 >>> bits
    let n2 ← n1 - bits
    ok (cont (iter1, acc2, n2, at1, a))

/-- [rime::pack::take_poly]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.take_poly_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.U32)
  (acc : Std.U64) (n : Std.U32) («at» : Std.Usize)
  (o : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, acc1, n1, at1, o1) => pack.take_poly_loop.body b bits iter1
      acc1 n1 at1 o1)
    (iter, acc, n, «at», o)

/-- [rime::pack::take_poly]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.take_poly
  (b : Slice Std.U8) (bits : Std.U32) : Result (Array Std.I32 256#usize) := do
  let o := Array.repeat 256#usize 0#i32
  pack.take_poly_loop { start := 0#usize, «end» := 256#usize } b bits 0#u64
    0#u32 0#usize o

/-- [rime::pack::take]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.take_loop.body
  (b : Slice Std.U8) (bits : Std.U32) (len : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (o : alloc.vec.Vec (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I32 256#usize))) (alloc.vec.Vec (Array Std.I32 256#usize)))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done o)
  | some l =>
    let i ← len * l
    let i1 ← l + 1#usize
    let i2 ← len * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i, «end» := i2 }
    let a ← pack.take_poly s bits
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.I32 256#usize)) o l
    let o2 := index_mut_back a
    ok (cont (iter1, o2))

/-- [rime::pack::take]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.take_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (bits : Std.U32)
  (o : alloc.vec.Vec (Array Std.I32 256#usize)) (len : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, o1) => pack.take_loop.body b bits len iter1 o1)
    (iter, o)

/-- [rime::pack::take]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.take
  (b : Slice Std.U8) (bits : Std.U32) (count : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.I32 256#usize))
  := do
  let o ← arith.zeros count
  let i ← lift (UScalar.cast .Usize bits)
  let len ← 32#usize * i
  pack.take_loop { start := 0#usize, «end» := count } b bits o len

/-- [rime::pack::excused]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.excused_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (silent : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done silent)
  | some m =>
    let v ← Slice.index_usize values m
    let b ← alloc.vec.Vec.is_empty Global v
    ok (cont (iter1, silent || b))

/-- [rime::pack::excused]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.excused_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (silent : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, silent1) => pack.excused_loop.body values iter1 silent1)
    (iter, silent)

/-- [rime::pack::excused]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.excused
  (e : Abort) (values : Slice (alloc.vec.Vec Std.U8)) : Result Abort := do
  let i := Slice.len values
  let silent ← pack.excused_loop { start := 0#usize, «end» := i } values false
  if silent
  then ok Abort.Nobody
  else ok e

/-- [rime::pack::{rime::pack::Reader}::done]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.done
  (self : pack.Reader) (b : Slice Std.U8) :
  Result (core.result.Result Unit Abort)
  := do
  let i := Slice.len b
  if self.at = i
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err self.refusal)

/-- [rime::pack::put_codes]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.put_codes_loop.body
  (codes : Slice Std.U8) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize codes k
    let i1 ← bits * k
    let i2 ← i1 % 8#usize
    let i3 ← i <<< i2
    let i4 ← bits * k
    let i5 ← i4 / 8#usize
    let (i6, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8)
        out i5
    let i7 ← lift (i6 ||| i3)
    let out1 := index_mut_back i7
    ok (cont (iter1, out1))

/-- [rime::pack::put_codes]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.put_codes_loop
  (iter : core.ops.range.Range Std.Usize) (codes : Slice Std.U8)
  (bits : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.put_codes_loop.body codes bits iter1 out1)
    (iter, out)

/-- [rime::pack::put_codes]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.put_codes
  (codes : Slice Std.U8) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len codes
  let i1 ← bits * i
  let i2 ← core.num.Usize.div_ceil i1 8#usize
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i2
  let i3 := Slice.len codes
  pack.put_codes_loop { start := 0#usize, «end» := i3 } codes bits out

/-- [rime::pack::{rime::pack::Reader}::skip]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.skip
  (self : pack.Reader) (b : Slice Std.U8) (n : Std.Usize) :
  Result ((core.result.Result Std.Usize Abort) × pack.Reader)
  := do
  let i := Slice.len b
  let i1 ← i - self.at
  if n > i1
  then ok (core.result.Result.Err self.refusal, self)
  else
    let i2 ← self.at + n
    let i3 ← i2 - n
    ok (core.result.Result.Ok i3, { self with «at» := i2 })

/-- [rime::pack::{rime::pack::Reader}::take]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.take
  (self : pack.Reader) (b : Slice Std.U8) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.skip self b n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← val + n
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := val, «end» := i }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    ok (core.result.Result.Ok v, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [rime::pack::{rime::pack::Reader}::codes]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.Reader.codes_loop.body
  (bits : Std.Usize) (list : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← bits * k
    let i1 ← i / 8#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) list
        i1
    let i3 ← bits * k
    let i4 ← i3 % 8#usize
    let i5 ← i2 >>> i4
    let i6 ← 1#u8 <<< bits
    let i7 ← i6 - 1#u8
    let i8 ← lift (i5 &&& i7)
    let out1 ← alloc.vec.Vec.push out i8
    ok (cont (iter1, out1))

/-- [rime::pack::{rime::pack::Reader}::codes]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.Reader.codes_loop
  (iter : core.ops.range.Range Std.Usize) (bits : Std.Usize)
  (list : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pack.Reader.codes_loop.body bits list iter1 out1)
    (iter, out)

/-- [rime::pack::{rime::pack::Reader}::codes]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.codes
  (self : pack.Reader) (b : Slice Std.U8) (bits : Std.Usize)
  (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × pack.Reader)
  := do
  let i ← bits * count
  let i1 ← core.num.Usize.div_ceil i 8#usize
  let (r, self1) ← pack.Reader.take self b i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out ←
      pack.Reader.codes_loop { start := 0#usize, «end» := count } bits val
        (alloc.vec.Vec.new Std.U8)
    let s := alloc.vec.Vec.deref out
    let v ← pack.put_codes s bits
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref val
    let b1 ← wipe.same s1 s2
    if b1
    then ok (core.result.Result.Ok out, self1)
    else ok (core.result.Result.Err self1.refusal, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [rime::pack::below_poly]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.below_poly_loop.body
  (p : Array Std.I32 256#usize) (bound : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 ← Array.index_usize p i
    ok (cont (iter1, all && (i1 < bound)))

/-- [rime::pack::below_poly]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.below_poly_loop
  (iter : core.ops.range.Range Std.Usize) (p : Array Std.I32 256#usize)
  (bound : Std.I32) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => pack.below_poly_loop.body p bound iter1 all1)
    (iter, all)

/-- [rime::pack::below_poly]:
    Source: 'rime/src/pack.rs' -/
@[reducible]
def _root_.rime.pack.below_poly
  (p : Array Std.I32 256#usize) (bound : Std.I32) : Result Bool := do
  pack.below_poly_loop { start := 0#usize, «end» := 256#usize } p bound true

/-- [rime::pack::below]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.below_loop.body
  (v : Slice (Array Std.I32 256#usize)) (bound : Std.I32)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some l =>
    let a ← Slice.index_usize v l
    let b ← pack.below_poly a bound
    ok (cont (iter1, all && b))

/-- [rime::pack::below]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.below_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice (Array Std.I32 256#usize))
  (bound : Std.I32) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => pack.below_loop.body v bound iter1 all1)
    (iter, all)

/-- [rime::pack::below]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.below
  (v : Slice (Array Std.I32 256#usize)) (bound : Std.I32) : Result Bool := do
  let i := Slice.len v
  pack.below_loop { start := 0#usize, «end» := i } v bound true

/-- [rime::pack::{rime::pack::Reader}::mod_q]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.mod_q
  (self : pack.Reader) (b : Slice Std.U8) (count : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec (Array Std.I32 256#usize)) Abort)
    × pack.Reader)
  := do
  let i ← 736#usize * count
  let (r, self1) ← pack.Reader.skip self b i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← 736#usize * count
    let i2 ← val + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := val, «end» := i2 }
    let v ← pack.take s 23#u32 count
    let s1 := alloc.vec.Vec.deref v
    let b1 ← pack.below s1 fips.Q
    if b1
    then ok (core.result.Result.Ok v, self1)
    else ok (core.result.Result.Err self1.refusal, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (Array Std.I32 256#usize)) (core.convert.FromSame Abort)
        residual
    ok (r1, self1)

/-- [rime::pack::{rime::pack::Reader}::new]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.new (refusal : Abort) : Result pack.Reader := do
  ok { «at» := 0#usize, refusal }

/-- [rime::pack::{rime::pack::Reader}::array]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.array
  (N : Std.Usize) (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result (Array Std.U8 N) Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.skip self b N
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let out := Array.repeat N 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
    let i ← val + N
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := val, «end» := i }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let out1 := to_slice_mut_back s2
    ok (core.result.Result.Ok out1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U8 N) (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [rime::pack::{rime::pack::Reader}::word]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.word
  (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result Std.U16 Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.array 2#usize self b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U16.from_le_bytes val)
    ok (core.result.Result.Ok i, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U16 (core.convert.FromSame Abort) residual
    ok (r1, self1)

/-- [rime::pack::{rime::pack::Reader}::rest]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.rest
  (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) Abort) × pack.Reader)
  := do
  let i := Slice.len b
  let i1 ← i - self.at
  pack.Reader.take self b i1

/-- [rime::pack::wrap_poly]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.wrap_poly_loop.body
  (sign : Std.I32) (x : Array Std.I32 256#usize) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (acc : Array Std.I32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I32
    256#usize)) (Array Std.I32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Array.index_usize acc i
    let i2 ← Array.index_usize x i
    let i3 ← lift (core.num.I32.wrapping_mul sign i2)
    let i4 ← lift (core.num.I32.wrapping_add i1 i3)
    let i5 ← 1#i32 <<< bits
    let i6 ← i5 - 1#i32
    let i7 ← lift (i4 &&& i6)
    let a ← Array.update acc i i7
    ok (cont (iter1, a))

/-- [rime::pack::wrap_poly]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.wrap_poly_loop
  (iter : core.ops.range.Range Std.Usize) (sign : Std.I32)
  (x : Array Std.I32 256#usize) (bits : Std.U32)
  (acc : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  loop
    (fun (iter1, acc1) => pack.wrap_poly_loop.body sign x bits iter1 acc1)
    (iter, acc)

/-- [rime::pack::wrap_poly]:
    Source: 'rime/src/pack.rs' -/
@[reducible]
def _root_.rime.pack.wrap_poly
  (sign : Std.I32) (x : Array Std.I32 256#usize) (bits : Std.U32)
  (acc : Array Std.I32 256#usize) :
  Result (Array Std.I32 256#usize)
  := do
  pack.wrap_poly_loop { start := 0#usize, «end» := 256#usize } sign x bits acc

/-- [rime::pack::add_wrapped]: loop body 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop_body]
def _root_.rime.pack.add_wrapped_loop.body
  (sign : Std.I32) (x : Slice (Array Std.I32 256#usize)) (bits : Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (acc : Slice (Array Std.I32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some l =>
    let a ← Slice.index_usize x l
    let (a1, index_mut_back) ← Slice.index_mut_usize acc l
    let a2 ← pack.wrap_poly sign a bits a1
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [rime::pack::add_wrapped]: loop 0:
    Source: 'rime/src/pack.rs' -/
@[rust_loop]
def _root_.rime.pack.add_wrapped_loop
  (iter : core.ops.range.Range Std.Usize) (sign : Std.I32)
  (x : Slice (Array Std.I32 256#usize)) (bits : Std.U32)
  (acc : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, acc1) => pack.add_wrapped_loop.body sign x bits iter1 acc1)
    (iter, acc)

/-- [rime::pack::add_wrapped]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.add_wrapped
  (sign : Std.I32) (x : Slice (Array Std.I32 256#usize)) (bits : Std.U32)
  (acc : Slice (Array Std.I32 256#usize)) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  let i := Slice.len x
  pack.add_wrapped_loop { start := 0#usize, «end» := i } sign x bits acc

/-- [rime::pack::heard]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.heard
  {T : Type} (r : core.result.Result T Abort)
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result T Abort)
  := do
  match r with
  | core.result.Result.Ok _ => ok r
  | core.result.Result.Err e =>
    let a ← pack.excused e values
    ok (core.result.Result.Err a)

/-- [rime::pack::sender]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.sender (j : Std.U16) (value : Slice Std.U8) : Result Abort := do
  let b ← core.slice.Slice.is_empty value
  if b
  then ok Abort.Nobody
  else ok (Abort.Party j)

/-- [rime::pack::{rime::pack::Reader}::byte]:
    Source: 'rime/src/pack.rs' -/
def _root_.rime.pack.Reader.byte
  (self : pack.Reader) (b : Slice Std.U8) :
  Result ((core.result.Result Std.U8 Abort) × pack.Reader)
  := do
  let (r, self1) ← pack.Reader.skip self b 1#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← Slice.index_usize b val
    ok (core.result.Result.Ok i, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.U8 (core.convert.FromSame Abort) residual
    ok (r1, self1)

end rime
