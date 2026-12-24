-- Written by code/translate.sh from the crate serac. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Serac.Types
import Rust.Serac.Models
import Rust.Serac.Ext
import Rust.Serac.Funs.AllocSrcVecMod
import Rust.Serac.Funs.Items
import Rust.Serac.Funs.Profile
import Rust.Serac.Funs.Tables
import Rust.Serac.Funs.TablesData
import Rust.Serac.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace serac

variable [X : Ext]

/-- [serac::kits::first_cell]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.first_cell (d : Std.U64) : Result Std.Usize := do
  let i ← seed_engine.prime.P
  let i1 ← lift (UScalar.cast .U128 i)
  let under ← 204800#u128 * i1
  let i2 ← 204800#u128 * 64#u128
  let i3 ← lift (UScalar.cast .U128 d)
  let i4 ← i2 * i3
  let i5 ← seed_engine.prime.P
  let i6 ← lift (UScalar.cast .U128 i5)
  let i7 ← 2288745#u128 * i6
  let i8 ← i4 + i7
  let i9 ← core.num.U128.div_ceil i8 under
  let i10 ← i9 % 64#u128
  ok (UScalar.cast .Usize i10)

/-- [serac::kits::verdict]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.verdict (d : Std.U64) : Result Std.U64 := do
  let i ← 1#u64 <<< 33#i32
  let i1 ← i - 1#u64
  let i2 ← kits.first_cell d
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← lift (core.num.U64.rotate_left i1 i3)
  tables.normal i4 6#usize

/-- [serac::kits::further]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.further_loop.body
  (i : Std.Usize) (count : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : nunatak_cores.circuit.Builder)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire))) ((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Wire)) × nunatak_cores.circuit.Builder))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, c))
  | some i1 =>
    let i2 ← count * i
    let each ← Array.index_usize (Array.make 3#usize [ 1#usize, count, i2 ]) i1
    let i3 ← 6#usize * each
    let (over_p, p) ←
      seed_engine.program.Program.source c.program
        seed_engine.program.Family.All seed_engine.program.Ring.P i3
    let (w, p1) ←
      seed_engine.program.Program.source p seed_engine.program.Family.All
        seed_engine.program.Ring.K each
    let out1 ← alloc.vec.Vec.push out (over_p, w)
    ok (cont (iter1, { c with program := p1 }, out1))

/-- [serac::kits::further]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.further_loop
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (i : Std.Usize) (count : Std.Usize)
  (out : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire)) :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
    × nunatak_cores.circuit.Builder)
  := do
  loop
    (fun (iter1, c1, out1) => kits.further_loop.body i count iter1 c1 out1)
    (iter, c, out)

/-- [serac::kits::further]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.further
  (c : nunatak_cores.circuit.Builder) (p : profile.Profile) (count : Std.Usize)
  :
  Result ((alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
    × nunatak_cores.circuit.Builder)
  := do
  let b ← profile.Kind.Insts.CoreCmpPartialEqKind.eq p.kind profile.Kind.First
  let i ← if b
          then ok 3#usize
          else ok 0#usize
  kits.further_loop { start := 0#usize, «end» := i } c p.t count
    (alloc.vec.Vec.new (seed_engine.program.Wire × seed_engine.program.Wire))

/-- [serac::kits::squares]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.squares_loop.body
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (c : nunatak_cores.circuit.Builder)
  (lifted : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Public)) (beta : alloc.vec.Vec seed_engine.program.Wire)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × (alloc.vec.Vec seed_engine.program.Wire))
    (nunatak_cores.circuit.Builder × (alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × (alloc.vec.Vec seed_engine.program.Wire)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, lifted, beta))
  | some i =>
    let i1 ← 41#usize - i
    let (both, c1) ← items.square c i1 lanes
    let lifted1 ← alloc.vec.Vec.push lifted both
    let (w, _) := both
    let (w1, p) ← seed_engine.program.Program.low c1.program w
    let beta1 ← alloc.vec.Vec.push beta w1
    ok (cont (iter1, { c1 with program := p }, lifted1, beta1))

/-- [serac::kits::squares]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.squares_loop
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (lanes : Std.Usize)
  (lifted : alloc.vec.Vec (seed_engine.program.Wire ×
  seed_engine.program.Public)) (beta : alloc.vec.Vec seed_engine.program.Wire)
  :
  Result (nunatak_cores.circuit.Builder × (alloc.vec.Vec
    (seed_engine.program.Wire × seed_engine.program.Public)) × (alloc.vec.Vec
    seed_engine.program.Wire))
  := do
  loop
    (fun (iter1, c1, lifted1, beta1) => kits.squares_loop.body lanes iter1 c1
      lifted1 beta1)
    (iter, c, lifted, beta)

/-- [serac::kits::squares]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.squares
  (c : nunatak_cores.circuit.Builder) (lanes : Std.Usize) :
  Result (((alloc.vec.Vec (seed_engine.program.Wire ×
    seed_engine.program.Public)) × (alloc.vec.Vec seed_engine.program.Wire)) ×
    nunatak_cores.circuit.Builder)
  := do
  let (c1, lifted, beta) ←
    kits.squares_loop { start := 0#usize, «end» := 41#usize } c lanes
      (alloc.vec.Vec.new (seed_engine.program.Wire ×
      seed_engine.program.Public)) (alloc.vec.Vec.new seed_engine.program.Wire)
  ok ((lifted, beta), c1)

/-- [serac::kits::cells]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.cells_loop.body
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (e : Slice Clause0_Clause0_Shown) (beta : Slice Clause0_Clause0_Bits)
  (coin : Slice Clause0_Clause0_Bits) (iter : core.ops.range.Range Std.Usize)
  (c : C) (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Clause0_Bits))
  (carry : Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    (alloc.vec.Vec Clause0_Clause0_Bits)) × Clause0_Clause0_Bits) (C ×
    (alloc.vec.Vec (alloc.vec.Vec Clause0_Clause0_Bits))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, columns))
  | some i =>
    let t ← Slice.index_usize beta i
    let (both, c1) ← tablesSumsInst.nunatak_corescircuitGatesInst.xor c t carry
    let t1 ← Slice.index_usize e i
    let (t2, c2) ← tablesSumsInst.nunatak_corescircuitGatesInst.flip c1 both t1
    let t3 ← Slice.index_usize coin i
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ t2, t3 ] : Array
        Clause0_Clause0_Bits 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let columns1 ← alloc.vec.Vec.push columns ret
    if i < 40#usize
    then
      let t4 ← Slice.index_usize e i
      let (linear, c3) ←
        tablesSumsInst.nunatak_corescircuitGatesInst.and c2 both t4
      let t5 ← Slice.index_usize beta i
      let y1 ←
        lift (Std.Array.to_slice (Array.make 1#usize [ (t5, carry) ] : Array
          (Clause0_Clause0_Bits × Clause0_Clause0_Bits) 1#usize))
      let ret1 := alloc.slice.Slice.into_vec y1
      let (carry1, c4) ←
        tablesSumsInst.nunatak_corescircuitGatesInst.keep c3 ret1 (some linear)
      ok (cont (iter1, c4, columns1, carry1))
    else ok (cont (iter1, c2, columns1, carry))

/-- [serac::kits::cells]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.cells_loop
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (e : Slice Clause0_Clause0_Shown) (beta : Slice Clause0_Clause0_Bits)
  (coin : Slice Clause0_Clause0_Bits)
  (columns : alloc.vec.Vec (alloc.vec.Vec Clause0_Clause0_Bits))
  (carry : Clause0_Clause0_Bits) :
  Result (C × (alloc.vec.Vec (alloc.vec.Vec Clause0_Clause0_Bits)))
  := do
  loop
    (fun (iter1, c1, columns1, carry1) => kits.cells_loop.body tablesSumsInst e
      beta coin iter1 c1 columns1 carry1)
    (iter, c, columns, carry)

/-- [serac::kits::cells]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.cells
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (c : C) (e : Slice Clause0_Clause0_Shown) (beta : Slice Clause0_Clause0_Bits)
  (coin : Slice Clause0_Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Clause0_Bits) × C)
  := do
  let t ← Slice.index_usize beta 0#usize
  let t1 ← Slice.index_usize e 0#usize
  let (t2, c1) ← tablesSumsInst.nunatak_corescircuitGatesInst.flip c t t1
  let t3 ← Slice.index_usize coin 0#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ t2, t3 ] : Array
      Clause0_Clause0_Bits 2#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ ret ] : Array (alloc.vec.Vec
      Clause0_Clause0_Bits) 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let t4 ← Slice.index_usize beta 0#usize
  let t5 ← Slice.index_usize e 0#usize
  let (carry, c2) ← tablesSumsInst.nunatak_corescircuitGatesInst.and c1 t4 t5
  let (c3, columns) ←
    kits.cells_loop tablesSumsInst { start := 1#usize, «end» := 41#usize } c2 e
      beta coin ret1 carry
  let (sum, c4) ←
    nunatak_cores.circuit.add tablesSumsInst.nunatak_corescircuitGatesInst c3
      columns
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
      Clause0_Clause0_Bits) sum { start := 35#usize }
  tables.products tablesSumsInst.nunatak_corescircuitGatesInst c4 s

/-- [serac::kits::digit]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.digit_loop.body
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (forms : alloc.vec.Vec (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
  Clause0_Clause0_Bits))) (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Clause0_Bits)) (C × (alloc.vec.Vec Clause0_Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some i =>
    let (t, _, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
        Clause0_Clause0_Bits))) forms i
    let (_, t1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
        Clause0_Clause0_Bits))) forms i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (t, t1) ] : Array
        (Clause0_Clause0_Bits × Clause0_Clause0_Bits) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let (_, _, o1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
        Clause0_Clause0_Bits))) forms i
    let (t2, c1) ← tablesSumsInst.nunatak_corescircuitGatesInst.keep c ret o1
    let out1 ← alloc.vec.Vec.push out t2
    ok (cont (iter1, c1, out1))

/-- [serac::kits::digit]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.digit_loop
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Clause0_Bits)
  (forms : alloc.vec.Vec (Clause0_Clause0_Bits × Clause0_Clause0_Bits × (Option
  Clause0_Clause0_Bits))) :
  Result (C × (alloc.vec.Vec Clause0_Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, out1) => kits.digit_loop.body tablesSumsInst forms iter1
      c1 out1)
    (iter, c, out)

/-- [serac::kits::digit]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.digit
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (c : C) (cells : Slice (Std.U64 × Std.U8))
  (bits : Slice Clause0_Clause0_Bits)
  (out : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (C × (alloc.vec.Vec Clause0_Clause0_Bits))
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Clause0_Clause0_Bits) bits { «end» := 4#usize }
  let (products, c1) ←
    tables.products tablesSumsInst.nunatak_corescircuitGatesInst c s
  let s1 := alloc.vec.Vec.deref products
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Clause0_Clause0_Bits)
      bits { start := 4#usize }
  let (keep, c2) ← tables.below tablesSumsInst c1 cells s1 s2
  let s3 := alloc.vec.Vec.deref products
  let s4 ← lift (Array.to_slice (Std.Array.empty Clause0_Clause0_Bits))
  let (forms, c3) ← tables.choice tablesSumsInst c2 cells s3 keep s4
  kits.digit_loop tablesSumsInst { start := 0#usize, «end» := 4#usize } c3 out
    forms

/-- [serac::kits::coin]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.coin_loop0.body
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (fair : Slice Clause0_Clause0_Bits) (row : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Clause0_Bits)) (C × (alloc.vec.Vec Clause0_Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some g =>
    let a ← Array.index_usize tables.data.DIGITS row
    let a1 ← Array.index_usize a g
    let s ← lift (Array.to_slice a1)
    let i ← 51#usize * g
    let i1 ← g + 1#usize
    let i2 ← 51#usize * i1
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Clause0_Clause0_Bits) fair { start := i, «end» := i2 }
    let (c1, out1) ← kits.digit tablesSumsInst c s s1 out
    ok (cont (iter1, c1, out1))

/-- [serac::kits::coin]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.coin_loop0
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (fair : Slice Clause0_Clause0_Bits) (row : Std.Usize)
  (out : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (C × (alloc.vec.Vec Clause0_Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, out1) => kits.coin_loop0.body tablesSumsInst fair row
      iter1 c1 out1)
    (iter, c, out)

/-- [serac::kits::coin]: loop body 1:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.coin_loop1.body
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (top : Clause0_Clause0_Bits) (iter : core.ops.range.Range Std.Usize) 
  (c : C) (out : alloc.vec.Vec Clause0_Clause0_Bits) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × C × (alloc.vec.Vec
    Clause0_Clause0_Bits)) (C × (alloc.vec.Vec Clause0_Clause0_Bits)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (c, out))
  | some i =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Clause0_Bits) out i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ (t, top) ] : Array
        (Clause0_Clause0_Bits × Clause0_Clause0_Bits) 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let t1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        Clause0_Clause0_Bits) out i
    let (t2, c1) ←
      tablesSumsInst.nunatak_corescircuitGatesInst.keep c ret (some t1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        Clause0_Clause0_Bits) out i
    let out1 := index_mut_back t2
    ok (cont (iter1, c1, out1))

/-- [serac::kits::coin]: loop 1:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.coin_loop1
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (iter : core.ops.range.Range Std.Usize) (c : C)
  (out : alloc.vec.Vec Clause0_Clause0_Bits) (top : Clause0_Clause0_Bits) :
  Result (C × (alloc.vec.Vec Clause0_Clause0_Bits))
  := do
  loop
    (fun (iter1, c1, out1) => kits.coin_loop1.body tablesSumsInst top iter1 c1
      out1)
    (iter, c, out)

/-- [serac::kits::coin]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.coin
  {C : Type} {Clause0_Clause0_Bits : Type} {Clause0_Clause0_Shown : Type}
  (tablesSumsInst : tables.Sums C Clause0_Clause0_Bits Clause0_Clause0_Shown)
  (c : C) (scale : Std.Usize) (fair : Slice Clause0_Clause0_Bits) :
  Result ((alloc.vec.Vec Clause0_Clause0_Bits) × C)
  := do
  let row ← tables.row scale
  let (c1, out) ←
    kits.coin_loop0 tablesSumsInst { start := 0#usize, «end» := 10#usize } c
      fair row (alloc.vec.Vec.new Clause0_Clause0_Bits)
  let i ← Array.index_usize tables.data.TOP row
  let s ← lift (Array.to_slice (Array.make 1#usize [ (i, 0#u8) ]))
  let s1 ← lift (Array.to_slice (Std.Array.empty Clause0_Clause0_Bits))
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Clause0_Clause0_Bits)
      fair { start := 510#usize }
  let (top, c2) ← tables.below tablesSumsInst c1 s s1 s2
  let (c3, out1) ←
    kits.coin_loop1 tablesSumsInst { start := 29#usize, «end» := 40#usize } c2
      out top
  let out2 ← alloc.vec.Vec.push out1 top
  ok (out2, c3)

/-- [serac::kits::FAIR]
    Source: 'serac/src/kits.rs' -/
@[global_simps, irreducible]
def _root_.serac.kits.FAIR : Result Std.Usize := do let i ← 10#usize * 51#usize
                                                    i + 47#usize

/-- [serac::kits::slot]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.slot_loop0.body
  (lanes : Std.Usize) (iter : core.ops.range.Range Std.I32)
  (p : seed_engine.program.Program)
  (bits : alloc.vec.Vec seed_engine.program.Public) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) ×
    seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Public))
    (seed_engine.program.Program × (alloc.vec.Vec seed_engine.program.Public)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done (p, bits))
  | some _ =>
    let (p1, p2) ← seed_engine.program.Program.given_public p lanes 2#usize
    let bits1 ← alloc.vec.Vec.push bits p1
    ok (cont (iter1, p2, bits1))

/-- [serac::kits::slot]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.slot_loop0
  (iter : core.ops.range.Range Std.I32) (p : seed_engine.program.Program)
  (lanes : Std.Usize) (bits : alloc.vec.Vec seed_engine.program.Public) :
  Result (seed_engine.program.Program × (alloc.vec.Vec
    seed_engine.program.Public))
  := do
  loop
    (fun (iter1, p1, bits1) => kits.slot_loop0.body lanes iter1 p1 bits1)
    (iter, p, bits)

/-- [serac::kits::slot]: loop body 1:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.slot_loop1.body
  (products : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder) nunatak_cores.circuit.Builder)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done c)
  | some a =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) products a
    let p ← seed_engine.program.Program.output c.program w
    ok (cont (iter1, { c with program := p }))

/-- [serac::kits::slot]: loop 1:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.slot_loop1
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (products : alloc.vec.Vec seed_engine.program.Wire) :
  Result nunatak_cores.circuit.Builder
  := do
  loop
    (fun (iter1, c1) => kits.slot_loop1.body products iter1 c1)
    (iter, c)

/-- [serac::kits::slot]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.slot
  (c : nunatak_cores.circuit.Builder) (scale : Std.Usize) (linear : Std.U32)
  (lanes : Std.Usize) :
  Result (kits.Slot × nunatak_cores.circuit.Builder)
  := do
  let (mask, p) ← seed_engine.program.Program.source_down c.program lanes
  let i ← kits.FAIR
  let (fair, c1) ← items.bits { c with program := p } i lanes
  let ((lifted, beta), c2) ← kits.squares c1 lanes
  let (covered, p1) ←
    seed_engine.program.Program.given c2.program (seed_engine.program.Ring.Z
      41#usize) lanes 1#usize 0#u32
  let f ← seed_engine.program.Form.impl.linear covered
  let (reply, p2) ← seed_engine.program.Program.open p1 f linear 0#usize
  let (p3, bits) ←
    kits.slot_loop0 { start := 0#i32, «end» := 41#i32 } p2 lanes
      (alloc.vec.Vec.new seed_engine.program.Public)
  let s := alloc.vec.Vec.deref fair
  let (coin, c3) ←
    kits.coin nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic
      { c2 with program := p3 } scale s
  let s1 := alloc.vec.Vec.deref bits
  let s2 := alloc.vec.Vec.deref beta
  let s3 := alloc.vec.Vec.deref coin
  let (products, c4) ←
    kits.cells nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic c3
      s1 s2 s3
  let c5 ← kits.slot_loop1 { start := 1#usize, «end» := 64#usize } c4 products
  ok ({ mask, lifted, covered := (covered, reply, bits), products }, c5)

/-- [serac::kits::MOST]
    Source: 'serac/src/kits.rs' -/
@[global_simps, irreducible] def _root_.serac.kits.MOST : Std.Usize := 1024#usize

/-- [serac::kits::{serac::kits::Layout}::new]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.Layout.new_loop.body
  (p : profile.Profile) (i : Std.Usize) (count : Std.Usize) (linear : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (c : nunatak_cores.circuit.Builder)
  (slots : alloc.vec.Vec kits.Slot) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    nunatak_cores.circuit.Builder × (alloc.vec.Vec kits.Slot)) (profile.Profile
    × nunatak_cores.circuit.Builder × (alloc.vec.Vec kits.Slot)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, c, slots))
  | some s =>
    let p1 ← seed_engine.program.Program.turn_to c.program s
    let i1 ← items.in_slot count i s
    let (s1, c1) ← kits.slot { c with program := p1 } p.scale linear i1
    let slots1 ← alloc.vec.Vec.push slots s1
    ok (cont (iter1, c1, slots1))

/-- [serac::kits::{serac::kits::Layout}::new]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.Layout.new_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile) (i : Std.Usize)
  (count : Std.Usize) (c : nunatak_cores.circuit.Builder) (linear : Std.U32)
  (slots : alloc.vec.Vec kits.Slot) :
  Result (profile.Profile × nunatak_cores.circuit.Builder × (alloc.vec.Vec
    kits.Slot))
  := do
  loop
    (fun (iter1, c1, slots1) => kits.Layout.new_loop.body p i count linear
      iter1 c1 slots1)
    (iter, c, slots)

/-- [serac::kits::{serac::kits::Layout}::new]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Layout.new
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (preparers : Std.U32) (count : Std.Usize) :
  Result (core.result.Result (kits.Layout × seed_engine.program.Plan)
    seed_engine.Abort)
  := do
  let r ← items.builder p terms signers preparers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (c, linear) := val
    if count = 0#usize
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if count > kits.MOST
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        let i ←
          core.cmp.Ord.min.trait_default core.cmp.OrdUsize terms.slots count
        let (p1, c1, slots) ←
          kits.Layout.new_loop { start := 0#usize, «end» := i } p terms.slots
            count c linear (alloc.vec.Vec.new kits.Slot)
        let (first, c2) ← kits.further c1 p1 count
        let r1 ← seed_engine.program.Program.finish c2.program
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (core.result.Result.Ok
            ({ sets := (signers, preparers), count, slots, first }, val1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (kits.Layout × seed_engine.program.Plan) (core.convert.FromSame
            seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (kits.Layout × seed_engine.program.Plan) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [serac::kits::plan]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.plan
  (p : profile.Profile) (terms : seed_engine.keys.Terms) (signers : Std.U32)
  (preparers : Std.U32) (count : Std.Usize) :
  Result (core.result.Result seed_engine.program.Plan seed_engine.Abort)
  := do
  let r ← kits.Layout.new p terms signers preparers count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (_, p1) := val
    ok (core.result.Result.Ok p1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      seed_engine.program.Plan (core.convert.FromSame seed_engine.Abort)
      residual

/-- [serac::kits::STACK]
    Source: 'serac/src/kits.rs' -/
@[global_simps, irreducible]
def _root_.serac.kits.STACK : Result Std.Usize := 1#usize <<< 19#i32

/-- [serac::kits::add_bit]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.add_bit
  (run : seed_engine.run.Run) (l : kits.Slot) (i : Std.Usize)
  (x : Slice Std.U64) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.U64))
  := do
  let (w, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × seed_engine.program.Public)) l.lifted i
  let s ← seed_engine.run.Run.wide run w
  let (_, p) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (seed_engine.program.Wire × seed_engine.program.Public)) l.lifted i
  let s1 ← seed_engine.run.Run.public_wide run p
  let i1 ← 1#u64 <<< i
  let i2 ← core.num.U64.wrapping_neg i1
  seed_engine.lifts.add x s s1 none i2

/-- [serac::kits::cover]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.cover_loop.body
  (run : seed_engine.run.Run) (w : seed_engine.program.Wire)
  (w1 : seed_engine.program.Wire)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (t : (seed_engine.program.Wire × seed_engine.program.Public × (alloc.vec.Vec
  seed_engine.program.Public))) (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (iter : core.ops.range.Range Std.Usize)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U64)) × (core.result.Result Unit seed_engine.Abort))
    ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (core.result.Result Unit
    seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (x, state))
  | some i =>
    let b ← core.result.Result.is_ok state
    if b
    then
      let (v2, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U64.Insts.ZeroizeDefaultIsZeroes)) x
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
      let (state1, s1) ←
        kits.add_bit run
          { mask := (w, w1), lifted := v, covered := t, products := v1 } i s
      let v3 := deref_mut_back1 s1
      let x1 := deref_mut_back v3
      ok (cont (iter1, x1, state1))
    else ok (cont (iter1, x, state))

/-- [serac::kits::cover]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.cover_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (w : seed_engine.program.Wire) (w1 : seed_engine.program.Wire)
  (v : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Public))
  (t : (seed_engine.program.Wire × seed_engine.program.Public × (alloc.vec.Vec
  seed_engine.program.Public))) (v1 : alloc.vec.Vec seed_engine.program.Wire)
  (x : zeroize.Zeroizing (alloc.vec.Vec Std.U64))
  (state : core.result.Result Unit seed_engine.Abort) :
  Result ((zeroize.Zeroizing (alloc.vec.Vec Std.U64)) × (core.result.Result
    Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, x1, state1) => kits.cover_loop.body run w w1 v t v1 iter1 x1
      state1)
    (iter, x, state)

/-- [serac::kits::cover]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.cover
  (run : seed_engine.run.Run) (l : kits.Slot) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let (w, w1) := l.mask
  let s ← seed_engine.run.Run.wide run w1
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  let x ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)) v
  let (x1, state) ←
    kits.cover_loop { start := 0#usize, «end» := 41#usize } run w w1 
      l.lifted l.covered l.products x (core.result.Result.Ok ())
  let cf ← core.result.Result.Insts.CoreOpsTry.branch state
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (w2, _, _) := l.covered
    let (v1, _) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U64.Insts.ZeroizeDefaultIsZeroes)) x1
    let (v2, _) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U64) v1
    let run1 ← seed_engine.run.Run.give_wide run w2 v2
    ok (core.result.Result.Ok (), run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r, run)

/-- [serac::kits::plane]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.plane_loop.body
  (values : Slice Std.U64) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let i1 ← Slice.index_usize values y
    let i2 ← i1 >>> i
    let i3 ← lift (i2 &&& 1#u64)
    let i4 ← y % 64#usize
    let i5 ← i3 <<< i4
    let i6 ← y / 64#usize
    let (i7, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        out i6
    let i8 ← lift (i7 ||| i5)
    let out1 := index_mut_back i8
    ok (cont (iter1, out1))

/-- [serac::kits::plane]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.plane_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice Std.U64)
  (i : Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => kits.plane_loop.body values i iter1 out1)
    (iter, out)

/-- [serac::kits::plane]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.plane
  (values : Slice Std.U64) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i1 := Slice.len values
  let i2 ← core.num.Usize.div_ceil i1 64#usize
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
  let i3 := Slice.len values
  kits.plane_loop { start := 0#usize, «end» := i3 } values i out

/-- [serac::kits::show]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.show_loop.body
  (v : alloc.vec.Vec seed_engine.program.Public)
  (reply : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (run : seed_engine.run.Run) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run)
    seed_engine.run.Run)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done run)
  | some i =>
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Public) v i
    let s := alloc.vec.Vec.deref reply
    let v1 ← kits.plane s i
    let run1 ← seed_engine.run.Run.give_public run p v1
    ok (cont (iter1, run1))

/-- [serac::kits::show]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.show_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (v : alloc.vec.Vec seed_engine.program.Public)
  (reply : alloc.vec.Vec Std.U64) :
  Result seed_engine.run.Run
  := do
  loop
    (fun (iter1, run1) => kits.show_loop.body v reply iter1 run1)
    (iter, run)

/-- [serac::kits::show]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.show
  (run : seed_engine.run.Run) (l : kits.Slot) :
  Result seed_engine.run.Run
  := do
  let (_, p, v) := l.covered
  let s ← seed_engine.run.Run.public_wide run p
  let reply ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
  kits.show_loop { start := 0#usize, «end» := 41#usize } run v reply

/-- [serac::kits::work]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.work
  (run : seed_engine.run.Run) (l : kits.Slot) :
  Result ((core.result.Result Unit seed_engine.Abort) × seed_engine.run.Run)
  := do
  let done1 ← seed_engine.run.Run.impl.done run
  let run1 ← if done1 = 2#usize
             then kits.show run l
             else ok run
  if done1 = 1#usize
  then kits.cover run1 l
  else ok (core.result.Result.Ok (), run1)

/-- [serac::kits::point]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.point_loop.body
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i := Slice.len planes
    let i1 ← c * i
    let i2 ← i1 / m
    let i3 ← «at» / 64#usize
    let i4 ← i2 + i3
    let i5 ← Slice.index_usize planes i4
    let i6 ← «at» % 64#usize
    let i7 ← i5 >>> i6
    let i8 ← lift (i7 &&& 1#u64)
    let i9 ← lift (UScalar.cast .U8 i8)
    let i10 ← i9 <<< c
    let out1 ← lift (out ||| i10)
    ok (cont (iter1, out1))

/-- [serac::kits::point]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.point_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Slice Std.U64)
  (m : Std.Usize) («at» : Std.Usize) (out : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, out1) => kits.point_loop.body planes m «at» iter1 out1)
    (iter, out)

/-- [serac::kits::point]:
    Source: 'serac/src/kits.rs' -/
@[reducible]
def _root_.serac.kits.point
  (planes : Slice Std.U64) (m : Std.Usize) («at» : Std.Usize) :
  Result Std.U8
  := do
  kits.point_loop { start := 0#usize, «end» := m } planes m «at» 0#u8

/-- [serac::kits::products]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.products_loop.body
  (run : seed_engine.run.Run) (l : kits.Slot) (m : Std.Usize)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U8 64#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize)) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let w ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        seed_engine.program.Wire) l.products a
    let s ← seed_engine.run.Run.bits run w
    let i ← kits.point s m «at»
    let a1 ← Array.update out a i
    ok (cont (iter1, a1))

/-- [serac::kits::products]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.products_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (l : kits.Slot) (m : Std.Usize) («at» : Std.Usize)
  (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, out1) => kits.products_loop.body run l m «at» iter1 out1)
    (iter, out)

/-- [serac::kits::products]:
    Source: 'serac/src/kits.rs' -/
@[reducible]
def _root_.serac.kits.products
  (run : seed_engine.run.Run) (l : kits.Slot) (m : Std.Usize)
  («at» : Std.Usize) (out : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  kits.products_loop { start := 1#usize, «end» := 64#usize } run l m «at» out

/-- [serac::kits::pair]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.pair
  (run : seed_engine.run.Run)
  (wires : (seed_engine.program.Wire × seed_engine.program.Wire))
  (i : Std.Usize) :
  Result (seed_engine.prime.Six × seed_engine.k.K)
  := do
  let (w, w1) := wires
  let s ← seed_engine.run.Run.wide run w
  let i1 ← 6#usize * i
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) s
      { start := i1 }
  let s2 ← seed_engine.prime.Six.of s1
  let s3 ← seed_engine.run.Run.k run w1
  let k ← Slice.index_usize s3 i
  ok (s2, k)

/-- [serac::kits::screen]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.screen_loop.body
  (run : seed_engine.run.Run)
  (first : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (t : Std.Usize) (y : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (kit : items.Kit) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × items.Kit) items.Kit)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kit)
  | some i =>
    let p ← Slice.index_usize first 1#usize
    let p1 ← kits.pair run p y
    let p2 ← Slice.index_usize first 2#usize
    let i1 ← t * y
    let i2 ← i1 + i
    let p3 ← kits.pair run p2 i2
    let v ← alloc.vec.Vec.push kit.factors p3
    ok (cont (iter1, { kit with screens := p1, factors := v }))

/-- [serac::kits::screen]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.screen_loop
  (iter : core.ops.range.Range Std.Usize) (run : seed_engine.run.Run)
  (first : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (t : Std.Usize) (y : Std.Usize) (kit : items.Kit) :
  Result items.Kit
  := do
  loop
    (fun (iter1, kit1) => kits.screen_loop.body run first t y iter1 kit1)
    (iter, kit)

/-- [serac::kits::screen]:
    Source: 'serac/src/kits.rs' -/
@[reducible]
def _root_.serac.kits.screen
  (run : seed_engine.run.Run)
  (first : Slice (seed_engine.program.Wire × seed_engine.program.Wire))
  (t : Std.Usize) (y : Std.Usize) (kit : items.Kit) :
  Result items.Kit
  := do
  kits.screen_loop { start := 0#usize, «end» := t } run first t y kit

/-- [serac::kits::{serac::kits::Batch}::begin]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.begin
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (request : seed_engine.name.Request)
  (p : (Std.U32 × Std.Usize)) (rules : Std.U64) :
  Result (core.result.Result (kits.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  let (signers, count) := p
  let r ←
    kits.Layout.new share.group.profile keys.terms signers request.preparers
      count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (layout, plan) := val
    let b ←
      core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 request.kid
        share.group.kid
    if b
    then ok (core.result.Result.Err seed_engine.Abort.Order)
    else
      if keys.me != share.me
      then ok (core.result.Result.Err seed_engine.Abort.Order)
      else
        if request.outsiders != 0#u32
        then ok (core.result.Result.Err seed_engine.Abort.Order)
        else
          let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
          let r1 ← seed_engine.run.Run.start keys salt request s plan
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (run, out) := val1
            ok (core.result.Result.Ok ({ run, layout }, out))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (kits.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              seed_engine.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (kits.Batch × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      seed_engine.Abort) residual

/-- [serac::kits::{serac::kits::Batch}::start]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.start
  (share : key.Share) (keys : seed_engine.keys.Keys)
  (salt : seed_engine.name.Salt) (request : seed_engine.name.Request)
  (signers : Std.U32) (count : Std.Usize) :
  Result (core.result.Result (kits.Batch × (alloc.vec.Vec Std.U8))
    seed_engine.Abort)
  := do
  kits.Batch.begin share keys salt request (signers, count) 0#u64

/-- [serac::kits::{serac::kits::Batch}::work]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.Batch.work_loop.body
  (v : alloc.vec.Vec kits.Slot) (iter : core.ops.range.Range Std.Usize)
  (r : seed_engine.run.Run) (state : core.result.Result Unit seed_engine.Abort)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × seed_engine.run.Run ×
    (core.result.Result Unit seed_engine.Abort)) (seed_engine.run.Run ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, state))
  | some s =>
    let b ← core.result.Result.is_ok state
    if b
    then
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice kits.Slot) v
          s
      let (state1, r1) ← kits.work r s1
      ok (cont (iter1, r1, state1))
    else ok (cont (iter1, r, state))

/-- [serac::kits::{serac::kits::Batch}::work]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.Batch.work_loop
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec kits.Slot)
  (state : core.result.Result Unit seed_engine.Abort) :
  Result (seed_engine.run.Run × (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, r1, state1) => kits.Batch.work_loop.body v iter1 r1 state1)
    (iter, r, state)

/-- [serac::kits::{serac::kits::Batch}::work]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.work
  (self : kits.Batch) (s : key.Share) :
  Result ((core.result.Result Unit seed_engine.Abort) × kits.Batch)
  := do
  let i := alloc.vec.Vec.len self.layout.slots
  let (r, state) ←
    kits.Batch.work_loop { start := 0#usize, «end» := i } self.run
      self.layout.slots (core.result.Result.Ok ())
  ok (state, { self with run := r })

/-- [serac::kits::{serac::kits::Batch}::checked]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.checked
  (self : kits.Batch) (share : key.Share) :
  Result ((core.result.Result Unit seed_engine.Abort) × kits.Batch)
  := do
  let (result, self1) ← kits.Batch.work self share
  let b ← core.result.Result.is_err result
  if b
  then
    let r ← seed_engine.run.Run.stop self1.run
    ok (result, { self1 with run := r })
  else ok (result, self1)

/-- [serac::kits::{serac::kits::Batch}::step]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.step
  (self : kits.Batch) (share : key.Share) (keys : seed_engine.keys.Keys)
  (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    kits.Batch)
  := do
  let (r, r1) ← seed_engine.run.Run.take self.run keys reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r2, self1) ← kits.Batch.checked { self with run := r1 } share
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

/-- [serac::kits::{serac::kits::Batch}::waits_for_verdict]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.waits_for_verdict (self : kits.Batch) : Result Bool := do
  seed_engine.run.Run.waits_for_verdict self.run

/-- [serac::kits::{serac::kits::Batch}::blinds]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.blinds
  (self : kits.Batch) (t : Std.Usize) : Result items.Blinds := do
  if t = 0#usize
  then items.Blinds.Insts.CoreDefaultDefault.default
  else
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (seed_engine.program.Wire × seed_engine.program.Wire))
        self.layout.first 0#usize
    let (over_p, over_k) ← kits.pair self.run p 0#usize
    ok (over_p, over_k)

/-- [serac::kits::{serac::kits::Batch}::made]: loop body 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop_body]
def _root_.serac.kits.Batch.made_loop.body
  (signers : Std.U32) (preparers : Std.U32) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec kits.Slot)
  (v1 : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  (t : Std.Usize) (terms : seed_engine.keys.Terms) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec items.Kit) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    items.Kit)) (alloc.vec.Vec items.Kit))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some y =>
    let slot ← y % terms.slots
    let «at» ← y / terms.slots
    let s ← seed_engine.prime.Six.Insts.CoreDefaultDefault.default
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice kits.Slot) v
        slot
    let (w, _) := s1.mask
    let s2 ← seed_engine.run.Run.wide r w
    let mask ← Slice.index_usize s2 «at»
    let factors :=
      alloc.vec.Vec.with_capacity (seed_engine.prime.Six × seed_engine.k.K) t
    let a := Array.repeat 64#usize 1#u8
    let out1 ←
      alloc.vec.Vec.push out
        ({
           signers,
           preparers,
           slot,
           mask,
           products := a,
           screens := (s, seed_engine.k.K.ZERO),
           factors
         } : items.Kit)
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice kits.Slot) v
        slot
    let (k, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice items.Kit)
        out1 y
    let a1 ← kits.products r s3 m «at» k.products
    let s4 := alloc.vec.Vec.deref v1
    let out2 := index_mut_back { k with products := a1 }
    let (k1, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice items.Kit)
        out2 y
    let k2 ← kits.screen r s4 t y k1
    let out3 := index_mut_back1 k2
    ok (cont (iter1, out3))

/-- [serac::kits::{serac::kits::Batch}::made]: loop 0:
    Source: 'serac/src/kits.rs' -/
@[rust_loop]
def _root_.serac.kits.Batch.made_loop
  (signers : Std.U32) (preparers : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (r : seed_engine.run.Run)
  (v : alloc.vec.Vec kits.Slot)
  (v1 : alloc.vec.Vec (seed_engine.program.Wire × seed_engine.program.Wire))
  (t : Std.Usize) (terms : seed_engine.keys.Terms) (m : Std.Usize)
  (out : alloc.vec.Vec items.Kit) :
  Result (alloc.vec.Vec items.Kit)
  := do
  loop
    (fun (iter1, out1) => kits.Batch.made_loop.body signers preparers r v v1 t
      terms m iter1 out1)
    (iter, out)

/-- [serac::kits::{serac::kits::Batch}::made]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.made
  (self : kits.Batch) (t : Std.Usize) : Result (alloc.vec.Vec items.Kit) := do
  let p ← seed_engine.run.Run.impl.plan self.run
  let terms ← seed_engine.program.Plan.impl.terms p
  let (signers, preparers) := self.layout.sets
  let s ← seed_engine.keys.Terms.small terms
  let out := alloc.vec.Vec.with_capacity items.Kit self.layout.count
  kits.Batch.made_loop signers preparers
    { start := 0#usize, «end» := self.layout.count } self.run self.layout.slots
    self.layout.first t terms s.m out

/-- [serac::kits::{serac::kits::Batch}::finish]:
    Source: 'serac/src/kits.rs' -/
def _root_.serac.kits.Batch.finish
  (self : kits.Batch) (share : key.Share) (reply : Slice Std.U8) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec
    items.Kit) × items.Blinds) seed_engine.Abort)
  := do
  let (r, r1) ← seed_engine.run.Run.finish self.run reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← alloc.vec.Vec.is_empty Global self.layout.first
    let t ← if b
            then ok 0#usize
            else ok share.group.profile.t
    let v ← kits.Batch.made { self with run := r1 } t
    let b1 ← kits.Batch.blinds { self with run := r1 } t
    ok (core.result.Result.Ok (val, v, b1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec items.Kit) × items.Blinds)
      (core.convert.FromSame seed_engine.Abort) residual

end serac
