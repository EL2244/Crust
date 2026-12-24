-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Rime.Types
import Rust.Rime.Ext
import Rust.Rime.Funs.Frame
import Rust.Rime.Funs.Wipe
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : Ext]

/-- [rime::gate::PASS]
    Source: 'rime/src/gate.rs' -/
@[global_simps, irreducible] def _root_.rime.gate.PASS : Std.Usize := 80#usize

/-- [rime::gate::GATE]
    Source: 'rime/src/gate.rs' -/
@[global_simps, irreducible] def _root_.rime.gate.GATE : Std.Usize := 48#usize

/-- [rime::gate::put_tags]: loop body 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop_body]
def _root_.rime.gate.put_tags_loop.body
  (value : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← gate.PASS * a
    let i1 ← gate.GATE + i
    let i2 ← gate.PASS * a
    let i3 ← gate.GATE + i2
    let i4 ← i3 + 32#usize
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) value { start := i1, «end» := i4 }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::gate::put_tags]: loop 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop]
def _root_.rime.gate.put_tags_loop
  (iter : core.ops.range.Range Std.Usize) (value : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => gate.put_tags_loop.body value iter1 out1)
    (iter, out)

/-- [rime::gate::put_tags]:
    Source: 'rime/src/gate.rs' -/
@[reducible]
def _root_.rime.gate.put_tags
  (value : Slice Std.U8) (count : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  gate.put_tags_loop { start := 0#usize, «end» := count } value out

/-- [rime::gate::remove_gate]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.remove_gate
  (value : Slice Std.U8) (l : Std.Usize) (m : Std.Usize) (sd : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  if l != m
  then
    let i ← lift (core.convert.num.FromUsizeBool.from (m < l))
    let i1 ← m + i
    let i2 ← gate.PASS * i1
    let «end» ← gate.GATE + i2
    let i3 ← «end» - gate.GATE
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) value { start := i3, «end» }
    wipe.xor sd s
  else ok sd

/-- [rime::gate::clear_seed]: loop body 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop_body]
def _root_.rime.gate.clear_seed_loop.body
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sd : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sd)
  | some l =>
    let v ← Slice.index_usize values l
    let s := alloc.vec.Vec.deref v
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sd)
    let s2 ← gate.remove_gate s l m s1
    let sd1 := deref_mut_back s2
    ok (cont (iter1, sd1))

/-- [rime::gate::clear_seed]: loop 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop]
def _root_.rime.gate.clear_seed_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize)
  (sd : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, sd1) => gate.clear_seed_loop.body values m iter1 sd1)
    (iter, sd)

/-- [rime::gate::clear_seed]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.clear_seed
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← Slice.index_usize values m
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := gate.GATE }
  let sd ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i := Slice.len values
  gate.clear_seed_loop { start := 0#usize, «end» := i } values m sd

/-- [rime::gate::clear_value]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.clear_value
  (values : Slice (alloc.vec.Vec Std.U8)) (m : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out ← gate.clear_seed values m
  let v ← Slice.index_usize values m
  let s := alloc.vec.Vec.deref v
  let i := Slice.len values
  let i1 ← i - 1#usize
  gate.put_tags s i1 out

/-- [rime::gate::clear_values]: loop body 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop_body]
def _root_.rime.gate.clear_values_loop.body
  (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let v ← gate.clear_value values m
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [rime::gate::clear_values]: loop 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop]
def _root_.rime.gate.clear_values_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => gate.clear_values_loop.body values iter1 out1)
    (iter, out)

/-- [rime::gate::clear_values]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.clear_values
  (values : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len values
  gate.clear_values_loop { start := 0#usize, «end» := i } values
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))

/-- [rime::gate::gated_len]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.gated_len (t : Std.Usize) : Result Std.Usize := do
  let i ← t - 1#usize
  let i1 ← gate.PASS * i
  gate.GATE + i1

/-- [rime::gate::misfit]: loop body 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop_body]
def _root_.rime.gate.misfit_loop.body
  (members : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some m =>
    let v ← Slice.index_usize values m
    let i := alloc.vec.Vec.len v
    let i1 := Slice.len values
    let i2 ← gate.gated_len i1
    if (bad = 0#u16) && (i != i2)
    then let bad1 ← Slice.index_usize members m
         ok (cont (iter1, bad1))
    else ok (cont (iter1, bad))

/-- [rime::gate::misfit]: loop 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop]
def _root_.rime.gate.misfit_loop
  (iter : core.ops.range.Range Std.Usize) (members : Slice Std.U16)
  (values : Slice (alloc.vec.Vec Std.U8)) (bad : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, bad1) => gate.misfit_loop.body members values iter1 bad1)
    (iter, bad)

/-- [rime::gate::misfit]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.misfit
  (members : Slice Std.U16) (values : Slice (alloc.vec.Vec Std.U8)) :
  Result Std.U16
  := do
  let i := Slice.len values
  gate.misfit_loop { start := 0#usize, «end» := i } members values 0#u16

/-- [rime::gate::dealers_below]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.dealers_below
  (row : params.Row) (j : Std.U16) : Result Std.Usize := do
  if row.bound
  then
    let i ← j - 1#u16
    let i1 ← core.cmp.Ord.min.trait_default core.cmp.OrdU16 i row.t
    ok (core.convert.num.FromUsizeU16.from i1)
  else ok 0#usize

/-- [rime::gate::pair_gate]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.pair_gate
  (links : Slice Std.U8) (m : Std.Usize) (view : Array Std.U8 64#usize) :
  Result (wipe.Wiped (Array Std.U8 48#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 4#usize [ 111#u8, 112#u8, 101#u8, 110#u8 ]))
  let f ← frame.hk s
  let i ← 64#usize * m
  let i1 ← 64#usize * m
  let i2 ← i1 + 64#usize
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) links { start := i, «end» := i2 }
  let f1 ← frame.Framed.part f s1
  let s2 ← lift (Array.to_slice view)
  let f2 ← frame.Framed.part f1 s2
  frame.Framed.secret 48#usize f2

/-- [rime::gate::add_gates]: loop body 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop_body]
def _root_.rime.gate.add_gates_loop.body
  (links : Slice Std.U8) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (opening : Slice Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U8))
    (Slice Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opening)
  | some m =>
    let w ← gate.pair_gate links m view
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let opening1 ← wipe.xor opening s
    ok (cont (iter1, opening1))

/-- [rime::gate::add_gates]: loop 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop]
def _root_.rime.gate.add_gates_loop
  (iter : core.ops.range.Range Std.Usize) (links : Slice Std.U8)
  (view : Array Std.U8 64#usize) (opening : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  loop
    (fun (iter1, opening1) => gate.add_gates_loop.body links view iter1
      opening1)
    (iter, opening)

/-- [rime::gate::add_gates]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.add_gates
  (links : Slice Std.U8) (view : Array Std.U8 64#usize)
  (opening : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let i := Slice.len links
  let i1 ← i / 64#usize
  gate.add_gates_loop { start := 0#usize, «end» := i1 } links view opening

/-- [rime::gate::list_gates]: loop body 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop_body]
def _root_.rime.gate.list_gates_loop.body
  (links : Slice Std.U8) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some m =>
    let w ← gate.pair_gate links m view
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime::gate::list_gates]: loop 0:
    Source: 'rime/src/gate.rs' -/
@[rust_loop]
def _root_.rime.gate.list_gates_loop
  (iter : core.ops.range.Range Std.Usize) (links : Slice Std.U8)
  (view : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => gate.list_gates_loop.body links view iter1 out1)
    (iter, out)

/-- [rime::gate::list_gates]:
    Source: 'rime/src/gate.rs' -/
@[reducible]
def _root_.rime.gate.list_gates
  (links : Slice Std.U8) (count : Std.Usize) (view : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  gate.list_gates_loop { start := 0#usize, «end» := count } links view
    (alloc.vec.Vec.new Std.U8)

/-- [rime::gate::clear_other]:
    Source: 'rime/src/gate.rs' -/
def _root_.rime.gate.clear_other
  (other : Slice Std.U8) (mine : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) other { «end» := gate.PASS }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) out { «end» := gate.GATE }
  let i := Slice.len mine
  let i1 ← i - gate.GATE
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) mine
      { start := i1 }
  let s3 ← wipe.xor s1 s2
  ok (index_mut_back s3)

end rime
