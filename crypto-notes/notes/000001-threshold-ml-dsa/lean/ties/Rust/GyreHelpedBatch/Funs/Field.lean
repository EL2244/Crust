-- Written by code/translate.sh from the crate gyre-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GyreHelpedBatch.Types
import Rust.GyreHelpedBatch.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre_helped

variable [X : Streams]

/-- [gyre_helped::field::HALF]
    Source: 'gyre-helped/src/field.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.field.HALF : Std.U32 := 4190209#u32

/-- [gyre_helped::field::chi]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.chi (a : Std.U32) : Result Std.U32 := do
  let i ← mldsa.ring.Q - 1#u32
  let i1 ← i / 2#u32
  field.pow a i1

/-- [gyre_helped::field::low_root]: loop body 0:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.field.low_root_loop.body
  (r : Std.U32) (t : Std.U32) (c : Std.U32) (i : Std.I32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32 × Std.I32) Std.U32)
  := do
  if i < 12#i32
  then
    let c2 ← mldsa.ring.mul c c
    let i1 ← 11#i32 - i
    let i2 ← 1#u32 <<< i1
    let i3 ← field.pow t i2
    let (r1, t1) ←
      if i3 != 1#u32
      then
        do
        let t2 ← mldsa.ring.mul t c2
        let r2 ← mldsa.ring.mul r c
        ok (r2, t2)
      else ok (r, t)
    let i4 ← i + 1#i32
    ok (cont (r1, t1, c2, i4))
  else ok (done r)

/-- [gyre_helped::field::low_root]: loop 0:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop]
def _root_.gyre_helped.field.low_root_loop
  (r : Std.U32) (t : Std.U32) (c : Std.U32) (i : Std.I32) :
  Result Std.U32
  := do
  loop
    (fun (r1, t1, c1, i1) => field.low_root_loop.body r1 t1 c1 i1)
    (r, t, c, i)

/-- [gyre_helped::field::low_root]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.low_root (g : Std.U32) : Result (Option Std.U32) := do
  if g = 0#u32
  then ok (some 0#u32)
  else
    let i ← field.chi g
    if i != 1#u32
    then ok none
    else
      let r ← field.pow g 512#u32
      let t ← field.pow g 1023#u32
      let r1 ← field.low_root_loop r t 1938117#u32 0#i32
      let i1 ← mldsa.ring.Q - 1#u32
      let i2 ← i1 / 2#u32
      if r1 > i2
      then let i3 ← mldsa.ring.Q - r1
           ok (some i3)
      else ok (some r1)

/-- [gyre_helped::field::inverses]: loop body 0:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.field.inverses_loop0.body
  (a : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (running : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) ((alloc.vec.Vec Std.U32) × Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, running))
  | some i =>
    let out1 ← alloc.vec.Vec.push out running
    let i1 ← Slice.index_usize a i
    if i1 != 0#u32
    then
      let i2 ← Slice.index_usize a i
      let running1 ← mldsa.ring.mul running i2
      ok (cont (iter1, out1, running1))
    else ok (cont (iter1, out1, running))

/-- [gyre_helped::field::inverses]: loop 0:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop]
def _root_.gyre_helped.field.inverses_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) (running : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, out1, running1) => field.inverses_loop0.body a iter1 out1
      running1)
    (iter, out, running)

/-- [gyre_helped::field::inverses]: loop body 1:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre_helped.field.inverses_loop1.body
  (a : Slice Std.U32) (out : alloc.vec.Vec Std.U32) (back : Std.U32)
  (j : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × Std.U32 × Std.Usize)
    (alloc.vec.Vec Std.U32))
  := do
  if j > 0#usize
  then
    let j1 ← j - 1#usize
    let i ← Slice.index_usize a j1
    if i = 0#u32
    then
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out j1
      let out1 := index_mut_back 0#u32
      ok (cont (out1, back, j1))
    else
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
          j1
      let i2 ← mldsa.ring.mul i1 back
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
          out j1
      let i3 ← Slice.index_usize a j1
      let back1 ← mldsa.ring.mul back i3
      let out1 := index_mut_back i2
      ok (cont (out1, back1, j1))
  else ok (done out)

/-- [gyre_helped::field::inverses]: loop 1:
    Source: 'gyre-helped/src/field.rs' -/
@[rust_loop]
def _root_.gyre_helped.field.inverses_loop1
  (a : Slice Std.U32) (out : alloc.vec.Vec Std.U32) (back : Std.U32)
  (j : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (out1, back1, j1) => field.inverses_loop1.body a out1 back1 j1)
    (out, back, j)

/-- [gyre_helped::field::inverses]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.inverses (a : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len a
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len a
  let (out1, running) ←
    field.inverses_loop0 { start := 0#usize, «end» := i1 } a out 1#u32
  let back ← field.inverse running
  let j := Slice.len a
  field.inverses_loop1 a out1 back j

/-- [gyre_helped::field::ROOT_MINUS_3]
    Source: 'gyre-helped/src/field.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.field.ROOT_MINUS_3 : Std.U32 := 1898495#u32

/-- [gyre_helped::field::CUBE_ROOT]
    Source: 'gyre-helped/src/field.rs' -/
@[global_simps, irreducible] def _root_.gyre_helped.field.CUBE_ROOT : Std.U32 := 1862315#u32

/-- [gyre_helped::field::cube_root]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.cube_root (g : Std.U32) : Result (Option Std.U32) := do
  if g = 0#u32
  then ok none
  else
    let s ← field.pow g field.CUBE_ROOT
    let i ← mldsa.ring.mul s s
    let i1 ← mldsa.ring.mul i s
    if i1 = g
    then ok (some s)
    else ok none

/-- [gyre_helped::field::is_non_residue]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.is_non_residue (a : Std.U32) : Result Bool := do
  let i ← field.chi a
  let i1 ← mldsa.ring.Q - 1#u32
  ok (i = i1)

/-- [gyre_helped::field::centre]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.centre (x : Std.U32) : Result Std.I64 := do
  let i ← mldsa.ring.Q - 1#u32
  let i1 ← i / 2#u32
  if x > i1
  then
    let i2 ← lift (UScalar.hcast .I64 x)
    let i3 ← lift (UScalar.hcast .I64 mldsa.ring.Q)
    i2 - i3
  else ok (UScalar.hcast .I64 x)

/-- [gyre_helped::field::of_signed]:
    Source: 'gyre-helped/src/field.rs' -/
def _root_.gyre_helped.field.of_signed (x : Std.I64) : Result Std.U32 := do
  let i ← lift (UScalar.hcast .I64 mldsa.ring.Q)
  let r ← x % i
  if r < 0#i64
  then
    let i1 ← lift (UScalar.hcast .I64 mldsa.ring.Q)
    let i2 ← r + i1
    ok (IScalar.hcast .U32 i2)
  else ok (IScalar.hcast .U32 r)

end gyre_helped
