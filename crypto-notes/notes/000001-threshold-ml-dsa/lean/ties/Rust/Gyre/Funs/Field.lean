-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::field::{gyre::field::Shares}::with_room]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.Shares.with_room (n : Std.Usize) : Result field.Shares := do
  let v := alloc.vec.Vec.with_capacity Std.U32 n
  ok v

/-- [gyre::field::{impl core::ops::drop::Drop for gyre::field::Shares}::drop]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.Shares.Insts.CoreOpsDropDrop.drop
  (self : field.Shares) : Result field.Shares := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes) self
  ok v

/-- [gyre::field::pow]: loop body 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.pow_loop.body
  (result : Std.U32) (base : Std.U32) (rest : Std.U32) :
  Result (ControlFlow (Std.U32 × Std.U32 × Std.U32) Std.U32)
  := do
  if rest > 0#u32
  then
    let i ← rest % 2#u32
    let result1 ← if i = 1#u32
                  then mldsa.ring.mul result base
                  else ok result
    let base1 ← mldsa.ring.mul base base
    let rest1 ← rest / 2#u32
    ok (cont (result1, base1, rest1))
  else ok (done result)

/-- [gyre::field::pow]: loop 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.pow_loop
  (result : Std.U32) (base : Std.U32) (rest : Std.U32) : Result Std.U32 := do
  loop
    (fun (result1, base1, rest1) => field.pow_loop.body result1 base1 rest1)
    (result, base, rest)

/-- [gyre::field::pow]:
    Source: 'gyre/src/field.rs' -/
@[reducible]
def _root_.gyre.field.pow (a : Std.U32) (e : Std.U32) : Result Std.U32 := do
  field.pow_loop 1#u32 a e

/-- [gyre::field::inverse]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.inverse (a : Std.U32) : Result Std.U32 := do
  let i ← mldsa.ring.Q - 2#u32
  field.pow a i

/-- [gyre::field::{gyre::field::Shares}::zeros]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.Shares.zeros (n : Std.Usize) : Result field.Shares := do
  let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 n
  ok v

/-- [gyre::field::inverses]: loop body 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.inverses_loop0.body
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
    let running1 ← mldsa.ring.mul running i1
    ok (cont (iter1, out1, running1))

/-- [gyre::field::inverses]: loop 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.inverses_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) (running : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Std.U32)
  := do
  loop
    (fun (iter1, out1, running1) => field.inverses_loop0.body a iter1 out1
      running1)
    (iter, out, running)

/-- [gyre::field::inverses]: loop body 1:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.inverses_loop1.body
  (a : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (back : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Std.U32) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i := Slice.len a
    let i1 ← i - 1#usize
    let i2 ← i1 - j
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out
        i2
    let i4 ← mldsa.ring.mul i3 back
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i2
    let i5 ← Slice.index_usize a i2
    let back1 ← mldsa.ring.mul back i5
    let out1 := index_mut_back i4
    ok (cont (iter1, out1, back1))

/-- [gyre::field::inverses]: loop 1:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.inverses_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U32)
  (out : alloc.vec.Vec Std.U32) (back : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1, back1) => field.inverses_loop1.body a iter1 out1 back1)
    (iter, out, back)

/-- [gyre::field::inverses]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.inverses (a : Slice Std.U32) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len a
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len a
  let (out1, running) ←
    field.inverses_loop0 { start := 0#usize, «end» := i1 } a out 1#u32
  let back ← field.inverse running
  let i2 := Slice.len a
  field.inverses_loop1 { start := 0#usize, «end» := i2 } a out1 back

/-- [gyre::field::lanes_mul]: loop body 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.lanes_mul_loop.body
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Array.index_usize a j
    let i1 ← Array.index_usize b j
    let i2 ← mldsa.ring.mul i i1
    let a1 ← Array.update out j i2
    ok (cont (iter1, a1))

/-- [gyre::field::lanes_mul]: loop 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.lanes_mul_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 16#usize)
  (b : Array Std.U32 16#usize) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => field.lanes_mul_loop.body a b iter1 out1)
    (iter, out)

/-- [gyre::field::lanes_mul]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.lanes_mul
  (a : Array Std.U32 16#usize) (b : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  let out := Array.repeat 16#usize 0#u32
  field.lanes_mul_loop { start := 0#usize, «end» := 16#usize } a b out

/-- [gyre::field::lanes_square]: loop body 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.lanes_square_loop.body
  (iter : core.ops.range.Range Std.U32) (out : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done out)
  | some _ => let out1 ← field.lanes_mul out out
              ok (cont (iter1, out1))

/-- [gyre::field::lanes_square]: loop 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.lanes_square_loop
  (iter : core.ops.range.Range Std.U32) (out : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, out1) => field.lanes_square_loop.body iter1 out1)
    (iter, out)

/-- [gyre::field::lanes_square]:
    Source: 'gyre/src/field.rs' -/
@[reducible]
def _root_.gyre.field.lanes_square
  (a : Array Std.U32 16#usize) (k : Std.U32) :
  Result (Array Std.U32 16#usize)
  := do
  field.lanes_square_loop { start := 0#u32, «end» := k } a

/-- [gyre::field::lanes_root]: loop body 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.lanes_root_loop0.body
  (g : Array Std.U32 16#usize) (iter : core.ops.range.Range Std.I32)
  (w : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.I32) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepI32 iter
  match o with
  | none => ok (done w)
  | some _ =>
    let a ← field.lanes_mul w w
    let w1 ← field.lanes_mul a g
    ok (cont (iter1, w1))

/-- [gyre::field::lanes_root]: loop 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.lanes_root_loop0
  (iter : core.ops.range.Range Std.I32) (g : Array Std.U32 16#usize)
  (w : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, w1) => field.lanes_root_loop0.body g iter1 w1)
    (iter, w)

/-- [gyre::field::lanes_root]: loop body 2:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.lanes_root_loop1_loop0.body
  (c : Std.U32) (c2 : Std.U32) (test : Array Std.U32 16#usize)
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U32 16#usize)
  (t : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize) × (Array Std.U32 16#usize)) ((Array Std.U32 16#usize) × (Array
    Std.U32 16#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (r, t))
  | some j =>
    let i ← Array.index_usize t j
    let i1 ← Array.index_usize test j
    let c21 ← if i1 = 1#u32
              then ok 1#u32
              else ok c2
    let i2 ← mldsa.ring.mul i c21
    let a ← Array.update t j i2
    let i3 ← Array.index_usize r j
    let i4 ← Array.index_usize test j
    let c1 ← if i4 = 1#u32
             then ok 1#u32
             else ok c
    let i5 ← mldsa.ring.mul i3 c1
    let a1 ← Array.update r j i5
    ok (cont (iter1, a1, a))

/-- [gyre::field::lanes_root]: loop 2:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.lanes_root_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U32 16#usize)
  (t : Array Std.U32 16#usize) (c : Std.U32) (c2 : Std.U32)
  (test : Array Std.U32 16#usize) :
  Result ((Array Std.U32 16#usize) × (Array Std.U32 16#usize))
  := do
  loop
    (fun (iter1, r1, t1) => field.lanes_root_loop1_loop0.body c c2 test iter1
      r1 t1)
    (iter, r, t)

/-- [gyre::field::lanes_root]: loop body 1:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.lanes_root_loop1.body
  (iter : core.ops.range.Range Std.U32) (r : Array Std.U32 16#usize)
  (t : Array Std.U32 16#usize) (c : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.U32) × (Array Std.U32
    16#usize) × (Array Std.U32 16#usize) × Std.U32) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU32 iter
  match o with
  | none => ok (done r)
  | some i =>
    let c2 ← mldsa.ring.mul c c
    let i1 ← 11#u32 - i
    let test ← field.lanes_square t i1
    let (r1, t1) ←
      field.lanes_root_loop1_loop0 { start := 0#usize, «end» := 16#usize } r t
        c c2 test
    ok (cont (iter1, r1, t1, c2))

/-- [gyre::field::lanes_root]: loop 1:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.lanes_root_loop1
  (iter : core.ops.range.Range Std.U32) (r : Array Std.U32 16#usize)
  (t : Array Std.U32 16#usize) (c : Std.U32) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, r1, t1, c1) => field.lanes_root_loop1.body iter1 r1 t1 c1)
    (iter, r, t, c)

/-- [gyre::field::lanes_root]: loop body 3:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.lanes_root_loop2.body
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done r)
  | some j =>
    let i ← Array.index_usize r j
    let i1 ← mldsa.ring.Q - 1#u32
    let i2 ← i1 / 2#u32
    let i3 ←
      if i > i2
      then do
           let i4 ← Array.index_usize r j
           mldsa.ring.Q - i4
      else Array.index_usize r j
    let a ← Array.update r j i3
    ok (cont (iter1, a))

/-- [gyre::field::lanes_root]: loop 3:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.lanes_root_loop2
  (iter : core.ops.range.Range Std.Usize) (r : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, r1) => field.lanes_root_loop2.body iter1 r1)
    (iter, r)

/-- [gyre::field::lanes_root]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.lanes_root
  (g : Array Std.U32 16#usize) : Result (Array Std.U32 16#usize) := do
  let w ← field.lanes_root_loop0 { start := 0#i32, «end» := 8#i32 } g g
  let r ← field.lanes_mul w g
  let t ← field.lanes_mul w r
  let r1 ←
    field.lanes_root_loop1 { start := 0#u32, «end» := 12#u32 } r t 1938117#u32
  field.lanes_root_loop2 { start := 0#usize, «end» := 16#usize } r1

/-- [gyre::field::roots]: loop body 1:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.roots_loop0_loop0.body
  (v : Slice Std.U32) (n : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (g : Array Std.U32 16#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    16#usize)) (Array Std.U32 16#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some j =>
    let i ← 16#usize * b
    let i1 ← i + j
    if i1 < n
    then
      let i2 ← 16#usize * b
      let i3 ← i2 + j
      let i4 ← Slice.index_usize v i3
      let a ← Array.update g j i4
      ok (cont (iter1, a))
    else ok (cont (iter1, g))

/-- [gyre::field::roots]: loop 1:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.roots_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (n : Std.Usize)
  (b : Std.Usize) (g : Array Std.U32 16#usize) :
  Result (Array Std.U32 16#usize)
  := do
  loop
    (fun (iter1, g1) => field.roots_loop0_loop0.body v n b iter1 g1)
    (iter, g)

/-- [gyre::field::roots]: loop body 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop_body]
def _root_.gyre.field.roots_loop0.body
  (v : Slice Std.U32) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let g := Array.repeat 16#usize 0#u32
    let g1 ←
      field.roots_loop0_loop0 { start := 0#usize, «end» := 16#usize } v n b g
    let a ← field.lanes_root g1
    let s ← lift (Array.to_slice a)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 out s
    ok (cont (iter1, out1))

/-- [gyre::field::roots]: loop 0:
    Source: 'gyre/src/field.rs' -/
@[rust_loop]
def _root_.gyre.field.roots_loop0
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32) (n : Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => field.roots_loop0.body v n iter1 out1)
    (iter, out)

/-- [gyre::field::roots]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.roots
  (v : Slice Std.U32) (n : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i ← n + 16#usize
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 ← core.num.Usize.div_ceil n 16#usize
  field.roots_loop0 { start := 0#usize, «end» := i1 } v n out

/-- [gyre::field::HALF]
    Source: 'gyre/src/field.rs' -/
@[global_simps, irreducible] def _root_.gyre.field.HALF : Std.U32 := 4190209#u32

/-- [gyre::field::inverse_cube_root]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.inverse_cube_root (g : Std.U32) : Result (Option Std.U32) := do
  let i ← mldsa.ring.Q - 1#u32
  let i1 ← i - 1862315#u32
  let r ← field.pow g i1
  let i2 ← mldsa.ring.mul r r
  let i3 ← mldsa.ring.mul r g
  let i4 ← mldsa.ring.mul i2 i3
  if i4 = 1#u32
  then ok (some r)
  else ok none

/-- [gyre::field::is_non_residue]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.is_non_residue (a : Std.U32) : Result Bool := do
  let i ← mldsa.ring.Q - 1#u32
  let i1 ← i / 2#u32
  let i2 ← field.pow a i1
  let i3 ← mldsa.ring.Q - 1#u32
  ok (i2 = i3)

/-- [gyre::field::{gyre::field::Shares}::copy]:
    Source: 'gyre/src/field.rs' -/
def _root_.gyre.field.Shares.copy (self : field.Shares) : Result field.Shares := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self
  ok v

/-- Trait implementation: [gyre::field::{impl core::ops::drop::Drop for gyre::field::Shares}]
    Source: 'gyre/src/field.rs' -/
@[reducible]
def _root_.gyre.field.Shares.Insts.CoreOpsDropDrop : core.ops.drop.Drop field.Shares := {
  drop := field.Shares.Insts.CoreOpsDropDrop.drop
}

end gyre
