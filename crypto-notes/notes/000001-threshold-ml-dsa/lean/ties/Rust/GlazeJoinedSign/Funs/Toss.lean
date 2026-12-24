-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedSign.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::toss::context]:
    Source: 'glaze/joined/src/toss.rs' -/
def _root_.glaze_joined.toss.context
  (sid : Array Std.U8 64#usize) (party : Std.Usize) (block : Std.U32) :
  Result (Array Std.U8 70#usize)
  := do
  let out := Array.repeat 70#usize 0#u8
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) out
      { «end» := 64#usize }
  let s1 ← lift (Array.to_slice sid)
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  let out1 := index_mut_back s2
  let (s3, index_mut_back1) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out1
      { start := 64#usize, «end» := 66#usize }
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s4 ← lift (Array.to_slice a)
  let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
  let out2 := index_mut_back1 s5
  let (s6, index_mut_back2) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out2
      { start := 66#usize }
  let a1 ← lift (core.num.U32.to_le_bytes block)
  let s7 ← lift (Array.to_slice a1)
  let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
  ok (index_mut_back2 s8)

/-- [glaze_joined::toss::shifts]:
    Source: 'glaze/joined/src/toss.rs' -/
def _root_.glaze_joined.toss.shifts
  (toss1 : Array Std.U8 64#usize) (party : Std.Usize) (attempt : Std.Usize) :
  Result (Array Std.U8 2#usize)
  := do
  let i ← lift (UScalar.cast .U16 party)
  let party1 ← lift (core.num.U16.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U32 attempt)
  let attempt1 ← lift (core.num.U32.to_le_bytes i1)
  let b := Array.repeat 2#usize 0#u8
  let s ← lift (Array.to_slice toss1)
  let s1 ← lift (Array.to_slice party1)
  let s2 ← lift (Array.to_slice attempt1)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/shifts") s3
  let (s4, to_slice_mut_back) ← lift (Array.to_slice_mut b)
  let (_, s5) ← glaze.draw.Draw.fill d s4
  let b1 := to_slice_mut_back s5
  let i2 ← Array.index_usize b1 0#usize
  let i3 ← lift (i2 &&& 31#u8)
  let i4 ← Array.index_usize b1 1#usize
  let i5 ← lift (i4 &&& 31#u8)
  ok (Array.make 2#usize [ i3, i5 ])

/-- [glaze_joined::toss::upsilon]: loop body 1:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.toss.upsilon_loop0_loop0.body
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 128#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array (Array glaze_proof.field.Fp 128#usize) 4#usize)) (glaze.draw.Draw ×
    (Array (Array glaze_proof.field.Fp 128#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some i =>
    let i1 ← glaze.params.P
    let (i2, d1) ← glaze.draw.Draw.below d i1
    let f ← glaze_proof.field.Fp.new i2
    let (a, index_mut_back) ← Array.index_mut_usize out j
    let a1 ← Array.update a i f
    let a2 := index_mut_back a1
    ok (cont (iter1, d1, a2))

/-- [glaze_joined::toss::upsilon]: loop 1:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop]
def _root_.glaze_joined.toss.upsilon_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 128#usize) 4#usize) (j : Std.Usize)
  :
  Result (glaze.draw.Draw × (Array (Array glaze_proof.field.Fp 128#usize)
    4#usize))
  := do
  loop
    (fun (iter1, d1, out1) => toss.upsilon_loop0_loop0.body j iter1 d1 out1)
    (iter, d, out)

/-- [glaze_joined::toss::upsilon]: loop body 0:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.toss.upsilon_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 128#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array (Array glaze_proof.field.Fp 128#usize) 4#usize)) (Array (Array
    glaze_proof.field.Fp 128#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let (d1, out1) ←
      toss.upsilon_loop0_loop0 { start := 0#usize, «end» := 128#usize } d out j
    ok (cont (iter1, d1, out1))

/-- [glaze_joined::toss::upsilon]: loop 0:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop]
def _root_.glaze_joined.toss.upsilon_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 128#usize) 4#usize) :
  Result (Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  := do
  loop
    (fun (iter1, d1, out1) => toss.upsilon_loop0.body iter1 d1 out1)
    (iter, d, out)

/-- [glaze_joined::toss::upsilon]:
    Source: 'glaze/joined/src/toss.rs' -/
def _root_.glaze_joined.toss.upsilon
  (toss1 : Array Std.U8 64#usize) (party : Std.Usize) :
  Result (Array (Array glaze_proof.field.Fp 128#usize) 4#usize)
  := do
  let s ← lift (Array.to_slice toss1)
  let i ← lift (UScalar.cast .U16 party)
  let a ← lift (core.num.U16.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/tie") s2
  let a1 := Array.repeat 128#usize glaze_proof.field.Fp.ZERO
  let out := Array.repeat 4#usize a1
  toss.upsilon_loop0 { start := 0#usize, «end» := 4#usize } d out

/-- [glaze_joined::toss::lambda]: loop body 1:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.toss.lambda_loop0_loop0.body
  (p : Std.Usize) (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array (Array glaze_proof.field.Fp 4#usize) 4#usize)) (glaze.draw.Draw ×
    (Array (Array glaze_proof.field.Fp 4#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some j =>
    let i ← glaze.params.P
    let (i1, d1) ← glaze.draw.Draw.below d i
    let f ← glaze_proof.field.Fp.new i1
    let (a, index_mut_back) ← Array.index_mut_usize out p
    let a1 ← Array.update a j f
    let a2 := index_mut_back a1
    ok (cont (iter1, d1, a2))

/-- [glaze_joined::toss::lambda]: loop 1:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop]
def _root_.glaze_joined.toss.lambda_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) (p : Std.Usize) :
  Result (glaze.draw.Draw × (Array (Array glaze_proof.field.Fp 4#usize)
    4#usize))
  := do
  loop
    (fun (iter1, d1, out1) => toss.lambda_loop0_loop0.body p iter1 d1 out1)
    (iter, d, out)

/-- [glaze_joined::toss::lambda]: loop body 0:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.toss.lambda_loop0.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (Array (Array glaze_proof.field.Fp 4#usize) 4#usize)) (Array (Array
    glaze_proof.field.Fp 4#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let (d1, out1) ←
      toss.lambda_loop0_loop0 { start := 0#usize, «end» := 4#usize } d out p
    ok (cont (iter1, d1, out1))

/-- [glaze_joined::toss::lambda]: loop 0:
    Source: 'glaze/joined/src/toss.rs' -/
@[rust_loop]
def _root_.glaze_joined.toss.lambda_loop0
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (out : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) :
  Result (Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  := do
  loop
    (fun (iter1, d1, out1) => toss.lambda_loop0.body iter1 d1 out1)
    (iter, d, out)

/-- [glaze_joined::toss::lambda]:
    Source: 'glaze/joined/src/toss.rs' -/
def _root_.glaze_joined.toss.lambda
  (toss1 : Array Std.U8 64#usize) :
  Result (Array (Array glaze_proof.field.Fp 4#usize) 4#usize)
  := do
  let s ← lift (Array.to_slice toss1)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/link") s1
  let a := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
  let out := Array.repeat 4#usize a
  toss.lambda_loop0 { start := 0#usize, «end» := 4#usize } d out

end glaze_joined
