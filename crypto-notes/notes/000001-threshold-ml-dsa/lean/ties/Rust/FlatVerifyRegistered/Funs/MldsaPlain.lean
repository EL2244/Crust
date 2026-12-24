-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Mldsa
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::mldsa::plain::raised]: loop body 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.mldsa.plain.raised_loop.body
  (t1 : Array Std.U32 256#usize) (iter : core.ops.range.Range Std.Usize)
  (t : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some u =>
    let i ← Array.index_usize t1 u
    let i1 ← 8192#u32 * i
    let a ← Array.update t u i1
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::mldsa::plain::raised]: loop 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.mldsa.plain.raised_loop
  (iter : core.ops.range.Range Std.Usize) (t1 : Array Std.U32 256#usize)
  (t : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, t2) => mldsa.plain.raised_loop.body t1 iter1 t2)
    (iter, t)

/-- [aggregate_flat_verify_registered::mldsa::plain::raised]:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
def _root_.aggregate_flat_verify_registered.mldsa.plain.raised
  (t1 : Array Std.U32 256#usize) : Result (Array Std.U32 256#usize) := do
  let t := Array.repeat 256#usize 0#u32
  let t2 ← mldsa.plain.raised_loop { start := 0#usize, «end» := mldsa.N } t1 t
  mldsa.ring.ntt t2

/-- [aggregate_flat_verify_registered::mldsa::plain::entry]: loop body 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.mldsa.plain.entry_loop.body
  (stream : mldsa.keccak.Stream) (a : Array Std.U32 256#usize)
  (b : Array Std.U8 3#usize) (kept : Std.Usize) (drawn : Std.Usize) :
  Result (ControlFlow (mldsa.keccak.Stream × (Array Std.U32 256#usize) × (Array
    Std.U8 3#usize) × Std.Usize × Std.Usize) ((Array Std.U32 256#usize) ×
    Std.Usize))
  := do
  if kept < mldsa.N
  then
    if drawn < mldsa.DRAWS
    then
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut b)
      let (stream1, s1) ← mldsa.keccak.Stream.squeeze stream s
      let b1 := to_slice_mut_back s1
      let i ← Array.index_usize b1 0#usize
      let i1 ← lift (UScalar.cast .U32 i)
      let i2 ← Array.index_usize b1 1#usize
      let i3 ← lift (UScalar.cast .U32 i2)
      let i4 ← 256#u32 * i3
      let i5 ← i1 + i4
      let i6 ← Array.index_usize b1 2#usize
      let i7 ← i6 % 128#u8
      let i8 ← lift (UScalar.cast .U32 i7)
      let i9 ← 65536#u32 * i8
      let z ← i5 + i9
      let (a1, kept1) ←
        if z < fq.Q
        then
          do
          let a2 ← Array.update a kept z
          let kept2 ← kept + 1#usize
          ok (a2, kept2)
        else ok (a, kept)
      let drawn1 ← drawn + 1#usize
      ok (cont (stream1, a1, b1, kept1, drawn1))
    else ok (done (a, kept))
  else ok (done (a, kept))

/-- [aggregate_flat_verify_registered::mldsa::plain::entry]: loop 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.mldsa.plain.entry_loop
  (stream : mldsa.keccak.Stream) (a : Array Std.U32 256#usize)
  (b : Array Std.U8 3#usize) (kept : Std.Usize) (drawn : Std.Usize) :
  Result ((Array Std.U32 256#usize) × Std.Usize)
  := do
  loop
    (fun (stream1, a1, b1, kept1, drawn1) => mldsa.plain.entry_loop.body
      stream1 a1 b1 kept1 drawn1)
    (stream, a, b, kept, drawn)

/-- [aggregate_flat_verify_registered::mldsa::plain::entry]:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
def _root_.aggregate_flat_verify_registered.mldsa.plain.entry
  (rho : Array Std.U8 32#usize) (k : Std.Usize) (m : Std.Usize) :
  Result ((Array Std.U32 256#usize) × Bool)
  := do
  let x ← mldsa.keccak.Xof.shake128
  let s ← lift (Array.to_slice rho)
  let x1 ← mldsa.keccak.Xof.with x s
  let i ← lift (UScalar.cast .U8 m)
  let i1 ← lift (UScalar.cast .U8 k)
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let x2 ← mldsa.keccak.Xof.with x1 s1
  let stream ← mldsa.keccak.Xof.finish x2
  let a := Array.repeat 256#usize 0#u32
  let b := Array.repeat 3#usize 0#u8
  let (a1, kept) ← mldsa.plain.entry_loop stream a b 0#usize 0#usize
  ok (a1, decide (kept = mldsa.N))

/-- [aggregate_flat_verify_registered::mldsa::plain::row]: loop body 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.mldsa.plain.row_loop.body
  (rho : Array Std.U8 32#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (row : Array (Array Std.U32 256#usize) 5#usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize) × Bool) ((Array (Array Std.U32 256#usize) 5#usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (row, whole))
  | some m =>
    let (a, ended) ← mldsa.plain.entry rho k m
    let a1 ← Array.update row m a
    ok (cont (iter1, a1, whole && ended))

/-- [aggregate_flat_verify_registered::mldsa::plain::row]: loop 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.mldsa.plain.row_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 32#usize)
  (k : Std.Usize) (row : Array (Array Std.U32 256#usize) 5#usize)
  (whole : Bool) :
  Result ((Array (Array Std.U32 256#usize) 5#usize) × Bool)
  := do
  loop
    (fun (iter1, row1, whole1) => mldsa.plain.row_loop.body rho k iter1 row1
      whole1)
    (iter, row, whole)

/-- [aggregate_flat_verify_registered::mldsa::plain::row]:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
def _root_.aggregate_flat_verify_registered.mldsa.plain.row
  (rho : Array Std.U8 32#usize) (k : Std.Usize) :
  Result ((Array (Array Std.U32 256#usize) 5#usize) × Bool)
  := do
  let a := Array.repeat 256#usize 0#u32
  let row := Array.repeat 5#usize a
  mldsa.plain.row_loop { start := 0#usize, «end» := mldsa.L } rho k row true

/-- [aggregate_flat_verify_registered::mldsa::plain::expand_matrix]: loop body 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.mldsa.plain.expand_matrix_loop.body
  (rho : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (a : Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize) (whole : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array (Array
    Std.U32 256#usize) 5#usize) 6#usize) × Bool) ((Array (Array (Array Std.U32
    256#usize) 5#usize) 6#usize) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, whole))
  | some k =>
    let (r, ended) ← mldsa.plain.row rho k
    let a1 ← Array.update a k r
    ok (cont (iter1, a1, whole && ended))

/-- [aggregate_flat_verify_registered::mldsa::plain::expand_matrix]: loop 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.mldsa.plain.expand_matrix_loop
  (iter : core.ops.range.Range Std.Usize) (rho : Array Std.U8 32#usize)
  (a : Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize) (whole : Bool)
  :
  Result ((Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize) × Bool)
  := do
  loop
    (fun (iter1, a1, whole1) => mldsa.plain.expand_matrix_loop.body rho iter1
      a1 whole1)
    (iter, a, whole)

/-- [aggregate_flat_verify_registered::mldsa::plain::expand_matrix]:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
def _root_.aggregate_flat_verify_registered.mldsa.plain.expand_matrix
  (rho : Array Std.U8 32#usize) :
  Result (Option (Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize))
  := do
  let a := Array.repeat 256#usize 0#u32
  let a1 := Array.repeat 5#usize a
  let a2 := Array.repeat 6#usize a1
  let (a3, whole) ←
    mldsa.plain.expand_matrix_loop { start := 0#usize, «end» := mldsa.K } rho
      a2 true
  if whole
  then ok (some a3)
  else ok none

/-- [aggregate_flat_verify_registered::mldsa::plain::expand_key]: loop body 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.mldsa.plain.expand_key_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (Array (Array Std.U32 256#usize) 6#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let a ← Array.index_usize t k
    let a1 ← mldsa.plain.raised a
    let a2 ← Array.update t k a1
    ok (cont (iter1, a2))

/-- [aggregate_flat_verify_registered::mldsa::plain::expand_key]: loop 0:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.mldsa.plain.expand_key_loop
  (iter : core.ops.range.Range Std.Usize)
  (t : Array (Array Std.U32 256#usize) 6#usize) :
  Result (Array (Array Std.U32 256#usize) 6#usize)
  := do
  loop
    (fun (iter1, t1) => mldsa.plain.expand_key_loop.body iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_registered::mldsa::plain::expand_key]:
    Source: 'aggregate/flat-verify/src/mldsa/plain.rs' -/
def _root_.aggregate_flat_verify_registered.mldsa.plain.expand_key
  (pk : Array Std.U8 1952#usize) :
  Result (Option ((Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize) ×
    (Array (Array Std.U32 256#usize) 6#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let t := Array.repeat 6#usize a
  let s ← lift (Array.to_slice pk)
  let (s1, to_slice_mut_back) ← lift (Array.to_slice_mut t)
  let (rho, s2) ← mldsa.encode.pk_decode mldsa.params.Set.MlDsa65 s s1
  let o ← mldsa.plain.expand_matrix rho
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t1 := to_slice_mut_back s2
    let t2 ←
      mldsa.plain.expand_key_loop { start := 0#usize, «end» := mldsa.K } t1
    ok (some (val, t2))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((Array (Array (Array Std.U32 256#usize) 5#usize) 6#usize) × (Array
      (Array Std.U32 256#usize) 6#usize)) residual

end aggregate_flat_verify_registered
