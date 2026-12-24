-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Freshet.Types
import Rust.Freshet.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

variable [X : Ext]

/-- [freshet::setting::{freshet::setting::Setting}::list_len]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.list_len
  (self : setting.Setting) (count : Std.Usize) : Result Std.Usize := do
  let i ← self.n + 7#usize
  let i1 ← i / 8#usize
  let i2 ← 2#usize + i1
  let i3 ← nilas.suite.SIG_LEN * count
  i2 + i3

/-- [freshet::setting::{freshet::setting::Setting}::inverse_gap]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.inverse_gap
  (self : setting.Setting) (a : Std.U32) (b : Std.U32) : Result Std.U32 := do
  if a > b
  then
    let i ← a - b
    let i1 ← lift (UScalar.cast .Usize i)
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
      self.inverses i1
  else
    let i ← b - a
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        self.inverses i1
    mldsa.ring.sub 0#u32 i2

/-- [freshet::setting::POLY_LEN]
    Source: 'freshet/src/setting.rs' -/
@[global_simps, irreducible] def _root_.freshet.setting.POLY_LEN : Std.Usize := 736#usize

/-- [freshet::setting::{freshet::setting::Setting}::share_len]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.share_len (self : setting.Setting) : Result Std.Usize := do
  setting.POLY_LEN * self.groups

/-- [freshet::setting::{freshet::setting::Setting}::row_len]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.row_len (self : setting.Setting) : Result Std.Usize := do
  let i ← self.f + 1#usize
  quorum_lock.field.BYTES * i

/-- [freshet::setting::SPICE_LEN]
    Source: 'freshet/src/setting.rs' -/
@[global_simps, irreducible] def _root_.freshet.setting.SPICE_LEN : Std.Usize := 16#usize

/-- [freshet::setting::TAG_LEN]
    Source: 'freshet/src/setting.rs' -/
@[global_simps, irreducible] def _root_.freshet.setting.TAG_LEN : Std.Usize := 10#usize

/-- [freshet::setting::{freshet::setting::Setting}::second_len]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.second_len
  (self : setting.Setting) : Result Std.Usize := do
  let i ← 24#usize + setting.SPICE_LEN
  let i1 ← setting.Setting.row_len self
  let i2 ← i + i1
  let i3 ← setting.TAG_LEN * self.n
  let i4 ← i2 + i3
  let i5 ← setting.Setting.share_len self
  i4 + i5

/-- [freshet::setting::{freshet::setting::Setting}::weight]: loop body 0:
    Source: 'freshet/src/setting.rs' -/
@[rust_loop_body]
def _root_.freshet.setting.Setting.weight_loop.body
  (self : setting.Setting) (points : Slice Std.U32) (j : Std.Usize)
  («at» : Std.U32) (iter : core.ops.range.Range Std.Usize) (w : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some k =>
    if k != j
    then
      let i ← Slice.index_usize points k
      let i1 ← mldsa.ring.sub «at» i
      let i2 ← mldsa.ring.mul w i1
      let i3 ← Slice.index_usize points j
      let i4 ← Slice.index_usize points k
      let i5 ← setting.Setting.inverse_gap self i3 i4
      let w1 ← mldsa.ring.mul i2 i5
      ok (cont (iter1, w1))
    else ok (cont (iter1, w))

/-- [freshet::setting::{freshet::setting::Setting}::weight]: loop 0:
    Source: 'freshet/src/setting.rs' -/
@[rust_loop]
def _root_.freshet.setting.Setting.weight_loop
  (iter : core.ops.range.Range Std.Usize) (self : setting.Setting)
  (points : Slice Std.U32) (j : Std.Usize) («at» : Std.U32) (w : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, w1) => setting.Setting.weight_loop.body self points j «at»
      iter1 w1)
    (iter, w)

/-- [freshet::setting::{freshet::setting::Setting}::weight]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.weight
  (self : setting.Setting) (points : Slice Std.U32) (j : Std.Usize)
  («at» : Std.U32) :
  Result Std.U32
  := do
  let i := Slice.len points
  setting.Setting.weight_loop { start := 0#usize, «end» := i } self points j
    «at» 1#u32

/-- [freshet::setting::{freshet::setting::Setting}::weights]: loop body 0:
    Source: 'freshet/src/setting.rs' -/
@[rust_loop_body]
def _root_.freshet.setting.Setting.weights_loop.body
  (self : setting.Setting) (points : Slice Std.U32) («at» : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← setting.Setting.weight self points j «at»
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, out1))

/-- [freshet::setting::{freshet::setting::Setting}::weights]: loop 0:
    Source: 'freshet/src/setting.rs' -/
@[rust_loop]
def _root_.freshet.setting.Setting.weights_loop
  (iter : core.ops.range.Range Std.Usize) (self : setting.Setting)
  (points : Slice Std.U32) («at» : Std.U32) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => setting.Setting.weights_loop.body self points «at»
      iter1 out1)
    (iter, out)

/-- [freshet::setting::{freshet::setting::Setting}::weights]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.weights
  (self : setting.Setting) (points : Slice Std.U32) («at» : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i := Slice.len points
  let out := alloc.vec.Vec.with_capacity Std.U32 i
  let i1 := Slice.len points
  setting.Setting.weights_loop { start := 0#usize, «end» := i1 } self points
    «at» out

/-- [freshet::setting::{freshet::setting::Setting}::slot]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.slot
  (self : setting.Setting) (s : Std.Usize) : Result Std.U32 := do
  let i ← mldsa.ring.Q - 1#u32
  let i1 ← lift (UScalar.cast .U32 s)
  i - i1

/-- [freshet::setting::LOCKS]
    Source: 'freshet/src/setting.rs' -/
@[global_simps, irreducible] def _root_.freshet.setting.LOCKS : Std.Usize := 4#usize

/-- [freshet::setting::{freshet::setting::Setting}::record_len]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.record_len
  (self : setting.Setting) : Result Std.Usize := do
  let i ← setting.LOCKS * quorum_lock.field.BYTES
  let i1 ← self.n + 1#usize
  let i2 ← i * i1
  let i3 ← setting.Setting.share_len self
  i2 + i3

/-- [freshet::setting::{freshet::setting::Setting}::first_len]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.first_len (self : setting.Setting) : Result Std.Usize := do
  let i ← 32#usize + setting.SPICE_LEN
  let i1 ← setting.Setting.row_len self
  let i2 ← i + i1
  let i3 ← setting.TAG_LEN * self.n
  i2 + i3

/-- [freshet::setting::{freshet::setting::Setting}::claim_len]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.claim_len (self : setting.Setting) : Result Std.Usize := do
  let i ← setting.Setting.row_len self
  64#usize + i

/-- [freshet::setting::NONCE_FIRST]
    Source: 'freshet/src/setting.rs' -/
@[global_simps, irreducible]
def _root_.freshet.setting.NONCE_FIRST : Array Std.I32 6#usize :=
  Array.make 6#usize [ 1#i32, 7#i32, 49#i32, 346#i32, 519#i32, 0#i32 ]

/-- [freshet::setting::KEY_SECOND]
    Source: 'freshet/src/setting.rs' -/
@[global_simps, irreducible]
def _root_.freshet.setting.KEY_SECOND : Array Std.I32 6#usize :=
  Array.make 6#usize [ 1#i32, 3#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]

/-- [freshet::setting::KEY_FIRST]
    Source: 'freshet/src/setting.rs' -/
@[global_simps, irreducible]
def _root_.freshet.setting.KEY_FIRST : Array Std.I32 6#usize :=
  Array.make 6#usize [ 1#i32, 7#i32, 0#i32, 0#i32, 0#i32, 0#i32 ]

/-- [freshet::setting::{impl core::clone::Clone for freshet::setting::Setting}::clone]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.Insts.CoreCloneClone.clone
  (self : setting.Setting) : Result setting.Setting := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.n)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.t)
  let i3 ← lift (core.clone.impls.CloneUsize.clone self.slots)
  let i4 ← lift (core.clone.impls.CloneUsize.clone self.degree)
  let i5 ← lift (core.clone.impls.CloneUsize.clone self.groups)
  let i6 ← lift (core.clone.impls.CloneU32.clone self.bits)
  let i7 ← lift (core.clone.impls.CloneUsize.clone self.span)
  let a ← core.array.CloneArray.clone core.clone.CloneI32 self.nonce_second
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.inverses
  ok
    {
      n := i,
      f := i1,
      t := i2,
      slots := i3,
      degree := i4,
      groups := i5,
      bits := i6,
      span := i7,
      nonce_second := a,
      inverses := v
    }

/-- Trait implementation: [freshet::setting::{impl core::clone::Clone for freshet::setting::Setting}]
    Source: 'freshet/src/setting.rs' -/
@[reducible]
def _root_.freshet.setting.Setting.Insts.CoreCloneClone : core.clone.Clone setting.Setting
  := {
  clone := setting.Setting.Insts.CoreCloneClone.clone
}

/-- [freshet::setting::{freshet::setting::Setting}::new]: loop body 0:
    Source: 'freshet/src/setting.rs' -/
@[rust_loop_body]
def _root_.freshet.setting.Setting.new_loop.body
  (iter : core.ops.range.Range Std.Usize) (inverses : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done inverses)
  | some d =>
    let i ← lift (UScalar.cast .U32 d)
    let i1 ← range_keys.share.inverse i
    let inverses1 ← alloc.vec.Vec.push inverses i1
    ok (cont (iter1, inverses1))

/-- [freshet::setting::{freshet::setting::Setting}::new]: loop 0:
    Source: 'freshet/src/setting.rs' -/
@[rust_loop]
def _root_.freshet.setting.Setting.new_loop
  (iter : core.ops.range.Range Std.Usize) (inverses : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, inverses1) => setting.Setting.new_loop.body iter1 inverses1)
    (iter, inverses)

/-- [freshet::setting::{freshet::setting::Setting}::new]:
    Source: 'freshet/src/setting.rs' -/
def _root_.freshet.setting.Setting.new
  (n : Std.Usize) : Result (core.result.Result setting.Setting Abort) := do
  if n < 4#usize
  then ok (core.result.Result.Err Abort.Members)
  else
    if n > 128#usize
    then ok (core.result.Result.Err Abort.Members)
    else
      let i ← n - 1#usize
      let f ← i / 3#usize
      let slots ←
        if f >= 4#usize
        then ok 5#usize
        else if f = 1#usize
             then ok 2#usize
             else ok 3#usize
      let (span, last) ←
        if f <= 12#usize
        then ok (1024#usize, 160#i32)
        else
          if f <= 21#usize
          then ok (512#usize, 119#i32)
          else ok (256#usize, 89#i32)
      let inverses ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U32) 0#u32
      let inverses1 ←
        setting.Setting.new_loop { start := 1#usize, «end» := n } inverses
      let i1 ← n - f
      let i2 ← f + slots
      let i3 ← i2 - 1#usize
      let i4 ← 5#usize + slots
      let i5 ← i4 - 1#usize
      let i6 ← i5 / slots
      if f <= 8#usize
      then
        ok (core.result.Result.Ok
          {
            n,
            f,
            t := i1,
            slots,
            degree := i3,
            groups := i6,
            bits := 13#u32,
            span,
            nonce_second :=
              (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, last, 0#i32, 0#i32 ]),
            inverses := inverses1
          })
      else
        ok (core.result.Result.Ok
          {
            n,
            f,
            t := i1,
            slots,
            degree := i3,
            groups := i6,
            bits := 14#u32,
            span,
            nonce_second :=
              (Array.make 6#usize [ 1#i32, 7#i32, 49#i32, last, 0#i32, 0#i32 ]),
            inverses := inverses1
          })

end freshet
