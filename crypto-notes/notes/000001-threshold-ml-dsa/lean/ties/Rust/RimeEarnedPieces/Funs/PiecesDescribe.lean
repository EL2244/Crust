-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedPieces.Types
import Rust.Std.Extra.MixedEq
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::pieces::describe::FORM]
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.pieces.describe.FORM : Std.U8 := 5#u8

/-- [rime_earned::pieces::describe::HEAD]
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.pieces.describe.HEAD : Result Std.Usize := 4#usize + 64#usize

/-- [rime_earned::pieces::describe::ENROLMENT]
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.pieces.describe.ENROLMENT : Result Std.Usize :=
  capped.ext.IDENTITY + capped.ext.KEM

/-- [rime_earned::pieces::describe::CONTEXT]
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.pieces.describe.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 17#usize [
      114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 119#u8, 105#u8, 100#u8, 101#u8,
      114#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8, 101#u8, 110#u8
      ])

/-- [rime_earned::pieces::describe::enrol]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.enrol
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let a := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice a)
  let b ← capped.wipe.same s s1
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let s2 ←
      lift (Array.to_slice
        (Array.make 8#usize [
          105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8, 116#u8, 121#u8
          ]))
    let w ← pieces.ramp.sub_seed seed s2
    let v ← capped.ext.identity w
    let vk ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let s3 ←
      lift (Array.to_slice (Array.make 3#usize [ 107#u8, 101#u8, 109#u8 ]))
    let w1 ← pieces.ramp.sub_seed64 seed s3
    let v1 ← capped.ext.kem_public w1
    let ek ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
    let i := alloc.vec.Vec.len vk
    let i1 := alloc.vec.Vec.len ek
    let i2 ← i + i1
    let i3 ← pieces.describe.ENROLMENT
    if i2 = i3
    then
      let s4 := alloc.vec.Vec.deref vk
      let s5 := alloc.vec.Vec.deref ek
      let v2 ← pack.join s4 s5
      ok (core.result.Result.Ok v2)
    else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::pieces::describe::whole]: loop body 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.describe.whole_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let v ← Slice.index_usize keys j
    let i := alloc.vec.Vec.len v
    let i1 ← pieces.describe.ENROLMENT
    ok (cont (iter1, ok1 && (i = i1)))

/-- [rime_earned::pieces::describe::whole]: loop 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.describe.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => pieces.describe.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [rime_earned::pieces::describe::whole]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.whole
  (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  pieces.describe.whole_loop { start := 0#usize, «end» := i } keys true

/-- [rime_earned::pieces::describe::describe]: loop body 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.describe.describe_loop.body
  (enrolments : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize enrolments j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::pieces::describe::describe]: loop 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.describe.describe_loop
  (iter : core.ops.range.Range Std.Usize)
  (enrolments : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => pieces.describe.describe_loop.body enrolments iter1
      out1)
    (iter, out)

/-- [rime_earned::pieces::describe::describe]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.describe
  (row : params.Row) (enrolments : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← pieces.describe.whole enrolments
  if b
  then
    let i ← lift (UScalar.cast .U8 row.t)
    let i1 ← lift (UScalar.cast .U8 row.n)
    let s ←
      lift (Array.to_slice
        (Array.make 4#usize [ pieces.describe.FORM, i, i1, row.number ]))
    let a ← params.Row.digest row
    let s1 ← lift (Array.to_slice a)
    let out ← pack.join s s1
    let i2 := Slice.len enrolments
    pieces.describe.describe_loop { start := 0#usize, «end» := i2 } enrolments
      out
  else ok (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::pieces::describe::read_row]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.read_row
  (b : Slice Std.U8) : Result (core.result.Result params.Row Abort) := do
  let i ← Slice.index_usize b 3#usize
  let o ← params.Row.find i
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some row =>
    let i1 ← Slice.index_usize b 0#usize
    if i1 != pieces.describe.FORM
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let b1 ←
        core.cmp.PartialEq.ne.trait_default
          params.Kind.Insts.CoreCmpPartialEqKind row.kind params.Kind.Pieces
      if b1
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := 1#usize, «end» := 3#usize }
        let i2 ← lift (UScalar.cast .U8 row.t)
        let i3 ← lift (UScalar.cast .U8 row.n)
        let b2 ←
          Slice.Insts.CoreCmpPartialEqArray.ne core.cmp.PartialEqU8 s
            (Array.make 2#usize [ i2, i3 ])
        if b2
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i4 ← pieces.describe.HEAD
          let s1 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := 4#usize, «end» := i4 }
          let a ← params.Row.digest row
          let s2 ← lift (Array.to_slice a)
          let b3 ← capped.wipe.same s1 s2
          if b3
          then ok (core.result.Result.Ok row)
          else ok (core.result.Result.Err Abort.Refused)

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::enrolment]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.enrolment
  (self : pieces.describe.Description) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let i2 ← pieces.describe.ENROLMENT
  let i3 ← i2 * i1
  let i4 ← pieces.describe.HEAD
  let «at» ← i4 + i3
  let i5 ← pieces.describe.ENROLMENT
  let i6 ← «at» + i5
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.bytes { start := «at», «end» := i6 }

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::kem]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.kem
  (self : pieces.describe.Description) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let s ← pieces.describe.Description.enrolment self j
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice
    Std.U8) s { start := capped.ext.IDENTITY }

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::identity]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.identity
  (self : pieces.describe.Description) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let s ← pieces.describe.Description.enrolment self j
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
    Std.U8) s { «end» := capped.ext.IDENTITY }

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::fresh_keys]: loop body 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.describe.Description.fresh_keys_loop.body
  (self : pieces.describe.Description) (j : Std.U16)
  (iter : core.ops.range.Range Std.U16) (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done fine)
  | some l =>
    let s ← pieces.describe.Description.identity self j
    let s1 ← pieces.describe.Description.identity self l
    let b ← capped.wipe.same s s1
    let b1 : Bool ←
      if b
      then ok false
      else
        do
        let s2 ← pieces.describe.Description.kem self j
        let s3 ← pieces.describe.Description.kem self l
        let b2 ← capped.wipe.same s2 s3
        ok (¬ b2)
    ok (cont (iter1, fine && b1))

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::fresh_keys]: loop 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.describe.Description.fresh_keys_loop
  (iter : core.ops.range.Range Std.U16) (self : pieces.describe.Description)
  (j : Std.U16) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => pieces.describe.Description.fresh_keys_loop.body
      self j iter1 fine1)
    (iter, fine)

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::fresh_keys]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[reducible]
def _root_.rime_earned.pieces.describe.Description.fresh_keys
  (self : pieces.describe.Description) (j : Std.U16) : Result Bool := do
  pieces.describe.Description.fresh_keys_loop { start := 1#u16, «end» := j }
    self j true

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::n]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.n
  (self : pieces.describe.Description) : Result Std.U16 := do
  ok (UScalar.cast .U16 self.row.n)

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::distinct]: loop body 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.describe.Description.distinct_loop.body
  (self : pieces.describe.Description) (iter : core.ops.range.Range Std.U16)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done fine)
  | some j =>
    let b ← pieces.describe.Description.fresh_keys self j
    ok (cont (iter1, fine && b))

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::distinct]: loop 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.describe.Description.distinct_loop
  (iter : core.ops.range.Range Std.U16) (self : pieces.describe.Description)
  (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => pieces.describe.Description.distinct_loop.body self
      iter1 fine1)
    (iter, fine)

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::distinct]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.distinct
  (self : pieces.describe.Description) : Result Bool := do
  let i ← pieces.describe.Description.n self
  let i1 ← i + 1#u16
  pieces.describe.Description.distinct_loop { start := 1#u16, «end» := i1 }
    self true

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::invalid]: loop body 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.describe.Description.invalid_loop.body
  (self : pieces.describe.Description) (iter : core.ops.range.Range Std.U16)
  (failed : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done failed)
  | some j =>
    if failed = 0#u16
    then
      let s ← pieces.describe.Description.kem self j
      let b ← capped.ext.kem_valid s
      if b
      then ok (cont (iter1, failed))
      else ok (cont (iter1, j))
    else ok (cont (iter1, failed))

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::invalid]: loop 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.describe.Description.invalid_loop
  (iter : core.ops.range.Range Std.U16) (self : pieces.describe.Description)
  (failed : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, failed1) => pieces.describe.Description.invalid_loop.body self
      iter1 failed1)
    (iter, failed)

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::invalid]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.invalid
  (self : pieces.describe.Description) : Result Std.U16 := do
  let i ← pieces.describe.Description.n self
  let i1 ← i + 1#u16
  pieces.describe.Description.invalid_loop { start := 1#u16, «end» := i1 } self
    0#u16

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::read]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.read
  (b : Slice Std.U8) :
  Result (core.result.Result pieces.describe.Description Abort)
  := do
  let i := Slice.len b
  let i1 ← pieces.describe.HEAD
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let r ← pieces.describe.read_row b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 := Slice.len b
      let i3 ← pieces.describe.ENROLMENT
      let i4 ← i3 * val.n
      let i5 ← pieces.describe.HEAD
      let i6 ← i5 + i4
      if i2 != i6
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 b
        let a ← pieces.labels.description b
        let invalid ←
          pieces.describe.Description.invalid
            { bytes := v, row := val, did := a }
        if invalid != 0#u16
        then ok (core.result.Result.Err (Abort.Party invalid))
        else
          let b1 ←
            pieces.describe.Description.distinct
              { bytes := v, row := val, did := a }
          if b1
          then ok (core.result.Result.Ok { bytes := v, row := val, did := a })
          else ok (core.result.Result.Err Abort.Nobody)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pieces.describe.Description (core.convert.FromSame Abort) residual

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::place_of]: loop body 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.pieces.describe.Description.place_of_loop.body
  (self : pieces.describe.Description) (own : Slice Std.U8)
  (iter : core.ops.range.Range Std.U16) (found : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done found)
  | some j =>
    let s ← pieces.describe.Description.enrolment self j
    let b ← capped.wipe.same s own
    if b
    then ok (cont (iter1, j))
    else ok (cont (iter1, found))

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::place_of]: loop 0:
    Source: 'rime-earned/src/pieces/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.pieces.describe.Description.place_of_loop
  (iter : core.ops.range.Range Std.U16) (self : pieces.describe.Description)
  (own : Slice Std.U8) (found : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, found1) => pieces.describe.Description.place_of_loop.body self
      own iter1 found1)
    (iter, found)

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::place_of]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.place_of
  (self : pieces.describe.Description) (own : Slice Std.U8) :
  Result Std.U16
  := do
  let i ← pieces.describe.Description.n self
  let i1 ← i + 1#u16
  pieces.describe.Description.place_of_loop { start := 1#u16, «end» := i1 }
    self own 0#u16

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::party_of]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.party_of
  (self : pieces.describe.Description) (seed : Array Std.U8 64#usize) :
  Result (core.result.Result Std.U16 Abort)
  := do
  let r ← pieces.describe.enrol seed
  match r with
  | core.result.Result.Ok own =>
    let w ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) own
    let s := alloc.vec.Vec.deref w
    let i ← pieces.describe.Description.place_of self s
    if i = 0#u16
    then ok (core.result.Result.Err Abort.Fault)
    else ok (core.result.Result.Ok i)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::pieces::describe::{rime_earned::pieces::describe::Description}::signed]:
    Source: 'rime-earned/src/pieces/describe.rs' -/
def _root_.rime_earned.pieces.describe.Description.signed
  (self : pieces.describe.Description) («over» : Array Std.U8 64#usize)
  (r : Std.U8) (j : Std.U16) (body : Slice Std.U8) (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ← pieces.describe.Description.identity self j
  let a ← pieces.labels.entry self.did «over» r j body
  let s1 ← lift (Array.to_slice a)
  capped.ext.verify s pieces.describe.CONTEXT s1 sig

end rime_earned
