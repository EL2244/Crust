-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Domains
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.InnerHash
import Rust.AggregateVerify.Funs.Keccak
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.PinsFields
import Rust.AggregateVerify.Funs.SystemsKey
import Rust.AggregateVerify.Funs.TableDecode
import Rust.AggregateVerify.Funs.TableEval
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.PinsPin
import Rust.AggregateVerify.Types.TableTerms
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::systems::pinned::label_of]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.label_of (p : pins.pin.Pin) : Result Std.U64 := do
  let w ← pins.fields.Pin.system p
  let y ←
    match w with
    | pins.pin.Which.Middle => ok 0#u64
    | pins.pin.Which.Outer => ok 1#u64
  let i ← pins.fields.Pin.version p
  let i1 ← lift (core.convert.num.FromU64U8.from i)
  let i2 ← pins.fields.Pin.lc p
  let i3 ← lift (core.convert.num.FromU64U8.from i2)
  let i4 ← i3 <<< 8#i32
  let i5 ← lift (i1 ||| i4)
  let i6 ← pins.fields.Pin.ln p
  let i7 ← lift (core.convert.num.FromU64U8.from i6)
  let i8 ← i7 <<< 16#i32
  let i9 ← lift (i5 ||| i8)
  let i10 ← y <<< 24#i32
  ok (i9 ||| i10)

/-- [aggregate_verify::systems::pinned::element]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.element
  (D : Std.Usize) (w : Slice Std.U64) : Result (field.E D) := do
  let e := Array.repeat D 0#u64
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut e)
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s w
  let e1 := to_slice_mut_back s1
  ok e1

/-- [aggregate_verify::systems::pinned::drawn_words]: loop body 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.pinned.drawn_words_loop.body
  (key : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (input : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done input)
  | some i =>
    let i1 ← Slice.index_usize key i
    let a ← lift (core.num.U64.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let input1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 input s
    ok (cont (iter1, input1))

/-- [aggregate_verify::systems::pinned::drawn_words]: loop 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.pinned.drawn_words_loop
  (iter : core.ops.range.Range Std.Usize) (key : Slice Std.U64)
  (input : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, input1) => systems.pinned.drawn_words_loop.body key iter1
      input1)
    (iter, input)

/-- [aggregate_verify::systems::pinned::drawn_words]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.drawn_words
  (key : Slice Std.U64) (tag : Slice Std.U8) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let input ← alloc.slice.Slice.to_vec core.clone.CloneU8 tag
  let i := Slice.len key
  let input1 ←
    systems.pinned.drawn_words_loop { start := 0#usize, «end» := i } key input
  let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 n
  let s := alloc.vec.Vec.deref input1
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let s2 ← shake.shake256_of s s1
  ok (deref_mut_back s2)

/-- [aggregate_verify::systems::pinned::table_point]: loop body 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.pinned.table_point_loop.body
  {D : Std.Usize} (out : alloc.vec.Vec Std.U64)
  (iter : core.ops.range.Range Std.Usize) (point : alloc.vec.Vec (field.E D)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (field.E D))) (alloc.vec.Vec (field.E D)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some i =>
    let i1 ← D * i
    let i2 ← D * i
    let i3 ← i2 + D
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        out { start := i1, «end» := i3 }
    let e ← systems.pinned.element D s
    let point1 ← alloc.vec.Vec.push point e
    ok (cont (iter1, point1))

/-- [aggregate_verify::systems::pinned::table_point]: loop 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.pinned.table_point_loop
  {D : Std.Usize} (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U64) (point : alloc.vec.Vec (field.E D)) :
  Result (alloc.vec.Vec (field.E D))
  := do
  loop
    (fun (iter1, point1) => systems.pinned.table_point_loop.body out iter1
      point1)
    (iter, point)

/-- [aggregate_verify::systems::pinned::table_point]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.table_point
  (D : Std.Usize) (key : Slice Std.U64) (nv : Std.Usize) (tag : Slice Std.U8) :
  Result (alloc.vec.Vec (field.E D))
  := do
  let i ← D * nv
  let out ← systems.pinned.drawn_words key tag i
  let point := alloc.vec.Vec.with_capacity (field.E D) nv
  systems.pinned.table_point_loop { start := 0#usize, «end» := nv } out point

/-- [aggregate_verify::systems::pinned::POINT_TAG]
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_verify.systems.pinned.POINT_TAG : Slice Std.U8 :=
  Array.to_slice
    (Array.make 21#usize [
      97#u8, 103#u8, 103#u8, 114#u8, 101#u8, 103#u8, 97#u8, 116#u8, 101#u8,
      47#u8, 116#u8, 97#u8, 98#u8, 108#u8, 101#u8, 45#u8, 112#u8, 111#u8,
      105#u8, 110#u8, 116#u8
      ])

/-- [aggregate_verify::systems::pinned::list_test]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.list_test
  {D : Std.Usize} (terms : table.terms.Terms D) (p : pins.pin.Pin) :
  Result (Option ((alloc.vec.Vec (field.E D)) × (field.E D)))
  := do
  let s ← pins.fields.Pin.value p
  let i := Slice.len s
  if i != D
  then ok none
  else
    let s1 ← pins.fields.Pin.value p
    let value ← systems.pinned.element D s1
    let s2 ← pins.fields.Pin.key p
    let i1 ← pins.fields.Pin.nv p
    let i2 ← lift (UScalar.cast .Usize i1)
    let point ← systems.pinned.table_point D s2 i2 systems.pinned.POINT_TAG
    let s3 := alloc.vec.Vec.deref point
    let r ← table.eval.Terms.eval terms s3
    let o ← core.result.Result.ok r
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        core.cmp.PartialEq.ne.trait_default (field.E.Insts.CoreCmpPartialEqE D)
          val value
      if b
      then ok none
      else ok (some (point, value))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((alloc.vec.Vec (field.E D)) × (field.E D)) residual

/-- [aggregate_verify::systems::pinned::kinds_named]: loop body 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.pinned.kinds_named_loop.body
  (codes : Slice (Std.U64 × (Array Std.U64 8#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (kinds : alloc.vec.Vec (Option Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option Std.Usize))) (alloc.vec.Vec (Option Std.Usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kinds)
  | some i =>
    let («class», _) ← Slice.index_usize codes i
    if «class» >= 2#u64
    then
      let i1 ← «class» - 2#u64
      let i2 ← lift (UScalar.cast .Usize i1)
      let kinds1 ← alloc.vec.Vec.push kinds (some i2)
      ok (cont (iter1, kinds1))
    else let kinds1 ← alloc.vec.Vec.push kinds none
         ok (cont (iter1, kinds1))

/-- [aggregate_verify::systems::pinned::kinds_named]: loop 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.pinned.kinds_named_loop
  (iter : core.ops.range.Range Std.Usize)
  (codes : Slice (Std.U64 × (Array Std.U64 8#usize)))
  (kinds : alloc.vec.Vec (Option Std.Usize)) :
  Result (alloc.vec.Vec (Option Std.Usize))
  := do
  loop
    (fun (iter1, kinds1) => systems.pinned.kinds_named_loop.body codes iter1
      kinds1)
    (iter, kinds)

/-- [aggregate_verify::systems::pinned::kinds_named]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.kinds_named
  (codes : Slice (Std.U64 × (Array Std.U64 8#usize))) :
  Result (alloc.vec.Vec (Option Std.Usize))
  := do
  let i := Slice.len codes
  let kinds := alloc.vec.Vec.with_capacity (Option Std.Usize) i
  let i1 := Slice.len codes
  systems.pinned.kinds_named_loop { start := 0#usize, «end» := i1 } codes kinds

/-- [aggregate_verify::systems::pinned::key_holds]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.key_holds
  (D : Std.Usize) (p : pins.pin.Pin) (pre : Slice Std.U64) : Result Bool := do
  let s ← pins.fields.Pin.pieces p
  let r ← base.words s
  match r with
  | core.result.Result.Ok pieces =>
    let w ← alloc.slice.Slice.to_vec core.clone.CloneU64 pre
    let s1 := alloc.vec.Vec.deref pieces
    let w1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 w s1
    let s2 := alloc.vec.Vec.deref w1
    let r1 ← inner_hash.hash D s2 domains.KEY 0#u64
    match r1 with
    | core.result.Result.Ok key =>
      let s3 ← shake.Digest.words key
      let s4 ← pins.fields.Pin.key p
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 s3 s4
    | core.result.Result.Err _ => ok false
  | core.result.Result.Err _ => ok false

/-- [aggregate_verify::systems::pinned::list_or_decoded]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.list_or_decoded
  {D : Std.Usize} (p : pins.pin.Pin) (list : Option (table.terms.Terms D)) :
  Result (Option (table.terms.Terms D))
  := do
  match list with
  | none =>
    let s ← pins.fields.Pin.terms p
    let r ← table.decode.decode D s
    core.result.Result.ok r
  | some _ => ok list

/-- [aggregate_verify::systems::pinned::class_from]: loop body 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.systems.pinned.class_from_loop.body
  (codes : Slice (Std.U64 × (Array Std.U64 8#usize))) (bound : Std.U64)
  (iter : core.ops.range.Range Std.Usize) :
  Result (ControlFlow (core.ops.range.Range Std.Usize) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done false)
  | some i =>
    let (i1, _) ← Slice.index_usize codes i
    if i1 >= bound
    then ok (done true)
    else ok (cont iter1)

/-- [aggregate_verify::systems::pinned::class_from]: loop 0:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
@[rust_loop]
def _root_.aggregate_verify.systems.pinned.class_from_loop
  (iter : core.ops.range.Range Std.Usize)
  (codes : Slice (Std.U64 × (Array Std.U64 8#usize))) (bound : Std.U64) :
  Result Bool
  := do
  loop
    (fun iter1 => systems.pinned.class_from_loop.body codes bound iter1)
    iter

/-- [aggregate_verify::systems::pinned::class_from]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.class_from
  (codes : Slice (Std.U64 × (Array Std.U64 8#usize))) (bound : Std.U64) :
  Result Bool
  := do
  let i := Slice.len codes
  systems.pinned.class_from_loop { start := 0#usize, «end» := i } codes bound

/-- [aggregate_verify::systems::pinned::agrees]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.agrees
  {D : Std.Usize} (p : pins.pin.Pin) (label : Std.U64)
  (kp : table.terms.Prefix (Std.Usize × Std.Usize))
  (terms : table.terms.Terms D) :
  Result Bool
  := do
  let i ← pins.fields.Pin.label p
  if i = label
  then
    let i1 ← shake.hw D
    let i2 ← lift (UScalar.cast .U64 i1)
    if kp.hw = i2
    then
      let i3 ← lift (core.convert.num.FromU64U32.from terms.mu_max)
      if kp.mu_max = i3
      then
        let i4 ← lift (core.convert.num.FromU64U32.from terms.m_max)
        if kp.m_max = i4
        then
          let i5 ← lift (core.convert.num.FromU64U32.from terms.lty)
          if kp.lty = i5
          then
            let i6 ← pins.fields.Pin.nv p
            let i7 ← lift (core.convert.num.FromU64U32.from i6)
            let i8 ← lift (core.convert.num.FromU64U32.from terms.mu_max)
            let i9 ← lift (core.convert.num.FromU64U32.from terms.m_max)
            let i10 ← i8 + i9
            let i11 ← i10 + 2#u64
            let i12 ← lift (core.convert.num.FromU64U32.from terms.lty)
            let i13 ← i11 + i12
            if i7 = i13
            then
              let s := alloc.vec.Vec.deref kp.codes
              let i14 := alloc.vec.Vec.len kp.kinds
              let i15 ← lift (UScalar.cast .U64 i14)
              let i16 ← 2#u64 + i15
              let b ← systems.pinned.class_from s i16
              ok (¬ b)
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- [aggregate_verify::systems::pinned::listed]:
    Source: 'aggregate/verify/src/systems/pinned.rs' -/
def _root_.aggregate_verify.systems.pinned.listed
  {D : Std.Usize} (p : pins.pin.Pin) (pre : Slice Std.U64) (label : Std.U64)
  (list : Option (table.terms.Terms D)) :
  Result (Option ((table.terms.Prefix (Std.Usize × Std.Usize)) × (alloc.vec.Vec
    (Option Std.Usize)) × (table.terms.Terms D)))
  := do
  let b ← systems.pinned.key_holds D p pre
  if b
  then
    let i ← pins.fields.Pin.label p
    let r ← systems.key.place_prefix pre i
    let o ← core.result.Result.ok r
    let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← lift (UScalar.cast .U64 D)
      if val.ed != i1
      then ok none
      else
        let s := alloc.vec.Vec.deref val.codes
        let kinds ← systems.pinned.kinds_named s
        let o1 ← systems.pinned.list_or_decoded p list
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let b1 ← systems.pinned.agrees p label val val1
          if b1
          then ok (some (val, kinds, val1))
          else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            ((table.terms.Prefix (Std.Usize × Std.Usize)) × (alloc.vec.Vec
            (Option Std.Usize)) × (table.terms.Terms D)) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        ((table.terms.Prefix (Std.Usize × Std.Usize)) × (alloc.vec.Vec (Option
        Std.Usize)) × (table.terms.Terms D)) residual
  else ok none

end aggregate_verify
