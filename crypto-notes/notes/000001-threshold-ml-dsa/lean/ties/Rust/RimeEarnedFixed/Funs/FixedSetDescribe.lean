-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedFixed.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::describe::HEAD]
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.fixed_set.describe.HEAD : Result Std.Usize := 6#usize + 64#usize

/-- [rime_earned::fixed_set::describe::suite]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.suite (row : params.Row) : Result Std.U8 := do
  let b ←
    mldsa.params.Set.Insts.CoreCmpPartialEqSet.eq row.set
      mldsa.params.Set.MlDsa65
  if b
  then ok 21#u8
  else ok 22#u8

/-- [rime_earned::fixed_set::describe::identity_seed]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.identity_seed
  (seed : Array Std.U8 32#usize) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        105#u8, 100#u8, 101#u8, 110#u8, 116#u8, 105#u8, 116#u8, 121#u8
        ]))
  let f ← frame.hk s
  let s1 ← lift (Array.to_slice seed)
  let f1 ← frame.Framed.part f s1
  frame.Framed.secret 32#usize f1

/-- [rime_earned::fixed_set::describe::identity_key]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.identity_key
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let a := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice a)
  let b ← capped.wipe.same s s1
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let w ← fixed_set.describe.identity_seed seed
    let vk ← capped.ext.identity w
    let i := alloc.vec.Vec.len vk
    if i = capped.ext.IDENTITY
    then ok (core.result.Result.Ok vk)
    else ok (core.result.Result.Err Abort.Nobody)

/-- [rime_earned::fixed_set::describe::identity_sign]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.identity_sign
  (seed : Array Std.U8 32#usize) (context : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let w ← fixed_set.describe.identity_seed seed
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  let v ← pack.join s context
  let s1 := alloc.vec.Vec.deref v
  let o ← capped.ext.sign w s1 msg rnd
  match o with
  | none => ok (core.result.Result.Err Abort.Nobody)
  | some sig => ok (core.result.Result.Ok sig)

/-- [rime_earned::fixed_set::describe::identity_verify]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.identity_verify
  (vk : Slice Std.U8) (context : Slice Std.U8) (msg : Slice Std.U8)
  (sig : Slice Std.U8) :
  Result Bool
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  let v ← pack.join s context
  let s1 := alloc.vec.Vec.deref v
  capped.ext.verify vk s1 msg sig

/-- [rime_earned::fixed_set::describe::whole]: loop body 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.describe.whole_loop.body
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
    ok (cont (iter1, ok1 && (i = capped.ext.IDENTITY)))

/-- [rime_earned::fixed_set::describe::whole]: loop 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.describe.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => fixed_set.describe.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [rime_earned::fixed_set::describe::whole]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.whole
  (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  fixed_set.describe.whole_loop { start := 0#usize, «end» := i } keys true

/-- [rime_earned::fixed_set::describe::describe]: loop body 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.describe.describe_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let v ← Slice.index_usize keys j
    let s := alloc.vec.Vec.deref v
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [rime_earned::fixed_set::describe::describe]: loop 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.describe.describe_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => fixed_set.describe.describe_loop.body keys iter1
      out1)
    (iter, out)

/-- [rime_earned::fixed_set::describe::describe]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.describe
  (row : params.Row) («name» : Slice Std.U8)
  (keys : Slice (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len «name»
  if i > 255#usize
  then ok (alloc.vec.Vec.new Std.U8)
  else
    let i1 := Slice.len keys
    if i1 > 255#usize
    then ok (alloc.vec.Vec.new Std.U8)
    else
      let b ← fixed_set.describe.whole keys
      if b
      then
        let i2 ← fixed_set.describe.suite row
        let i3 ← lift (UScalar.cast .U8 row.t)
        let i4 := Slice.len keys
        let i5 ← lift (UScalar.cast .U8 i4)
        let i6 := Slice.len «name»
        let i7 ← lift (UScalar.cast .U8 i6)
        let s ←
          lift (Array.to_slice
            (Array.make 6#usize [ 1#u8, i2, i3, i5, i7, row.number ]))
        let a ← params.Row.digest row
        let s1 ← lift (Array.to_slice a)
        let v ← pack.join s s1
        let s2 := alloc.vec.Vec.deref v
        let out ← pack.join s2 «name»
        let i8 := Slice.len keys
        fixed_set.describe.describe_loop { start := 0#usize, «end» := i8 } keys
          out
      else ok (alloc.vec.Vec.new Std.U8)

/-- [rime_earned::fixed_set::describe::description_id]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.description_id
  (description : Slice Std.U8) : Result (Array Std.U8 64#usize) := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        100#u8, 101#u8, 115#u8, 99#u8, 114#u8, 105#u8, 112#u8, 116#u8, 105#u8,
        111#u8, 110#u8
        ]))
  let f ← frame.hk s
  let f1 ← frame.Framed.part f description
  frame.Framed.public 64#usize f1

/-- [rime_earned::fixed_set::describe::place_of]: loop body 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.describe.place_of_loop.body
  (keys : Slice (alloc.vec.Vec Std.U8)) (vk : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (found : Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U16) Std.U16)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some j =>
    if found = 0#u16
    then
      let v ← Slice.index_usize keys j
      let s := alloc.vec.Vec.deref v
      let b ← capped.wipe.same s vk
      if b
      then
        let i ← lift (UScalar.cast .U16 j)
        let found1 ← i + 1#u16
        ok (cont (iter1, found1))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [rime_earned::fixed_set::describe::place_of]: loop 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.describe.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (vk : Slice Std.U8) (found : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, found1) => fixed_set.describe.place_of_loop.body keys vk iter1
      found1)
    (iter, found)

/-- [rime_earned::fixed_set::describe::place_of]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.place_of
  (keys : Slice (alloc.vec.Vec Std.U8)) (vk : Slice Std.U8) :
  Result Std.U16
  := do
  let i := Slice.len keys
  fixed_set.describe.place_of_loop { start := 0#usize, «end» := i } keys vk
    0#u16

/-- [rime_earned::fixed_set::describe::read_row]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.read_row
  (b : Slice Std.U8) : Result (core.result.Result params.Row Abort) := do
  let i ← Slice.index_usize b 5#usize
  let o ← params.Row.find i
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some row =>
    let i1 ← Slice.index_usize b 2#usize
    let i2 ← lift (core.convert.num.FromUsizeU8.from i1)
    let sizes : Bool ←
      if i2 = row.t
      then
        do
        let i3 ← Slice.index_usize b 3#usize
        let i4 ← Slice.index_usize b 2#usize
        ok (i3 = i4)
      else ok false
    let b1 ←
      core.cmp.PartialEq.ne.trait_default
        params.Kind.Insts.CoreCmpPartialEqKind row.kind params.Kind.Fixed
    if b1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i3 ← Slice.index_usize b 0#usize
      if i3 != 1#u8
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let i4 ← Slice.index_usize b 1#usize
        let i5 ← fixed_set.describe.suite row
        if i4 != i5
        then ok (core.result.Result.Err Abort.Malformed)
        else
          if sizes
          then
            let i6 ← fixed_set.describe.HEAD
            let s ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                { start := 6#usize, «end» := i6 }
            let a ← params.Row.digest row
            let s1 ← lift (Array.to_slice a)
            let b2 ← capped.wipe.same s s1
            if b2
            then ok (core.result.Result.Ok row)
            else ok (core.result.Result.Err Abort.Refused)
          else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::fixed_set::describe::read_keys]: loop body 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop_body]
def _root_.rime_earned.fixed_set.describe.read_keys_loop.body
  (b : Slice Std.U8) («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (distinct : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (keys, distinct))
  | some j =>
    let i ← capped.ext.IDENTITY * j
    let i1 ← «at» + i
    let i2 ← j + 1#usize
    let i3 ← capped.ext.IDENTITY * i2
    let i4 ← «at» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i4 }
    let vk ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 := alloc.vec.Vec.deref keys
    let s2 := alloc.vec.Vec.deref vk
    let i5 ← fixed_set.describe.place_of s1 s2
    let keys1 ← alloc.vec.Vec.push keys vk
    ok (cont (iter1, keys1, distinct && (i5 = 0#u16)))

/-- [rime_earned::fixed_set::describe::read_keys]: loop 0:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[rust_loop]
def _root_.rime_earned.fixed_set.describe.read_keys_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (distinct : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, keys1, distinct1) => fixed_set.describe.read_keys_loop.body b
      «at» iter1 keys1 distinct1)
    (iter, keys, distinct)

/-- [rime_earned::fixed_set::describe::read_keys]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
@[reducible]
def _root_.rime_earned.fixed_set.describe.read_keys
  (b : Slice Std.U8) («at» : Std.Usize) (t : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  fixed_set.describe.read_keys_loop { start := 0#usize, «end» := t } b «at»
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true

/-- [rime_earned::fixed_set::describe::{rime_earned::fixed_set::describe::Description}::read]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.Description.read
  (b : Slice Std.U8) :
  Result (core.result.Result fixed_set.describe.Description Abort)
  := do
  let i := Slice.len b
  let i1 ← fixed_set.describe.HEAD
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let r ← fixed_set.describe.read_row b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 ← Slice.index_usize b 4#usize
      let i3 ← lift (core.convert.num.FromUsizeU8.from i2)
      let i4 ← fixed_set.describe.HEAD
      let «at» ← i4 + i3
      let i5 := Slice.len b
      let i6 ← capped.ext.IDENTITY * val.t
      let i7 ← «at» + i6
      if i5 != i7
      then ok (core.result.Result.Err Abort.Malformed)
      else
        let (keys, distinct) ← fixed_set.describe.read_keys b «at» val.t
        if distinct
        then
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 b
          let a ← fixed_set.describe.description_id b
          ok (core.result.Result.Ok { bytes := v, row := val, keys, pid := a })
        else ok (core.result.Result.Err Abort.Malformed)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        fixed_set.describe.Description (core.convert.FromSame Abort) residual

/-- [rime_earned::fixed_set::describe::{rime_earned::fixed_set::describe::Description}::t]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.Description.t
  (self : fixed_set.describe.Description) : Result Std.U16 := do
  ok (UScalar.cast .U16 self.row.t)

/-- [rime_earned::fixed_set::describe::{rime_earned::fixed_set::describe::Description}::party_of]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.Description.party_of
  (self : fixed_set.describe.Description) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result Std.U16 Abort)
  := do
  let r ← fixed_set.describe.identity_key seed
  match r with
  | core.result.Result.Ok own =>
    let s := alloc.vec.Vec.deref self.keys
    let w ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) own
    let s1 := alloc.vec.Vec.deref w
    let i ← fixed_set.describe.place_of s s1
    if i = 0#u16
    then ok (core.result.Result.Err Abort.Fault)
    else ok (core.result.Result.Ok i)
  | core.result.Result.Err _ => ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::fixed_set::describe::{rime_earned::fixed_set::describe::Description}::key]:
    Source: 'rime-earned/src/fixed_set/describe.rs' -/
def _root_.rime_earned.fixed_set.describe.Description.key
  (self : fixed_set.describe.Description) (j : Std.U16) :
  Result (Slice Std.U8)
  := do
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i1
  ok (alloc.vec.Vec.deref v)

end rime_earned
