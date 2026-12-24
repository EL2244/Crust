-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
import Rust.Chain.Funs.Bytes
import Rust.Chain.Funs.Committee
import Rust.Chain.Funs.Lib
import Rust.Chain.Funs.Vote
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::list::head]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.head (n : Std.Usize) : Result Std.Usize := do
  let i ← n + 7#usize
  let i1 ← i / 8#usize
  2#usize + i1

/-- [chain_core::list::signature]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.signature
  (n : Std.Usize) (list1 : Slice Std.U8) (j : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i ← list.head n
  let i1 ← j * SIGNATURE
  let «at» ← i + i1
  let i2 ← «at» + SIGNATURE
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) list1 { start := «at», «end» := i2 }

/-- [chain_core::list::signed_by]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.signed_by
  (committee1 : committee.Committee) (domain : Array Std.U8 48#usize)
  (body : Slice Std.U8) (list1 : Slice Std.U8) (j : Std.Usize) (i : Std.Usize)
  :
  Result Bool
  := do
  let signed ← vote.message domain i body
  let s ← committee.Committee.impl.members committee1
  let m ← Slice.index_usize s i
  let s1 ← lift (Array.to_slice m.key)
  let s2 := alloc.vec.Vec.deref signed
  let i1 ← committee.Committee.size committee1
  let s3 ← list.signature i1 list1 j
  ext.verify s1 s2 s3

/-- [chain_core::list::size]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.size (n : Std.Usize) (count : Std.Usize) : Result Std.Usize := do
  let i ← list.head n
  let i1 ← count * SIGNATURE
  i + i1

/-- [chain_core::list::shaped]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.shaped
  (n : Std.Usize) (count : Std.Usize) (list1 : Slice Std.U8) :
  Result Bool
  := do
  if n <= committee.MAX_MEMBERS
  then
    if count <= n
    then
      let i := Slice.len list1
      let i1 ← list.size n count
      if i = i1
      then let i2 ← bytes.get_u16 list1
           ok (i2 = n)
      else ok false
    else ok false
  else ok false

/-- [chain_core::list::bit]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.bit (list1 : Slice Std.U8) (i : Std.Usize) : Result Bool := do
  let i1 ← i / 8#usize
  let i2 ← 2#usize + i1
  let i3 ← Slice.index_usize list1 i2
  let i4 ← i % 8#usize
  let i5 ← i3 >>> i4
  let i6 ← lift (i5 &&& 1#u8)
  ok (i6 = 1#u8)

/-- [chain_core::list::signers]: loop body 0:
    Source: 'core/src/list.rs' -/
@[rust_loop_body]
def _root_.chain_core.list.signers_loop.body
  (n : Std.Usize) (list1 : Slice Std.U8) (bits : Std.Usize)
  (out : alloc.vec.Vec Std.Usize) (padded : Bool) (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.Usize) × Bool × Std.Usize)
    ((alloc.vec.Vec Std.Usize) × Bool))
  := do
  if i < bits
  then
    let b ← list.bit list1 i
    let (out1, padded1) ←
      if b
      then
        if i < n
        then do
             let out2 ← alloc.vec.Vec.push out i
             ok (out2, padded)
        else ok (out, true)
      else ok (out, padded)
    let i1 ← i + 1#usize
    ok (cont (out1, padded1, i1))
  else ok (done (out, padded))

/-- [chain_core::list::signers]: loop 0:
    Source: 'core/src/list.rs' -/
@[rust_loop]
def _root_.chain_core.list.signers_loop
  (n : Std.Usize) (list1 : Slice Std.U8) (out : alloc.vec.Vec Std.Usize)
  (padded : Bool) (bits : Std.Usize) (i : Std.Usize) :
  Result ((alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (out1, padded1, i1) => list.signers_loop.body n list1 bits out1
      padded1 i1)
    (out, padded, i)

/-- [chain_core::list::signers]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.signers
  (n : Std.Usize) (count : Std.Usize) (list1 : Slice Std.U8) :
  Result (Option (alloc.vec.Vec Std.Usize))
  := do
  let b ← list.shaped n count list1
  if b
  then
    let i ← list.head n
    let i1 ← i - 2#usize
    let bits ← 8#usize * i1
    let (out, padded) ←
      list.signers_loop n list1 (alloc.vec.Vec.new Std.Usize) false bits
        0#usize
    if padded
    then ok none
    else
      let i2 := alloc.vec.Vec.len out
      if i2 != count
      then ok none
      else ok (some out)
  else ok none

/-- [chain_core::list::check]: loop body 0:
    Source: 'core/src/list.rs' -/
@[rust_loop_body]
def _root_.chain_core.list.check_loop.body
  (committee1 : committee.Committee) (domain : Array Std.U8 48#usize)
  (body : Slice Std.U8) (list1 : Slice Std.U8) (who : alloc.vec.Vec Std.Usize)
  (valid : Bool) (j : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  if valid
  then
    let i := alloc.vec.Vec.len who
    if j < i
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          who j
      let valid1 ← list.signed_by committee1 domain body list1 j i1
      let j1 ← j + 1#usize
      ok (cont (valid1, j1))
    else ok (done true)
  else ok (done false)

/-- [chain_core::list::check]: loop 0:
    Source: 'core/src/list.rs' -/
@[rust_loop]
def _root_.chain_core.list.check_loop
  (committee1 : committee.Committee) (domain : Array Std.U8 48#usize)
  (body : Slice Std.U8) (list1 : Slice Std.U8) (who : alloc.vec.Vec Std.Usize)
  (valid : Bool) (j : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (valid1, j1) => list.check_loop.body committee1 domain body list1 who
      valid1 j1)
    (valid, j)

/-- [chain_core::list::check]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.check
  (committee1 : committee.Committee) (domain : Array Std.U8 48#usize)
  (body : Slice Std.U8) (count : Std.Usize) (list1 : Slice Std.U8) :
  Result Bool
  := do
  let i ← committee.Committee.size committee1
  let o ← list.signers i count list1
  match o with
  | none => ok false
  | some who => list.check_loop committee1 domain body list1 who true 0#usize

/-- [chain_core::list::encode_head]: loop body 0:
    Source: 'core/src/list.rs' -/
@[rust_loop_body]
def _root_.chain_core.list.encode_head_loop0.body
  (n : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow (alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8))
  := do
  let i := alloc.vec.Vec.len out
  let i1 ← list.head n
  if i < i1
  then let out1 ← alloc.vec.Vec.push out 0#u8
       ok (cont out1)
  else ok (done out)

/-- [chain_core::list::encode_head]: loop 0:
    Source: 'core/src/list.rs' -/
@[rust_loop]
def _root_.chain_core.list.encode_head_loop0
  (n : Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun out1 => list.encode_head_loop0.body n out1)
    out

/-- [chain_core::list::encode_head]: loop body 1:
    Source: 'core/src/list.rs' -/
@[rust_loop_body]
def _root_.chain_core.list.encode_head_loop1.body
  (n : Std.Usize) (who : Slice Std.Usize) (out : alloc.vec.Vec Std.U8)
  (ordered : Bool) (least : Std.Usize) (j : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec Std.U8) × Bool × Std.Usize × Std.Usize)
    ((alloc.vec.Vec Std.U8) × Bool))
  := do
  if ordered
  then
    let i := Slice.len who
    if j < i
    then
      let i1 ← Slice.index_usize who j
      let ordered1 ← if least <= i1
                     then ok (i1 < n)
                     else ok false
      let (out1, least1) ←
        if ordered1
        then
          do
          let i2 ← i1 % 8#usize
          let i3 ← 1#u8 <<< i2
          let i4 ← i1 / 8#usize
          let i5 ← 2#usize + i4
          let (i6, index_mut_back) ←
            alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
              Std.U8) out i5
          let i7 ← lift (i6 ||| i3)
          let least2 ← i1 + 1#usize
          let out2 := index_mut_back i7
          ok (out2, least2)
        else ok (out, least)
      let j1 ← j + 1#usize
      ok (cont (out1, ordered1, least1, j1))
    else ok (done (out, true))
  else ok (done (out, false))

/-- [chain_core::list::encode_head]: loop 1:
    Source: 'core/src/list.rs' -/
@[rust_loop]
def _root_.chain_core.list.encode_head_loop1
  (n : Std.Usize) (who : Slice Std.Usize) (out : alloc.vec.Vec Std.U8)
  (ordered : Bool) (least : Std.Usize) (j : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (out1, ordered1, least1, j1) => list.encode_head_loop1.body n who out1
      ordered1 least1 j1)
    (out, ordered, least, j)

/-- [chain_core::list::encode_head]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.encode_head
  (n : Std.Usize) (who : Slice Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  if n > committee.MAX_MEMBERS
  then ok none
  else
    let out ← bytes.put_u16 (alloc.vec.Vec.new Std.U8) n
    let out1 ← list.encode_head_loop0 n out
    let (out2, ordered) ←
      list.encode_head_loop1 n who out1 true 0#usize 0#usize
    if ordered
    then ok (some out2)
    else ok none

/-- [chain_core::list::shorten]:
    Source: 'core/src/list.rs' -/
def _root_.chain_core.list.shorten
  (n : Std.Usize) (count : Std.Usize) (keep : Std.Usize) (list1 : Slice Std.U8)
  :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let o ← list.signers n count list1
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if keep > count
    then ok none
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.Usize) val { «end» := keep }
      let o1 ← list.encode_head n s
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let i ← list.head n
        let i1 ← list.size n keep
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) list1
            { start := i, «end» := i1 }
        let val2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val1 s1
        ok (some val2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (alloc.vec.Vec Std.U8) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U8) residual

end chain_core
