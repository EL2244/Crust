-- Written by code/translate.sh from the crate ogive. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Ogive.Types
import Rust.Ogive.Ext
import Rust.Ogive.Funs.Ext
import Rust.Ogive.Funs.Frame
import Rust.Ogive.Funs.Pack
import Rust.Ogive.Funs.Params
import Rust.Ogive.Funs.Sets
import Rust.Ogive.Funs.Wipe
import Rust.Ogive.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace ogive

variable [X : Ext]

/-- [ogive::describe::{ogive::describe::Terms}::places]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.Terms.places (self : describe.Terms) : Result Std.Usize := do
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq self.form params.Form.Three
  if b
  then ok 3#usize
  else ok 4#usize

/-- [ogive::describe::{ogive::describe::Terms}::serves]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.Terms.serves
  (self : describe.Terms) (s : Std.U16) : Result Bool := do
  let i ← sets.all self.n
  let i1 ← lift (~~~ i)
  let i2 ← lift (s &&& i1)
  let inside : Bool ←
    if i2 = 0#u16
    then
      do
      let i3 ← sets.size s
      let i4 ← describe.Terms.places self
      ok (i3 = i4)
    else ok false
  if inside
  then
    let b ←
      params.Form.Insts.CoreCmpPartialEqForm.eq self.form params.Form.Three
    if b
    then ok true
    else
      let i3 ← lift (s &&& self.team)
      let i4 ← sets.size i3
      ok (i4 = 2#usize)
  else ok false

/-- [ogive::describe::VERSION]
    Source: 'ogive/src/describe.rs' -/
@[global_simps, irreducible] def _root_.ogive.describe.VERSION : Std.U8 := 3#u8

/-- [ogive::describe::HEAD]
    Source: 'ogive/src/describe.rs' -/
@[global_simps, irreducible] def _root_.ogive.describe.HEAD : Std.Usize := 8#usize

/-- [ogive::describe::identity_seed]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.identity_seed
  (seed : Array Std.U8 32#usize) :
  Result (wipe.Wiped (Array Std.U8 32#usize))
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

/-- [ogive::describe::identity_key]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.identity_key
  (seed : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let a := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice seed)
  let s1 ← lift (Array.to_slice a)
  let b ← wipe.same s s1
  if b
  then ok (core.result.Result.Err Abort.Refused)
  else
    let w ← describe.identity_seed seed
    let vk ← ext.identity w
    let i := alloc.vec.Vec.len vk
    if i = ext.IDENTITY
    then ok (core.result.Result.Ok vk)
    else ok (core.result.Result.Err Abort.Nobody)

/-- [ogive::describe::identity_sign]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.identity_sign
  (seed : Array Std.U8 32#usize) (context : Slice Std.U8) (msg : Slice Std.U8)
  (rnd : Array Std.U8 32#usize) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) Abort)
  := do
  let w ← describe.identity_seed seed
  let s ←
    lift (Array.to_slice
      (Array.make 12#usize [
        114#u8, 105#u8, 109#u8, 101#u8, 47#u8, 107#u8, 101#u8, 121#u8, 103#u8,
        101#u8, 110#u8, 47#u8
        ]))
  let v ← pack.join s context
  let s1 := alloc.vec.Vec.deref v
  let sig ← ext.sign w s1 msg rnd
  match sig with
  | none => ok (core.result.Result.Err Abort.Nobody)
  | some sig1 => ok (core.result.Result.Ok sig1)

/-- [ogive::describe::identity_verify]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.identity_verify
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
  ext.verify vk s1 msg sig

/-- [ogive::describe::form_byte]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.form_byte (form : params.Form) : Result Std.U8 := do
  match form with
  | params.Form.Three => ok 0#u8
  | params.Form.Pairs => ok 1#u8
  | params.Form.Slots => ok 2#u8

/-- [ogive::describe::whole]: loop body 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop_body]
def _root_.ogive.describe.whole_loop.body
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
    ok (cont (iter1, ok1 && (i = ext.IDENTITY)))

/-- [ogive::describe::whole]: loop 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop]
def _root_.ogive.describe.whole_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => describe.whole_loop.body keys iter1 ok2)
    (iter, ok1)

/-- [ogive::describe::whole]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.whole (keys : Slice (alloc.vec.Vec Std.U8)) : Result Bool := do
  let i := Slice.len keys
  describe.whole_loop { start := 0#usize, «end» := i } keys true

/-- [ogive::describe::describe]: loop body 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop_body]
def _root_.ogive.describe.describe_loop.body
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

/-- [ogive::describe::describe]: loop 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop]
def _root_.ogive.describe.describe_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => describe.describe_loop.body keys iter1 out1)
    (iter, out)

/-- [ogive::describe::describe]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.describe
  (form : params.Form) (row : params.Row) (t : Std.U8) (team : Std.U16)
  («name» : Slice Std.U8) (keys : Slice (alloc.vec.Vec Std.U8)) :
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
      let b ← describe.whole keys
      if b
      then
        let i2 ← describe.form_byte form
        let i3 := Slice.len keys
        let i4 ← lift (UScalar.cast .U8 i3)
        let i5 := Slice.len «name»
        let i6 ← lift (UScalar.cast .U8 i5)
        let s ←
          lift (Array.to_slice
            (Array.make 6#usize [
              describe.VERSION, i2, row.number, t, i4, i6
              ]))
        let a ← lift (core.num.U16.to_le_bytes team)
        let s1 ← lift (Array.to_slice a)
        let v ← pack.join s s1
        let s2 := alloc.vec.Vec.deref v
        let out ← pack.join s2 «name»
        let i7 := Slice.len keys
        describe.describe_loop { start := 0#usize, «end» := i7 } keys out
      else ok (alloc.vec.Vec.new Std.U8)

/-- [ogive::describe::description_id]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.description_id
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

/-- [ogive::describe::{impl core::clone::Clone for ogive::describe::Terms}::clone]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.Terms.Insts.CoreCloneClone.clone
  (self : describe.Terms) : Result describe.Terms := do
  let f ← params.Form.Insts.CoreCloneClone.clone self.form
  let r ← params.Row.Insts.CoreCloneClone.clone self.row
  let i ← lift (core.clone.impls.CloneU16.clone self.t)
  let i1 ← lift (core.clone.impls.CloneU16.clone self.n)
  let i2 ← lift (core.clone.impls.CloneU16.clone self.team)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU16 self.blocks
  ok { form := f, row := r, t := i, n := i1, team := i2, blocks := v }

/-- Trait implementation: [ogive::describe::{impl core::clone::Clone for ogive::describe::Terms}]
    Source: 'ogive/src/describe.rs' -/
@[reducible]
def _root_.ogive.describe.Terms.Insts.CoreCloneClone : core.clone.Clone describe.Terms := {
  clone := describe.Terms.Insts.CoreCloneClone.clone
}

/-- [ogive::describe::{ogive::describe::Terms}::seeded]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.Terms.seeded (self : describe.Terms) : Result Bool := do
  params.Form.Insts.CoreCmpPartialEqForm.eq self.form params.Form.Three

/-- [ogive::describe::singles]: loop body 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop_body]
def _root_.ogive.describe.singles_loop.body
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U16) :
  Result (ControlFlow ((core.ops.range.Range Std.U16) × (alloc.vec.Vec
    Std.U16)) (alloc.vec.Vec Std.U16))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU16 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← sets.only i
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [ogive::describe::singles]: loop 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop]
def _root_.ogive.describe.singles_loop
  (iter : core.ops.range.Range Std.U16) (out : alloc.vec.Vec Std.U16) :
  Result (alloc.vec.Vec Std.U16)
  := do
  loop
    (fun (iter1, out1) => describe.singles_loop.body iter1 out1)
    (iter, out)

/-- [ogive::describe::singles]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.singles (n : Std.U16) : Result (alloc.vec.Vec Std.U16) := do
  let i ← n + 1#u16
  describe.singles_loop { start := 1#u16, «end» := i } (alloc.vec.Vec.new
    Std.U16)

/-- [ogive::describe::terms]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.terms
  (form : params.Form) (row : params.Row) (t : Std.U16) (n : Std.U16)
  (team : Std.U16) :
  Result (core.result.Result describe.Terms Abort)
  := do
  let b ← params.Form.Insts.CoreCmpPartialEqForm.eq form params.Form.Three
  if b
  then
    let b1 ← params.Row.three row
    if b1
    then
      if n != row.n
      then ok (core.result.Result.Err Abort.Malformed)
      else
        if t < 2#u16
        then ok (core.result.Result.Err Abort.Malformed)
        else
          if t > 3#u16
          then ok (core.result.Result.Err Abort.Malformed)
          else
            if team != 0#u16
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let v ← describe.singles n
              ok (core.result.Result.Ok { form, row, t, n, team, blocks := v })
    else ok (core.result.Result.Err Abort.Malformed)
  else
    let b1 ← params.Row.three row
    if b1
    then ok (core.result.Result.Err Abort.Malformed)
    else
      if n < 4#u16
      then ok (core.result.Result.Err Abort.Malformed)
      else
        if n > 16#u16
        then ok (core.result.Result.Err Abort.Malformed)
        else
          if t < 2#u16
          then ok (core.result.Result.Err Abort.Malformed)
          else
            if t > 4#u16
            then ok (core.result.Result.Err Abort.Malformed)
            else
              let i ← sets.all n
              let i1 ← lift (~~~ team)
              let other ← lift (i &&& i1)
              let i2 ← sets.all n
              let i3 ← lift (~~~ i2)
              let i4 ← lift (team &&& i3)
              if i4 != 0#u16
              then ok (core.result.Result.Err Abort.Malformed)
              else
                let b2 ← sets.has team 1#u16
                if b2
                then
                  let i5 ← sets.size team
                  if i5 < 2#usize
                  then ok (core.result.Result.Err Abort.Malformed)
                  else
                    let i6 ← sets.size other
                    if i6 < 2#usize
                    then ok (core.result.Result.Err Abort.Malformed)
                    else
                      let i7 ←
                        core.cmp.Ord.min.trait_default core.cmp.OrdU16 team
                          other
                      let i8 ←
                        core.cmp.Ord.max.trait_default core.cmp.OrdU16 team other
                      let y ←
                        lift (Std.Array.to_slice (Array.make 2#usize [ i7, i8 ]
                          : Array Std.U16 2#usize))
                      let ret := alloc.slice.Slice.into_vec y
                      ok (core.result.Result.Ok
                        { form, row, t, n, team, blocks := ret })
                else ok (core.result.Result.Err Abort.Malformed)

/-- [ogive::describe::read_terms]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.read_terms
  (b : Slice Std.U8) : Result (core.result.Result describe.Terms Abort) := do
  let i ← Slice.index_usize b 1#usize
  match i with
  | 0#uscalar =>
    let i1 ← Slice.index_usize b 2#usize
    let o ← params.Row.find i1
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some row =>
      let i2 ← Slice.index_usize b 3#usize
      let i3 ← lift (core.convert.num.FromU16U8.from i2)
      let i4 ← Slice.index_usize b 4#usize
      let i5 ← lift (core.convert.num.FromU16U8.from i4)
      let i6 ← Slice.index_usize b 6#usize
      let i7 ← Slice.index_usize b 7#usize
      let i8 ←
        lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i6, i7 ]))
      describe.terms params.Form.Three row i3 i5 i8
  | 1#uscalar =>
    let i1 ← Slice.index_usize b 2#usize
    let o ← params.Row.find i1
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some row =>
      let i2 ← Slice.index_usize b 3#usize
      let i3 ← lift (core.convert.num.FromU16U8.from i2)
      let i4 ← Slice.index_usize b 4#usize
      let i5 ← lift (core.convert.num.FromU16U8.from i4)
      let i6 ← Slice.index_usize b 6#usize
      let i7 ← Slice.index_usize b 7#usize
      let i8 ←
        lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i6, i7 ]))
      describe.terms params.Form.Pairs row i3 i5 i8
  | 2#uscalar =>
    let i1 ← Slice.index_usize b 2#usize
    let o ← params.Row.find i1
    match o with
    | none => ok (core.result.Result.Err Abort.Malformed)
    | some row =>
      let i2 ← Slice.index_usize b 3#usize
      let i3 ← lift (core.convert.num.FromU16U8.from i2)
      let i4 ← Slice.index_usize b 4#usize
      let i5 ← lift (core.convert.num.FromU16U8.from i4)
      let i6 ← Slice.index_usize b 6#usize
      let i7 ← Slice.index_usize b 7#usize
      let i8 ←
        lift (core.num.U16.from_le_bytes (Array.make 2#usize [ i6, i7 ]))
      describe.terms params.Form.Slots row i3 i5 i8
  | _ => ok (core.result.Result.Err Abort.Malformed)

/-- [ogive::describe::place_of]: loop body 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop_body]
def _root_.ogive.describe.place_of_loop.body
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
      let b ← wipe.same s vk
      if b
      then
        let i ← lift (UScalar.cast .U16 j)
        let found1 ← i + 1#u16
        ok (cont (iter1, found1))
      else ok (cont (iter1, found))
    else ok (cont (iter1, found))

/-- [ogive::describe::place_of]: loop 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop]
def _root_.ogive.describe.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (keys : Slice (alloc.vec.Vec Std.U8))
  (vk : Slice Std.U8) (found : Std.U16) :
  Result Std.U16
  := do
  loop
    (fun (iter1, found1) => describe.place_of_loop.body keys vk iter1 found1)
    (iter, found)

/-- [ogive::describe::place_of]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.place_of
  (keys : Slice (alloc.vec.Vec Std.U8)) (vk : Slice Std.U8) :
  Result Std.U16
  := do
  let i := Slice.len keys
  describe.place_of_loop { start := 0#usize, «end» := i } keys vk 0#u16

/-- [ogive::describe::read_keys]: loop body 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop_body]
def _root_.ogive.describe.read_keys_loop.body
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
    let i ← ext.IDENTITY * j
    let i1 ← «at» + i
    let i2 ← j + 1#usize
    let i3 ← ext.IDENTITY * i2
    let i4 ← «at» + i3
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := i1, «end» := i4 }
    let vk ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let s1 := alloc.vec.Vec.deref keys
    let s2 := alloc.vec.Vec.deref vk
    let i5 ← describe.place_of s1 s2
    let keys1 ← alloc.vec.Vec.push keys vk
    ok (cont (iter1, keys1, distinct && (i5 = 0#u16)))

/-- [ogive::describe::read_keys]: loop 0:
    Source: 'ogive/src/describe.rs' -/
@[rust_loop]
def _root_.ogive.describe.read_keys_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) («at» : Std.Usize)
  (keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (distinct : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, keys1, distinct1) => describe.read_keys_loop.body b «at» iter1
      keys1 distinct1)
    (iter, keys, distinct)

/-- [ogive::describe::read_keys]:
    Source: 'ogive/src/describe.rs' -/
@[reducible]
def _root_.ogive.describe.read_keys
  (b : Slice Std.U8) («at» : Std.Usize) (n : Std.Usize) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  describe.read_keys_loop { start := 0#usize, «end» := n } b «at»
    (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true

/-- [ogive::describe::{ogive::describe::Description}::read]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.Description.read
  (b : Slice Std.U8) :
  Result (core.result.Result describe.Description Abort)
  := do
  let i := Slice.len b
  if i < describe.HEAD
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i1 ← Slice.index_usize b 0#usize
    if i1 != describe.VERSION
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let r ← describe.read_terms b
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i2 ← Slice.index_usize b 5#usize
        let i3 ← lift (core.convert.num.FromUsizeU8.from i2)
        let «at» ← describe.HEAD + i3
        let n ← lift (core.convert.num.FromUsizeU16.from val.n)
        let i4 := Slice.len b
        let i5 ← ext.IDENTITY * n
        let i6 ← «at» + i5
        if i4 != i6
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let (keys, distinct) ← describe.read_keys b «at» n
          if distinct
          then
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 b
            let a ← describe.description_id b
            ok (core.result.Result.Ok
              { bytes := v, terms := val, keys, did := a })
          else ok (core.result.Result.Err Abort.Malformed)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          describe.Description (core.convert.FromSame Abort) residual

/-- [ogive::describe::{ogive::describe::Description}::party_of]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.Description.party_of
  (self : describe.Description) (seed : Array Std.U8 32#usize) :
  Result (core.result.Result Std.U16 Abort)
  := do
  let s := alloc.vec.Vec.deref self.keys
  let r ← describe.identity_key seed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let w ←
      wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val
    let s1 := alloc.vec.Vec.deref w
    let i ← describe.place_of s s1
    if i = 0#u16
    then ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Ok i)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.U16 (core.convert.FromSame Abort) residual

/-- [ogive::describe::{ogive::describe::Description}::key]:
    Source: 'ogive/src/describe.rs' -/
def _root_.ogive.describe.Description.key
  (self : describe.Description) (j : Std.U16) : Result (Slice Std.U8) := do
  let i ← lift (core.convert.num.FromUsizeU16.from j)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i1
  ok (alloc.vec.Vec.deref v)

end ogive
