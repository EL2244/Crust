-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Field
import Rust.Gyre.Funs.Message
import Rust.Gyre.Funs.Poly
import Rust.Gyre.Funs.Task
import Rust.Gyre.Funs.Wire
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::links::{gyre::links::Topic}::on]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Topic.on
  (self : links.Topic) (body : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ self.kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ← lift (Array.to_slice self.session)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let s1 ← lift (Array.to_slice self.view)
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1
  let s2 ← lift (Array.to_slice body)
  let ret3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s2
  let s3 := alloc.vec.Vec.deref ret3
  hash.digest message.OF_STATEMENT s3

/-- [gyre::links::{gyre::links::Links}::tags]: loop body 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.tags_loop.body
  (i : Std.U32) (v : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (statement : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    if i2 != i
    then
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 i1
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          i1
      let a2 ← hash.tag a1 a i i3 statement
      let s ← lift (Array.to_slice a2)
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre::links::{gyre::links::Links}::tags]: loop 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.tags_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (out : alloc.vec.Vec Std.U8)
  (statement : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => links.Links.tags_loop.body i v a v1 statement iter1
      out1)
    (iter, out)

/-- [gyre::links::{gyre::links::Links}::tags]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.tags
  (self : links.Links) (out : alloc.vec.Vec Std.U8)
  (statement : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len self.members
  links.Links.tags_loop { start := 0#usize, «end» := i } self.me self.members
    self.session self.sending out statement

/-- [gyre::links::{gyre::links::Links}::senders]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.senders
  (self : links.Links) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result (Option ((alloc.vec.Vec Std.U32) × Std.Usize))
  := do
  let s := alloc.vec.Vec.deref self.members
  let o ← wire.parties_at bytes «at» s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := Slice.len bytes
    let i1 ← «at» + 1#usize
    let i2 := alloc.vec.Vec.len val
    let i3 ← 33#usize * i2
    let i4 ← i1 + i3
    if i = i4
    then ok (some (val, 32#usize))
    else
      let i5 := Slice.len bytes
      let i6 ← «at» + 1#usize
      let i7 ← 1#usize + task.ID_SIG_BYTES
      let i8 := alloc.vec.Vec.len val
      let i9 ← i7 * i8
      let i10 ← i6 + i9
      if i5 = i10
      then ok (some (val, task.ID_SIG_BYTES))
      else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      ((alloc.vec.Vec Std.U32) × Std.Usize) residual

/-- [gyre::links::{gyre::links::Links}::valid]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.valid
  (self : links.Links) (who : task.Committee) (sender : Std.U32)
  (statement : Array Std.U8 64#usize) (bytes : Slice Std.U8) («at» : Std.Usize)
  (size : Std.Usize) :
  Result Bool
  := do
  if sender = self.me
  then ok false
  else
    if size = 32#usize
    then
      let s := alloc.vec.Vec.deref self.members
      let i ← wire.place s sender
      let key ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) self.checking i
      let a ← hash.tag key self.session sender self.me statement
      let a1 ← wire.seed_at bytes «at»
      wire.equal a a1
    else
      let i ← «at» + size
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
          { start := «at», «end» := i }
      task.Committee.signed who sender message.STATEMENT statement s

/-- [gyre::links::{gyre::links::Links}::quorum]: loop body 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.quorum_loop.body
  (self : links.Links) (who : task.Committee) (bytes : Slice Std.U8)
  (size : Std.Usize) (parties : alloc.vec.Vec Std.U32)
  (statement : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        parties k
    let i1 := alloc.vec.Vec.len parties
    let i2 ← 1#usize + i1
    let i3 ← size * k
    let i4 ← i2 + i3
    let b ← links.Links.valid self who i statement bytes i4 size
    if b
    then let count1 ← count + 1#usize
         ok (cont (iter1, count1))
    else ok (cont (iter1, count))

/-- [gyre::links::{gyre::links::Links}::quorum]: loop 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.quorum_loop
  (iter : core.ops.range.Range Std.Usize) (self : links.Links)
  (who : task.Committee) (bytes : Slice Std.U8) (size : Std.Usize)
  (parties : alloc.vec.Vec Std.U32) (statement : Array Std.U8 64#usize)
  (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => links.Links.quorum_loop.body self who bytes size
      parties statement iter1 count1)
    (iter, count)

/-- [gyre::links::{gyre::links::Links}::quorum]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.quorum
  (self : links.Links) (who : task.Committee) (bytes : Slice Std.U8)
  (topic : links.Topic) :
  Result Bool
  := do
  let o ← links.Links.senders self bytes 0#usize
  match o with
  | none => ok false
  | some p =>
    let a := Array.repeat 64#usize 0#u8
    let (parties, size) := p
    let statement ← links.Topic.on topic a
    let i := alloc.vec.Vec.len parties
    let count ←
      links.Links.quorum_loop { start := 0#usize, «end» := i } self who bytes
        size parties statement 1#usize
    ok (count >= who.t)

/-- [gyre::links::{gyre::links::Links}::open]: loop body 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.open_loop0.body
  (who : task.Committee) (bytes : Slice Std.U8) (len : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (vectors : alloc.vec.Vec field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    field.Shares)) (alloc.vec.Vec field.Shares))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done vectors)
  | some k =>
    let i ← 1#usize + who.f
    let i1 ← k * size
    let i2 ← i + i1
    let o1 ← wire.unpack bytes i2 len
    match o1 with
    | none => ok (cont (iter1, vectors))
    | some v =>
      let vectors1 ← alloc.vec.Vec.push vectors v
      ok (cont (iter1, vectors1))

/-- [gyre::links::{gyre::links::Links}::open]: loop 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.open_loop0
  (who : task.Committee) (iter : core.ops.range.Range Std.Usize)
  (bytes : Slice Std.U8) (len : Std.Usize) (size : Std.Usize)
  (vectors : alloc.vec.Vec field.Shares) :
  Result (alloc.vec.Vec field.Shares)
  := do
  loop
    (fun (iter1, vectors1) => links.Links.open_loop0.body who bytes len size
      iter1 vectors1)
    (iter, vectors)

/-- [gyre::links::{gyre::links::Links}::open]: loop body 1:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.open_loop1.body
  (who : task.Committee) (i : Std.U32) (v : alloc.vec.Vec Std.U32)
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (a1 : Array Std.U8 32#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (bytes : Slice Std.U8)
  (topic : links.Topic) (base : alloc.vec.Vec Std.U32) (len : Std.Usize)
  («at» : Std.Usize) (parties : alloc.vec.Vec Std.U32) (each : Std.Usize)
  (vectors : alloc.vec.Vec field.Shares)
  (iter : core.ops.range.Range Std.Usize) (count : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done count)
  | some k =>
    let i3 ← 2#usize * who.f
    if count <= i3
    then
      let s := alloc.vec.Vec.deref base
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          parties k
      let v6 ← poly.weights s i4
      let s1 := alloc.vec.Vec.deref v6
      let s2 := alloc.vec.Vec.deref vectors
      let point ← poly.combine s1 s2 len
      let s3 := alloc.vec.Vec.deref point
      let v7 ← wire.packed s3
      let s4 := alloc.vec.Vec.deref v7
      let a4 ← hash.digest message.OF_BODY s4
      let statement ← links.Topic.on topic a4
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          parties k
      let i6 ← «at» + 1#usize
      let i7 := alloc.vec.Vec.len parties
      let i8 ← i6 + i7
      let i9 ← each * k
      let i10 ← i8 + i9
      let b ←
        links.Links.valid
          {
            me := i,
            members := v,
            session := a,
            pad := v1,
            sending := v2,
            checking := v3
          }
          {
            f := i1,
            t := i2,
            label := a1,
            origin := a2,
            parent := a3,
            keys := v4,
            links := v5
          } i5 statement bytes i10 each
      if b
      then let count1 ← count + 1#usize
           ok (cont (iter1, count1))
      else ok (cont (iter1, count))
    else ok (cont (iter1, count))

/-- [gyre::links::{gyre::links::Links}::open]: loop 1:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.open_loop1
  (who : task.Committee) (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v2 : alloc.vec.Vec (Array Std.U8 32#usize))
  (v3 : alloc.vec.Vec (Array Std.U8 32#usize)) (i1 : Std.Usize)
  (i2 : Std.Usize) (a1 : Array Std.U8 32#usize) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (bytes : Slice Std.U8)
  (topic : links.Topic) (base : alloc.vec.Vec Std.U32) (len : Std.Usize)
  («at» : Std.Usize) (parties : alloc.vec.Vec Std.U32) (each : Std.Usize)
  (vectors : alloc.vec.Vec field.Shares) (count : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, count1) => links.Links.open_loop1.body who i v a v1 v2 v3 i1
      i2 a1 a2 a3 v4 v5 bytes topic base len «at» parties each vectors iter1
      count1)
    (iter, count)

/-- [gyre::links::{gyre::links::Links}::open]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.open
  (self : links.Links) (who : task.Committee) (bytes : Slice Std.U8)
  (topic : links.Topic) (own : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let s := alloc.vec.Vec.deref self.members
  let o ← wire.parties_at bytes 0#usize s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let len := Slice.len own
    let i := Slice.len own
    let size ← wire.packed_len i
    let i1 := alloc.vec.Vec.len val
    if i1 != who.f
    then ok none
    else
      let s1 := alloc.vec.Vec.deref val
      let i2 ← wire.place s1 self.me
      if i2 < who.f
      then ok none
      else
        let i3 ← 1#usize + who.f
        let i4 ← who.f * size
        let «at» ← i3 + i4
        let o1 ← links.Links.senders self bytes «at»
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (parties, each) := val1
          let vectors ←
            links.Links.open_loop0 who { start := 0#usize, «end» := who.f }
              bytes len size (alloc.vec.Vec.new field.Shares)
          let i5 := alloc.vec.Vec.len vectors
          if i5 != who.f
          then ok none
          else
            let base ← alloc.vec.Vec.push val self.me
            let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 own
            let vectors1 ← alloc.vec.Vec.push vectors v
            let i6 := alloc.vec.Vec.len parties
            let count ←
              links.Links.open_loop1 who { start := 0#usize, «end» := i6 }
                self.me self.members self.session self.pad self.sending
                self.checking who.f who.t who.label who.origin who.parent
                who.keys who.links bytes topic base len «at» parties each
                vectors1 1#usize
            let i7 ← 2#usize * who.f
            if count > i7
            then
              let s2 := alloc.vec.Vec.deref base
              let v1 ← poly.weights s2 0#u32
              let s3 := alloc.vec.Vec.deref v1
              let s4 := alloc.vec.Vec.deref vectors1
              let s5 ← poly.combine s3 s4 len
              let v2 ← alloc.vec.CloneVec.clone core.clone.CloneU32 s5
              ok (some v2)
            else ok none
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            (alloc.vec.Vec Std.U32) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (alloc.vec.Vec Std.U32) residual

/-- [gyre::links::{gyre::links::Links}::forget_pads]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.forget_pads (self : links.Links) : Result links.Links := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pad
  ok { self with pad := v }

/-- [gyre::links::{gyre::links::Links}::block_parts]: loop body 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.block_parts_loop0.body
  («local» : Slice Std.U32) (weight : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some v1 =>
    let i ← Slice.index_usize «local» v1
    let i1 ← mldsa.ring.mul weight i
    let v2 ← alloc.vec.Vec.push v i1
    ok (cont (iter1, v2))

/-- [gyre::links::{gyre::links::Links}::block_parts]: loop 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.block_parts_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  («local» : Slice Std.U32) (weight : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1) => links.Links.block_parts_loop0.body «local» weight iter1
      v1)
    (iter, v)

/-- [gyre::links::{gyre::links::Links}::block_parts]: loop body 2:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.block_parts_loop1_loop0.body
  (i : Std.U32) («from» : Std.Usize) (other : Std.U32)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (pad : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × field.Shares) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some c =>
    let i1 ← «from» + c
    let part ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i2 ←
      if i < other
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            pad c
        mldsa.ring.add part i3
      else
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            pad c
        mldsa.ring.sub part i3
    let i3 ← «from» + c
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) v
        i3
    let v1 := index_mut_back i2
    ok (cont (iter1, v1, pad))

/-- [gyre::links::{gyre::links::Links}::block_parts]: loop 2:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.block_parts_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec Std.U32) («from» : Std.Usize) (other : Std.U32)
  (pad : field.Shares) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v1, pad1) => links.Links.block_parts_loop1_loop0.body i «from»
      other iter1 v1 pad1)
    (iter, v, pad)

/-- [gyre::links::{gyre::links::Links}::block_parts]: loop body 1:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.block_parts_loop1.body
  (i : Std.U32) (v : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (v2 : alloc.vec.Vec Std.U32)
  (b : Std.U32) («name» : Array Std.U8 64#usize) («from» : Std.Usize)
  (len : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some k =>
    let other ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 k
    if other != i
    then
      let (low, high) ← if i < other
                        then ok (i, other)
                        else ok (other, i)
      let s := alloc.vec.Vec.deref v
      let i1 ← wire.place s other
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v1 i1
      let pad ← hash.pads a1 a low high «name» b len
      let v4 ←
        links.Links.block_parts_loop1_loop0 { start := 0#usize, «end» := len }
          i v3 «from» other pad
      ok (cont (iter1, v4))
    else ok (cont (iter1, v3))

/-- [gyre::links::{gyre::links::Links}::block_parts]: loop 1:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.block_parts_loop1
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec Std.U32) (a : Array Std.U8 64#usize)
  (v1 : alloc.vec.Vec (Array Std.U8 32#usize)) (v2 : alloc.vec.Vec Std.U32)
  (v3 : alloc.vec.Vec Std.U32) (b : Std.U32) («name» : Array Std.U8 64#usize)
  («from» : Std.Usize) (len : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, v4) => links.Links.block_parts_loop1.body i v a v1 v3 b «name»
      «from» len iter1 v4)
    (iter, v2)

/-- [gyre::links::{gyre::links::Links}::block_parts]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.block_parts
  (self : links.Links) (out : field.Shares) («local» : Slice Std.U32)
  («at» : links.Block) (view : Array Std.U8 64#usize) (b : Std.U32) :
  Result field.Shares
  := do
  let s ← lift (Array.to_slice view)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 := alloc.vec.Vec.deref «at».group
  let bytes1 ← wire.put_parties bytes s1
  let s2 := alloc.vec.Vec.deref bytes1
  let «name» ← hash.digest message.OF_GROUP s2
  let «from» := alloc.vec.Vec.len out
  let s3 := alloc.vec.Vec.deref «at».group
  let v ← poly.weights s3 0#u32
  let s4 := alloc.vec.Vec.deref «at».group
  let i ← wire.place s4 self.me
  let weight ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
  let v1 ←
    links.Links.block_parts_loop0 { start := «at».start, «end» := «at».end }
      out «local» weight
  let len ← «at».end - «at».start
  let i1 := alloc.vec.Vec.len «at».group
  let v2 ←
    links.Links.block_parts_loop1 { start := 0#usize, «end» := i1 } self.me
      self.members self.session self.pad v1 «at».group b «name» «from» len
  ok v2

/-- [gyre::links::{gyre::links::Request}::block]: loop body 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Request.block_loop.body
  (v : alloc.vec.Vec Std.U32) (f : Std.Usize) («from» : Std.Usize)
  (size : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (group : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done group)
  | some k =>
    let i ← k + size
    let i1 ← «from» % size
    let i2 ← i - i1
    let i3 ← i2 % size
    let i4 ← 2#usize * f
    if i3 <= i4
    then
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v k
      let group1 ← alloc.vec.Vec.push group i5
      ok (cont (iter1, group1))
    else ok (cont (iter1, group))

/-- [gyre::links::{gyre::links::Request}::block]: loop 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Request.block_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (f : Std.Usize) («from» : Std.Usize) (group : alloc.vec.Vec Std.U32)
  (size : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, group1) => links.Request.block_loop.body v f «from» size iter1
      group1)
    (iter, group)

/-- [gyre::links::{gyre::links::Request}::block]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Request.block
  (self : links.Request) (b : Std.U32) (m : Std.Usize) (f : Std.Usize)
  (n : Std.Usize) :
  Result links.Block
  := do
  let i ← lift (UScalar.cast .Usize b)
  let «from» ← i - 1#usize
  let size := alloc.vec.Vec.len self.active
  let group ←
    links.Request.block_loop { start := 0#usize, «end» := size } self.active f
      «from» (alloc.vec.Vec.new Std.U32) size
  let i1 ← «from» * n
  let i2 ← i1 / m
  let i3 ← «from» + 1#usize
  let i4 ← i3 * n
  let i5 ← i4 / m
  ok { start := i2, «end» := i5, group }

/-- [gyre::links::{gyre::links::Links}::parts]: loop body 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.parts_loop.body
  (self : links.Links) («local» : Slice Std.U32) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (f : Std.Usize) (view : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (parts : field.Shares) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × field.Shares)
    field.Shares)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some k =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1 k
    let i1 := alloc.vec.Vec.len self.members
    let i2 := Slice.len «local»
    let «at» ← links.Request.block { active := v, blocks := v1 } i i1 f i2
    let s := alloc.vec.Vec.deref «at».group
    let i3 ← wire.place s self.me
    let i4 := alloc.vec.Vec.len «at».group
    if i3 < i4
    then
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
          k
      let parts1 ← links.Links.block_parts self parts «local» «at» view i5
      ok (cont (iter1, parts1))
    else ok (cont (iter1, parts))

/-- [gyre::links::{gyre::links::Links}::parts]: loop 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.parts_loop
  (iter : core.ops.range.Range Std.Usize) (self : links.Links)
  («local» : Slice Std.U32) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (f : Std.Usize) (view : Array Std.U8 64#usize)
  (parts : field.Shares) :
  Result field.Shares
  := do
  loop
    (fun (iter1, parts1) => links.Links.parts_loop.body self «local» v v1 f
      view iter1 parts1)
    (iter, parts)

/-- [gyre::links::{gyre::links::Links}::parts]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.parts
  (self : links.Links) (out : alloc.vec.Vec Std.U8) («local» : Slice Std.U32)
  (request : links.Request) (f : Std.Usize) (view : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len «local»
  let parts ← field.Shares.with_room i
  let i1 := alloc.vec.Vec.len request.blocks
  let parts1 ←
    links.Links.parts_loop { start := 0#usize, «end» := i1 } self «local»
      request.active request.blocks f view parts
  let s := alloc.vec.Vec.deref parts1
  let i2 := alloc.vec.Vec.len parts1
  wire.pack out s 0#usize i2

/-- [gyre::links::{gyre::links::Request}::read]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Request.read
  (bytes : Slice Std.U8) («at» : Std.Usize) (members : Slice Std.U32)
  (f : Std.Usize) :
  Result (Option links.Request)
  := do
  let o ← wire.parties_at bytes «at» members
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← «at» + 1#usize
    let i1 := alloc.vec.Vec.len val
    let i2 ← i + i1
    let i3 := Slice.len members
    let v ← wire.numbers i3
    let s := alloc.vec.Vec.deref v
    let o1 ← wire.parties_at bytes i2 s
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i4 := alloc.vec.Vec.len val
      let i5 ← 2#usize * f
      if i4 > i5
      then
        let i6 := Slice.len bytes
        let i7 ← «at» + 2#usize
        let i8 := alloc.vec.Vec.len val
        let i9 ← i7 + i8
        let i10 := alloc.vec.Vec.len val1
        let i11 ← i9 + i10
        if i6 = i11
        then ok (some { active := val, blocks := val1 })
        else ok none
      else ok none
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        links.Request residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      links.Request residual

/-- [gyre::links::{gyre::links::Links}::new]: loop body 1:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.new_loop0_loop0.body
  (other : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (key : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done key)
  | some j =>
    let i ← Array.index_usize other j
    let i1 ← Array.index_usize key j
    let i2 ← lift (i1 ^^^ i)
    let a ← Array.update key j i2
    ok (cont (iter1, a))

/-- [gyre::links::{gyre::links::Links}::new]: loop 1:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 32#usize)
  (other : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, key1) => links.Links.new_loop0_loop0.body other iter1 key1)
    (iter, key)

/-- [gyre::links::{gyre::links::Links}::new]: loop body 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop_body]
def _root_.gyre.links.Links.new_loop0.body
  (session : Array Std.U8 64#usize) (me : Std.U32) (members : Slice Std.U32)
  (made : Slice (Array Std.U8 32#usize))
  (received : Slice (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (pad : alloc.vec.Vec (Array Std.U8 32#usize))
  (sending : alloc.vec.Vec (Array Std.U8 32#usize))
  (checking : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)) ×
    (alloc.vec.Vec (Array Std.U8 32#usize))) ((alloc.vec.Vec (Array Std.U8
    32#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pad, sending, checking))
  | some i =>
    let a ← Slice.index_usize made i
    let i1 ← Slice.index_usize members i
    let key ← hash.pad_half a session me i1
    let a1 ← Slice.index_usize received i
    let i2 ← Slice.index_usize members i
    let other ← hash.pad_half a1 session i2 me
    let key1 ←
      links.Links.new_loop0_loop0 { start := 0#usize, «end» := 32#usize } key
        other
    let pad1 ← alloc.vec.Vec.push pad key1
    let a2 ← Slice.index_usize received i
    let i3 ← Slice.index_usize members i
    let a3 ← hash.tag_key a2 session i3 me
    let sending1 ← alloc.vec.Vec.push sending a3
    let a4 ← Slice.index_usize made i
    let i4 ← Slice.index_usize members i
    let a5 ← hash.tag_key a4 session me i4
    let checking1 ← alloc.vec.Vec.push checking a5
    ok (cont (iter1, pad1, sending1, checking1))

/-- [gyre::links::{gyre::links::Links}::new]: loop 0:
    Source: 'gyre/src/links.rs' -/
@[rust_loop]
def _root_.gyre.links.Links.new_loop0
  (iter : core.ops.range.Range Std.Usize) (session : Array Std.U8 64#usize)
  (me : Std.U32) (members : Slice Std.U32)
  (made : Slice (Array Std.U8 32#usize))
  (received : Slice (Array Std.U8 32#usize))
  (pad : alloc.vec.Vec (Array Std.U8 32#usize))
  (sending : alloc.vec.Vec (Array Std.U8 32#usize))
  (checking : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, pad1, sending1, checking1) => links.Links.new_loop0.body
      session me members made received iter1 pad1 sending1 checking1)
    (iter, pad, sending, checking)

/-- [gyre::links::{gyre::links::Links}::new]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.new
  (session : Array Std.U8 64#usize) (me : Std.U32) (members : Slice Std.U32)
  (made : Slice (Array Std.U8 32#usize))
  (received : Slice (Array Std.U8 32#usize)) :
  Result links.Links
  := do
  let n := Slice.len members
  let pad := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) n
  let sending := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) n
  let checking := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) n
  let i := Slice.len members
  let (pad1, sending1, checking1) ←
    links.Links.new_loop0 { start := 0#usize, «end» := i } session me members
      made received pad sending checking
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU32 members
  ok
    {
      me,
      members := v,
      session,
      pad := pad1,
      sending := sending1,
      checking := checking1
    }

/-- [gyre::links::{impl core::ops::drop::Drop for gyre::links::Links}::drop]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Links.Insts.CoreOpsDropDrop.drop
  (self : links.Links) : Result links.Links := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pad
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.sending
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.checking
  ok { self with pad := v, sending := v1, checking := v2 }

/-- [gyre::links::{gyre::links::Request}::put]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Request.put
  (self : links.Request) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref self.active
  let out1 ← wire.put_parties out s
  let s1 := alloc.vec.Vec.deref self.blocks
  wire.put_parties out1 s1

/-- Trait implementation: [gyre::links::{impl core::ops::drop::Drop for gyre::links::Links}]
    Source: 'gyre/src/links.rs' -/
@[reducible]
def _root_.gyre.links.Links.Insts.CoreOpsDropDrop : core.ops.drop.Drop links.Links := {
  drop := links.Links.Insts.CoreOpsDropDrop.drop
}

/-- [gyre::links::{impl core::clone::Clone for gyre::links::Topic}::clone]:
    Source: 'gyre/src/links.rs' -/
def _root_.gyre.links.Topic.Insts.CoreCloneClone.clone
  (self : links.Topic) : Result links.Topic := do
  ok self

/-- Trait implementation: [gyre::links::{impl core::clone::Clone for gyre::links::Topic}]
    Source: 'gyre/src/links.rs' -/
@[reducible]
def _root_.gyre.links.Topic.Insts.CoreCloneClone : core.clone.Clone links.Topic := {
  clone := links.Topic.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::links::{impl core::marker::Copy for gyre::links::Topic}]
    Source: 'gyre/src/links.rs' -/
@[reducible]
def _root_.gyre.links.Topic.Insts.CoreMarkerCopy : core.marker.Copy links.Topic := {
  cloneInst := links.Topic.Insts.CoreCloneClone
}

end gyre
