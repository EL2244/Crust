-- Written by code/translate.sh from the crate gyre. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Gyre.Types
import Rust.Gyre.Ext
import Rust.Gyre.Funs.Check
import Rust.Gyre.Funs.Circuit
import Rust.Gyre.Funs.CoreSrcOption
import Rust.Gyre.Funs.Finish
import Rust.Gyre.Funs.Message
import Rust.Gyre.Funs.Wire
import Rust.Gyre.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace gyre

variable [X : Ext]

/-- [gyre::task::{gyre::task::Committee}::signed]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.signed
  (self : task.Committee) (party : Std.U32) (purpose : Slice Std.U8)
  (what : Array Std.U8 64#usize) (sig : Slice Std.U8) :
  Result Bool
  := do
  let i ← lift (UScalar.cast .Usize party)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i1
  let s := alloc.vec.Vec.deref v
  let s1 ← lift (Array.to_slice what)
  mldsa.verify.verify mldsa.params.Set.MlDsa87 s purpose s1 sig

/-- [gyre::task::ID_SIG_BYTES]
    Source: 'gyre/src/task.rs' -/
@[global_simps, irreducible] def _root_.gyre.task.ID_SIG_BYTES : Std.Usize := 4627#usize

/-- [gyre::task::{gyre::task::Committee}::all_signed]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.all_signed_loop.body
  (self : task.Committee) (parties : Slice Std.U32) (purpose : Slice Std.U8)
  (what : Array Std.U8 64#usize) (bytes : Slice Std.U8) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some k =>
    let i ← Slice.index_usize parties k
    let i1 ← k * task.ID_SIG_BYTES
    let i2 ← «at» + i1
    let i3 ← k + 1#usize
    let i4 ← i3 * task.ID_SIG_BYTES
    let i5 ← «at» + i4
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) bytes { start := i2, «end» := i5 }
    let b ← task.Committee.signed self i purpose what s
    if b
    then ok (cont (iter1, ok1))
    else ok (cont (iter1, false))

/-- [gyre::task::{gyre::task::Committee}::all_signed]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.all_signed_loop
  (iter : core.ops.range.Range Std.Usize) (self : task.Committee)
  (parties : Slice Std.U32) (purpose : Slice Std.U8)
  (what : Array Std.U8 64#usize) (bytes : Slice Std.U8) («at» : Std.Usize)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => task.Committee.all_signed_loop.body self parties
      purpose what bytes «at» iter1 ok2)
    (iter, ok1)

/-- [gyre::task::{gyre::task::Committee}::all_signed]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.all_signed
  (self : task.Committee) (parties : Slice Std.U32) (purpose : Slice Std.U8)
  (what : Array Std.U8 64#usize) (bytes : Slice Std.U8) («at» : Std.Usize) :
  Result Bool
  := do
  let i := Slice.len parties
  task.Committee.all_signed_loop { start := 0#usize, «end» := i } self parties
    purpose what bytes «at» true

/-- [gyre::transport::LINK_BYTES]
    Source: 'gyre/src/transport.rs' -/
@[global_simps, irreducible]
def _root_.gyre.transport.LINK_BYTES : Result Std.Usize := do
  let i ← ext.KEM_BYTES
  i + task.ID_SIG_BYTES

/-- [gyre::task::{gyre::task::Committee}::linked]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.linked_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (whole : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done whole)
  | some k =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v k
    let i := alloc.vec.Vec.len v1
    let i1 ← transport.LINK_BYTES
    if i != i1
    then ok (cont (iter1, false))
    else ok (cont (iter1, whole))

/-- [gyre::task::{gyre::task::Committee}::linked]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.linked_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (whole : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, whole1) => task.Committee.linked_loop.body v iter1 whole1)
    (iter, whole)

/-- [gyre::task::{gyre::task::Committee}::linked]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.linked (self : task.Committee) : Result Bool := do
  let i := alloc.vec.Vec.len self.links
  let i1 := alloc.vec.Vec.len self.keys
  let i2 := alloc.vec.Vec.len self.links
  task.Committee.linked_loop { start := 0#usize, «end» := i2 } self.links (i =
    i1)

/-- [gyre::task::{gyre::task::Committee}::joined]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.joined_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s := alloc.vec.Vec.deref v1
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [gyre::task::{gyre::task::Committee}::joined]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.joined_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => task.Committee.joined_loop.body v iter1 bytes1)
    (iter, bytes)

/-- [gyre::task::{gyre::task::Committee}::joined]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.joined
  (self : task.Committee) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice self.label)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.origin)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let s2 ← lift (Array.to_slice self.parent)
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s2
  let i ← lift (UScalar.cast .U8 self.f)
  let i1 ← lift (UScalar.cast .U8 self.t)
  let i2 := alloc.vec.Vec.len self.keys
  let i3 ← lift (UScalar.cast .U8 i2)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ i, i1, i3 ]))
  let bytes3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes2 s3
  let i4 := alloc.vec.Vec.len self.keys
  let bytes4 ←
    task.Committee.joined_loop { start := 0#usize, «end» := i4 } self.keys
      bytes3
  let s4 := alloc.vec.Vec.deref bytes4
  hash.digest message.OF_PURPOSE s4

/-- [gyre::task::{gyre::task::Committee}::in_range]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.in_range (self : task.Committee) : Result Bool := do
  let n := alloc.vec.Vec.len self.keys
  if self.f >= 1#usize
  then
    if self.f <= 64#usize
    then
      let i ← 2#usize * self.f
      if i < self.t
      then if self.t <= n
           then ok (n <= 128#usize)
           else ok false
      else ok false
    else ok false
  else ok false

/-- [gyre::task::ID_BYTES]
    Source: 'gyre/src/task.rs' -/
@[global_simps, irreducible] def _root_.gyre.task.ID_BYTES : Std.Usize := 2592#usize

/-- [gyre::task::{gyre::task::Committee}::sized]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.sized_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let i1 := alloc.vec.Vec.len v1
    if i1 != task.ID_BYTES
    then ok (cont (iter1, false))
    else ok (cont (iter1, ok1))

/-- [gyre::task::{gyre::task::Committee}::sized]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => task.Committee.sized_loop.body v iter1 ok2)
    (iter, ok1)

/-- [gyre::task::{gyre::task::Committee}::sized]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.sized
  (self : task.Committee) : Result (Option (Array Std.U8 64#usize)) := do
  let ok1 ← task.Committee.in_range self
  let i := alloc.vec.Vec.len self.keys
  let ok2 ←
    task.Committee.sized_loop { start := 0#usize, «end» := i } self.keys ok1
  if ok2
  then let a ← task.Committee.joined self
       ok (some a)
  else ok none

/-- [gyre::task::{gyre::task::Committee}::has_link]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.has_link
  (self : task.Committee) (party : Std.U32) : Result Bool := do
  let «at» ← lift (UScalar.cast .Usize party)
  if «at» >= 1#usize
  then
    let i := alloc.vec.Vec.len self.links
    if «at» <= i
    then
      let i1 ← «at» - 1#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.links i1
      let i2 := alloc.vec.Vec.len v
      let i3 ← transport.LINK_BYTES
      ok (i2 = i3)
    else ok false
  else ok false

/-- [gyre::task::{gyre::task::Committee}::link_key]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.link_key
  (self : task.Committee) (party : Std.U32) : Result (Slice Std.U8) := do
  let b ← task.Committee.has_link self party
  if b
  then
    let i ← lift (UScalar.cast .Usize party)
    let i1 ← i - 1#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.links i1
    let i2 ← ext.KEM_BYTES
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := i2 }
  else
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) self.label
      { «end» := 0#usize }

/-- [gyre::task::{gyre::task::Committee}::name]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.name_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i2 =>
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← i3 + 1#u32
    let s ←
      task.Committee.link_key
        {
          f := i,
          t := i1,
          label := a,
          origin := a1,
          parent := a2,
          keys := v,
          links := v1
        } i4
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [gyre::task::{gyre::task::Committee}::name]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.name_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => task.Committee.name_loop.body i i1 a a1 a2 v v1
      iter1 bytes1)
    (iter, bytes)

/-- [gyre::task::{gyre::task::Committee}::name]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.name
  (self : task.Committee) : Result (Array Std.U8 64#usize) := do
  let o ← task.Committee.sized self
  match o with
  | none => ok (Array.repeat 64#usize 0#u8)
  | some purpose =>
    let b ← task.Committee.linked self
    if b
    then
      let s ← lift (Array.to_slice purpose)
      let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let i := alloc.vec.Vec.len self.keys
      let bytes1 ←
        task.Committee.name_loop { start := 0#usize, «end» := i } self.f 
          self.t self.label self.origin self.parent self.keys self.links bytes
      let s1 := alloc.vec.Vec.deref bytes1
      hash.digest message.OF_RECORD s1
    else ok (Array.repeat 64#usize 0#u8)

/-- [gyre::task::{gyre::task::Committee}::parties]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.parties
  (self : task.Committee) : Result (alloc.vec.Vec Std.U32) := do
  let i := alloc.vec.Vec.len self.keys
  wire.numbers i

/-- [gyre::task::key_name]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.key_name (key : finish.Key) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice key.rho)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 := alloc.vec.Vec.deref key.t
  let bytes1 ← wire.pack bytes s1 0#usize circuit.N2
  let s2 := alloc.vec.Vec.deref bytes1
  hash.digest message.OF_KEY s2

/-- [gyre::task::{impl core::cmp::PartialEq<gyre::task::Kind> for gyre::task::Kind}::eq]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : task.Kind) (other : task.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [gyre::transport::code]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.code («by» : Std.U32) (against : Std.U32) : Result Std.U32 := do
  let i ← 256#u32 * «by»
  i + against

/-- [gyre::transport::OBJECTION_BYTES]
    Source: 'gyre/src/transport.rs' -/
@[global_simps, irreducible]
def _root_.gyre.transport.OBJECTION_BYTES : Result Std.Usize := 2#usize + task.ID_SIG_BYTES

/-- [gyre::transport::objection_statement]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.objection_statement
  (who : task.Committee) («by» : Std.U32) (against : Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← task.Committee.link_key who «by»
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let i ← lift (UScalar.cast .Usize against)
  let i1 ← i - 1#usize
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) who.keys i1
  let s1 := alloc.vec.Vec.deref v
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let s2 := alloc.vec.Vec.deref bytes1
  hash.digest message.OF_OBJECTION s2

/-- [gyre::transport::objection_holds]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.objection_holds
  (who : task.Committee) (within : Slice Std.U32) (bytes : Slice Std.U8)
  («at» : Std.Usize) :
  Result Bool
  := do
  let i ← Slice.index_usize bytes «at»
  let «by» ← lift (UScalar.cast .U32 i)
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize bytes i1
  let against ← lift (UScalar.cast .U32 i2)
  if «by» = against
  then ok false
  else
    let i3 ← wire.place within «by»
    let i4 := Slice.len within
    if i3 = i4
    then ok false
    else
      let i5 ← wire.place within against
      let i6 := Slice.len within
      if i5 = i6
      then ok false
      else
        let a ← transport.objection_statement who «by» against
        let i7 ← «at» + 2#usize
        let i8 ← transport.OBJECTION_BYTES
        let i9 ← «at» + i8
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes
            { start := i7, «end» := i9 }
        task.Committee.signed who «by» message.OBJECTION a s

/-- [gyre::transport::objections_at]: loop body 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop_body]
def _root_.gyre.transport.objections_at_loop.body
  (who : task.Committee) (within : Slice Std.U32) (bytes : Slice Std.U8)
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) (ok1 : Bool) (last : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × Bool × Std.U32) ((alloc.vec.Vec Std.U32) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, ok1))
  | some k =>
    let i ← transport.OBJECTION_BYTES
    let i1 ← k * i
    let here ← «at» + i1
    let i2 ← Slice.index_usize bytes here
    let i3 ← lift (UScalar.cast .U32 i2)
    let i4 ← here + 1#usize
    let i5 ← Slice.index_usize bytes i4
    let i6 ← lift (UScalar.cast .U32 i5)
    let this ← transport.code i3 i6
    let (ok2, iter2) ←
      if this <= last
      then ok (false, iter1)
      else
        if ok1
        then
          do
          let b ← transport.objection_holds who within bytes here
          ok (b, iter1)
        else ok (false, iter1)
    let out1 ← alloc.vec.Vec.push out this
    ok (cont (iter2, out1, ok2, this))

/-- [gyre::transport::objections_at]: loop 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop]
def _root_.gyre.transport.objections_at_loop
  (iter : core.ops.range.Range Std.Usize) (who : task.Committee)
  (within : Slice Std.U32) (bytes : Slice Std.U8) («at» : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (ok1 : Bool) (last : Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × Bool)
  := do
  loop
    (fun (iter1, out1, ok2, last1) => transport.objections_at_loop.body who
      within bytes «at» iter1 out1 ok2 last1)
    (iter, out, ok1, last)

/-- [gyre::transport::objections_at]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.objections_at
  (who : task.Committee) (within : Slice Std.U32) (bytes : Slice Std.U8)
  («at» : Std.Usize) :
  Result (Option (alloc.vec.Vec Std.U32))
  := do
  let i := Slice.len bytes
  if «at» > i
  then ok none
  else
    let i1 := Slice.len bytes
    let i2 ← i1 - «at»
    let i3 ← transport.OBJECTION_BYTES
    let i4 ← i2 % i3
    if i4 != 0#usize
    then ok none
    else
      let i5 := Slice.len bytes
      let i6 ← i5 - «at»
      let i7 ← transport.OBJECTION_BYTES
      let i8 ← i6 / i7
      let (out, ok1) ←
        transport.objections_at_loop { start := 0#usize, «end» := i8 } who
          within bytes «at» (alloc.vec.Vec.new Std.U32) true 0#u32
      if ok1
      then ok (some out)
      else ok none

/-- [gyre::transport::objected]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.objected
  (shape : deal.Shape) (dealer : Std.U32) (member1 : Std.U32) :
  Result Bool
  := do
  let s := alloc.vec.Vec.deref shape.objections
  let i ← transport.code member1 dealer
  let i1 ← wire.place s i
  let i2 := alloc.vec.Vec.len shape.objections
  ok (i1 < i2)

/-- [gyre::task::{gyre::task::Task}::name]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.name (self : task.Task) : Result (Array Std.U8 64#usize) := do
  let i := read_discriminant self.kind
  let i1 ← lift (IScalar.hcast .U8 i)
  let i2 ← lift (UScalar.cast .U8 self.attempts)
  let i3 ← lift (UScalar.cast .U8 self.at_once)
  let i4 := read_discriminant self.form
  let i5 ← lift (IScalar.hcast .U8 i4)
  let y ←
    lift (Std.Array.to_slice (Array.make 4#usize [ i1, i2, i3, i5 ] : Array
      Std.U8 4#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← task.Committee.name self.committee
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let bytes ←
    match self.sharing with
    | none => ok ret1
    | some sharing =>
      do
      let s1 ← lift (Array.to_slice sharing.name)
      let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1
      let a1 ← task.key_name sharing.key
      let s2 ← lift (Array.to_slice a1)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret2 s2
  let bytes1 ←
    match self.target with
    | none => ok bytes
    | some next =>
      do
      let a1 ← task.Committee.name next
      let s1 ← lift (Array.to_slice a1)
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let s1 := alloc.vec.Vec.deref bytes1
  hash.digest message.OF_TASK s1

/-- [gyre::task::{gyre::task::Sharing}::certificate]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Sharing.certificate
  (self : task.Sharing) (task1 : Array Std.U8 64#usize) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice task1)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 := alloc.vec.Vec.deref self.key.encoded
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let s2 ← lift (Array.to_slice self.name)
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s2
  let s3 := alloc.vec.Vec.deref bytes2
  hash.digest message.OF_CERTIFICATE s3

/-- [gyre::task::{gyre::task::Sharing}::made]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Sharing.made
  (session : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  (key : finish.Key) :
  Result task.Sharing
  := do
  let s ← lift (Array.to_slice session)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice view)
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s1
  let a ← task.key_name key
  let s2 ← lift (Array.to_slice a)
  let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1 s2
  let s3 := alloc.vec.Vec.deref bytes2
  let a1 ← hash.digest message.OF_SHARING s3
  ok { key, «name» := a1 }

/-- [gyre::task::{gyre::task::Identity}::sign_under]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Identity.sign_under
  (self : task.Identity) (purpose : Slice Std.U8)
  (what : Array Std.U8 64#usize) (hedge : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 task.ID_SIG_BYTES
  let s := alloc.vec.Vec.deref self.public
  let a ← hash.digest message.OF_IDENTITY s
  let coins ← hash.sign_coins self.coins a hedge what
  let s1 := alloc.vec.Vec.deref self.secret
  let s2 ← lift (Array.to_slice what)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
  let (_, s4) ← mldsa.sign.sign mldsa.params.Set.MlDsa87 s1 purpose s2 coins s3
  ok (deref_mut_back s4)

/-- [gyre::transport::link_to]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.link_to
  (link : Array Std.U8 64#usize) (key : Slice Std.U8) :
  Result (Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
    32#usize))))
  := do
  let a ← hash.digest message.OF_LINK_KEY key
  let a1 ← hash.link_coins link a
  ext.encapsulate key a1

/-- [gyre::task::{gyre::task::Task}::work_values]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.work_values (self : task.Task) : Result Std.Usize := do
  match self.target with
  | none =>
    let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq self.kind task.Kind.Keygen
    if b
    then circuit.KEY_VALUES
    else let i ← circuit.attempt_values self.form
         self.attempts * i
  | some next => next.f * circuit.N1

/-- Trait implementation: [gyre::task::{impl core::cmp::PartialEq<gyre::task::Kind> for gyre::task::Kind}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
impl_def task.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq task.Kind
  task.Kind := {
  eq := task.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    task.Kind.Insts.CoreCmpPartialEqKind
}

/-- [gyre::transport::mask]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.mask
  (spare : Bool) (secret : Array Std.U8 32#usize) (ciphertext : Slice Std.U8)
  (shape : deal.Shape) («from» : Std.U32) («to» : Std.U32)
  («name» : Array Std.U8 64#usize) :
  Result (Array Std.U8 32#usize)
  := do
  if spare
  then hash.spare_mask secret ciphertext shape.session «from» «to» «name»
  else hash.key_mask secret ciphertext shape.session «from» «to» «name»

/-- [gyre::transport::xor]: loop body 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop_body]
def _root_.gyre.transport.xor_loop.body
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Array Std.U8 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    32#usize)) (Array Std.U8 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Array.index_usize a i
    let i2 ← Array.index_usize b i
    let i3 ← lift (i1 ^^^ i2)
    let a1 ← Array.update out i i3
    ok (cont (iter1, a1))

/-- [gyre::transport::xor]: loop 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop]
def _root_.gyre.transport.xor_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 32#usize)
  (b : Array Std.U8 32#usize) (out : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  loop
    (fun (iter1, out1) => transport.xor_loop.body a b iter1 out1)
    (iter, out)

/-- [gyre::transport::xor]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.xor
  (a : Array Std.U8 32#usize) (b : Array Std.U8 32#usize) :
  Result (Array Std.U8 32#usize)
  := do
  let out := Array.repeat 32#usize 0#u8
  transport.xor_loop { start := 0#usize, «end» := 32#usize } a b out

/-- [gyre::transport::open_seal]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.open_seal
  (spare : Bool) (shape : deal.Shape) («from» : Std.U32) («to» : Std.U32)
  (kem_seed : Array Std.U8 64#usize) («seal» : Slice Std.U8)
  («name» : Array Std.U8 64#usize) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let i ← ext.KEM_BYTES
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) «seal» { «end» := i }
  let o ← ext.decapsulate kem_seed s
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 ← ext.KEM_BYTES
    let a ← wire.seed_at «seal» i1
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) val
    let i2 ← ext.KEM_BYTES
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) «seal»
        { «end» := i2 }
    let a2 ← transport.mask spare a1 s1 shape «from» «to» «name»
    let key ← transport.xor a a2
    let a3 ← hash.key_name key shape.session «from» «to»
    let b ← wire.same a3 «name»
    if b
    then ok (some key)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U8 32#usize) residual

/-- [gyre::transport::unseal]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.unseal
  (shape : deal.Shape) («from» : Std.U32) («to» : Std.U32)
  (spare : Array Std.U8 64#usize) («seal» : Slice Std.U8)
  («name» : Array Std.U8 64#usize) :
  Result (Option (Array Std.U8 32#usize))
  := do
  transport.open_seal true shape «from» «to» spare «seal» «name»

/-- [gyre::transport::SEAL_BYTES]
    Source: 'gyre/src/transport.rs' -/
@[global_simps, irreducible]
def _root_.gyre.transport.SEAL_BYTES : Result Std.Usize := do
  let i ← ext.KEM_BYTES
  i + 32#usize

/-- [gyre::task::{gyre::task::Task}::check_values]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.check_values (self : task.Task) : Result Std.Usize := do
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq self.kind task.Kind.Reshare
  if b
  then ok 0#usize
  else check.CHECK_VALUES

/-- [gyre::task::{gyre::task::Task}::rows]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.rows (self : task.Task) (m : Std.Usize) : Result Std.Usize := do
  let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq self.kind task.Kind.Sign
  let (c, dealers) ←
    if b
    then ok (self.committee, m)
    else ok (self.committee, self.committee.t)
  let i ← task.Task.work_values { self with committee := c }
  let i1 ← task.Task.check_values { self with committee := c }
  let i2 ← i + i1
  let i3 ← dealers - c.f
  core.num.Usize.div_ceil i2 i3

/-- [gyre::task::{gyre::task::Task}::attempts_with]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.attempts_with
  (self : task.Task) (m : Std.Usize) (d : Std.Usize) : Result Std.Usize := do
  let i ← task.Task.rows self m
  let i1 ← d - self.committee.f
  let values ← i * i1
  let b ←
    core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind
      self.kind task.Kind.Sign
  if b
  then ok 0#usize
  else
    let i2 ← task.Task.check_values self
    if values < i2
    then ok 0#usize
    else
      let i3 ← task.Task.check_values self
      let i4 ← values - i3
      let i5 ← circuit.attempt_values self.form
      let fit ← i4 / i5
      if fit < self.attempts
      then ok fit
      else ok self.attempts

/-- [gyre::task::{gyre::task::Task}::first_view]: loop body 1:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Task.first_view_loop0_loop0.body
  (pk : mldsa.verify.PublicKey) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (mldsa.verify.PublicKey × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pk, values))
  | some s =>
    let a ← Array.index_usize pk.a.rows r
    let a1 ← Array.index_usize a s
    let s1 ← lift (Array.to_slice a1)
    let values1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU32 values s1
    ok (cont (iter1, values1))

/-- [gyre::task::{gyre::task::Task}::first_view]: loop 1:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Task.first_view_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (pk : mldsa.verify.PublicKey)
  (values : alloc.vec.Vec Std.U32) (r : Std.Usize) :
  Result (mldsa.verify.PublicKey × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, values1) => task.Task.first_view_loop0_loop0.body pk r iter1
      values1)
    (iter, values)

/-- [gyre::task::{gyre::task::Task}::first_view]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Task.first_view_loop0.body
  (iter : core.ops.range.Range Std.Usize) (pk : mldsa.verify.PublicKey)
  (values : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    mldsa.verify.PublicKey × (alloc.vec.Vec Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some r =>
    let (pk1, values1) ←
      task.Task.first_view_loop0_loop0 { start := 0#usize, «end» := 5#usize }
        pk values r
    ok (cont (iter1, pk1, values1))

/-- [gyre::task::{gyre::task::Task}::first_view]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Task.first_view_loop0
  (iter : core.ops.range.Range Std.Usize) (pk : mldsa.verify.PublicKey)
  (values : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, pk1, values1) => task.Task.first_view_loop0.body iter1 pk1
      values1)
    (iter, pk, values)

/-- [gyre::task::{gyre::task::Task}::first_view]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.first_view
  (self : task.Task) (session : Array Std.U8 64#usize) (headers : Slice Std.U8)
  (size : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← size + task.ID_SIG_BYTES
  let (_, bytes) ←
    wire.put_unsigned (alloc.vec.Vec.new Std.U8) headers 0#usize size i
  match self.sharing with
  | none => let s := alloc.vec.Vec.deref bytes
            hash.view session message.TEST s
  | some sharing =>
    let values ← alloc.vec.CloneVec.clone core.clone.CloneU32 sharing.key.t
    let values1 ←
      task.Task.first_view_loop0 { start := 0#usize, «end» := 6#usize }
        sharing.key.stock values
    let s := alloc.vec.Vec.deref values1
    let v ← wire.packed s
    let s1 := alloc.vec.Vec.deref v
    let a ← hash.digest message.OF_MATRIX s1
    let s2 ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s2
    let s3 := alloc.vec.Vec.deref bytes1
    hash.view session message.TEST s3

/-- [gyre::transport::put_seal]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.put_seal
  (out : alloc.vec.Vec Std.U8) (shape : deal.Shape) («from» : Std.U32)
  («to» : Std.U32) (seed : Array Std.U8 32#usize) (spare : Bool)
  (sealed : Option ((alloc.vec.Vec Std.U8) × (zeroize.Zeroizing (Array Std.U8
  32#usize)))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match sealed with
  | none =>
    let a := Array.repeat 1600#usize 0#u8
    let s ← lift (Array.to_slice a)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
  | some p =>
    let (ciphertext, secret) := p
    let key ← hash.dealt_key seed shape.session «from» «to»
    let «name» ← hash.key_name key shape.session «from» «to»
    let s := alloc.vec.Vec.deref ciphertext
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) secret
    let s1 := alloc.vec.Vec.deref ciphertext
    let a1 ← transport.mask spare a s1 shape «from» «to» «name»
    let a2 ← transport.xor key a1
    let s2 ← lift (Array.to_slice a2)
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2

/-- [gyre::transport::put_fresh]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.put_fresh
  (out : alloc.vec.Vec Std.U8) (shape : deal.Shape) («from» : Std.U32)
  («to» : Std.U32) (seed : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s := alloc.vec.Vec.deref shape.listed
  let i ← wire.place s «to»
  let i1 ← ext.KEM_BYTES
  let «at» ← i * i1
  let coins ← hash.spare_coins seed shape.session «from» «to»
  let i2 ← ext.KEM_BYTES
  let i3 ← «at» + i2
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      shape.spare { start := «at», «end» := i3 }
  let o ← ext.encapsulate s1 coins
  transport.put_seal out shape «from» «to» seed true o

/-- [gyre::transport::put_answers]: loop body 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop_body]
def _root_.gyre.transport.put_answers_loop.body
  (shape : deal.Shape) (dealer : Std.U32) (seed : Array Std.U8 32#usize)
  (codes : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← Slice.index_usize codes k
    let i1 ← i % 256#u32
    if i1 = dealer
    then
      let i2 ← Slice.index_usize codes k
      let i3 ← i2 / 256#u32
      let out1 ← transport.put_fresh out shape dealer i3 seed
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [gyre::transport::put_answers]: loop 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop]
def _root_.gyre.transport.put_answers_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (shape : deal.Shape) (dealer : Std.U32) (seed : Array Std.U8 32#usize)
  (codes : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transport.put_answers_loop.body shape dealer seed
      codes iter1 out1)
    (iter, out)

/-- [gyre::transport::put_answers]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.put_answers
  (out : alloc.vec.Vec Std.U8) (shape : deal.Shape) (dealer : Std.U32)
  (seed : Array Std.U8 32#usize) (codes : Slice Std.U32) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len codes
  transport.put_answers_loop { start := 0#usize, «end» := i } out shape dealer
    seed codes

/-- [gyre::transport::put_objection]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.put_objection
  (out : alloc.vec.Vec Std.U8) (me : task.Identity) (who : task.Committee)
  («by» : Std.U32) (against : Std.U32) (hedge : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 «by»)
  let out1 ← alloc.vec.Vec.push out i
  let i1 ← lift (UScalar.cast .U8 against)
  let out2 ← alloc.vec.Vec.push out1 i1
  let a ← transport.objection_statement who «by» against
  let v ← task.Identity.sign_under me message.OBJECTION a hedge
  let s := alloc.vec.Vec.deref v
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s

/-- [gyre::transport::unseal_link]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.unseal_link
  (shape : deal.Shape) («from» : Std.U32) («to» : Std.U32)
  (link : Array Std.U8 64#usize) («seal» : Slice Std.U8)
  («name» : Array Std.U8 64#usize) :
  Result (Option (Array Std.U8 32#usize))
  := do
  let z ← hash.link_kem_seed link
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let o ← transport.open_seal false shape «from» «to» a «seal» «name»
  match o with
  | none =>
    let z1 ← hash.link_kem_seed link
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    transport.open_seal false shape «from» «to» a1 «seal» «name»
  | some _ => ok o

/-- [gyre::transport::seals]: loop body 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop_body]
def _root_.gyre.transport.seals_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (who : task.Committee) (dealer : Std.U32)
  (seed : Array Std.U8 32#usize) (link : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    if party = dealer
    then
      let out1 ←
        transport.put_seal out
          {
            session := a,
            listed := v,
            spare := v1,
            objections := v2,
            f := i,
            len := i1
          } dealer party seed false none
      ok (cont (iter1, out1))
    else
      let b ←
        transport.objected
          {
            session := a,
            listed := v,
            spare := v1,
            objections := v2,
            f := i,
            len := i1
          } dealer party
      if b
      then
        let out1 ←
          transport.put_fresh out
            {
              session := a,
              listed := v,
              spare := v1,
              objections := v2,
              f := i,
              len := i1
            } dealer party seed
        ok (cont (iter1, out1))
      else
        let s ← task.Committee.link_key who party
        let o1 ← transport.link_to link s
        let out1 ←
          transport.put_seal out
            {
              session := a,
              listed := v,
              spare := v1,
              objections := v2,
              f := i,
              len := i1
            } dealer party seed false o1
        ok (cont (iter1, out1))

/-- [gyre::transport::seals]: loop 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop]
def _root_.gyre.transport.seals_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (who : task.Committee) (dealer : Std.U32) (seed : Array Std.U8 32#usize)
  (link : Array Std.U8 64#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transport.seals_loop.body a v v1 v2 i i1 who dealer
      seed link iter1 out1)
    (iter, out)

/-- [gyre::transport::seals]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.seals
  (shape : deal.Shape) (who : task.Committee) (dealer : Std.U32)
  (seed : Array Std.U8 32#usize) (link : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := alloc.vec.Vec.len shape.listed
  let i1 ← transport.SEAL_BYTES
  let i2 ← i * i1
  let out := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := alloc.vec.Vec.len shape.listed
  transport.seals_loop { start := 0#usize, «end» := i3 } shape.session
    shape.listed shape.spare shape.objections shape.f shape.len who dealer seed
    link out

/-- [gyre::task::{impl core::clone::Clone for gyre::task::Sharing}::clone]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Sharing.Insts.CoreCloneClone.clone
  (self : task.Sharing) : Result task.Sharing := do
  let k ← finish.Key.Insts.CoreCloneClone.clone self.key
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  ok { key := k, «name» := a }

/-- Trait implementation: [gyre::task::{impl core::clone::Clone for gyre::task::Sharing}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Sharing.Insts.CoreCloneClone : core.clone.Clone task.Sharing := {
  clone := task.Sharing.Insts.CoreCloneClone.clone
}

/-- [gyre::task::{impl core::clone::Clone for gyre::task::Kind}::clone]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Kind.Insts.CoreCloneClone.clone
  (self : task.Kind) : Result task.Kind := do
  ok self

/-- [gyre::task::{impl core::clone::Clone for gyre::task::Committee}::clone]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.Insts.CoreCloneClone.clone
  (self : task.Committee) : Result task.Committee := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.t)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.label
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.origin
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.parent
  let v ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.keys
  let v1 ←
    alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec core.clone.CloneU8)
      self.links
  ok
    {
      f := i,
      t := i1,
      label := a,
      origin := a1,
      parent := a2,
      keys := v,
      links := v1
    }

/-- Trait implementation: [gyre::task::{impl core::clone::Clone for gyre::task::Committee}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Committee.Insts.CoreCloneClone : core.clone.Clone task.Committee := {
  clone := task.Committee.Insts.CoreCloneClone.clone
}

/-- [gyre::task::{impl core::clone::Clone for gyre::task::Task}::clone]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.Insts.CoreCloneClone.clone
  (self : task.Task) : Result task.Task := do
  let k ← task.Kind.Insts.CoreCloneClone.clone self.kind
  let c ← task.Committee.Insts.CoreCloneClone.clone self.committee
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone
      task.Sharing.Insts.CoreCloneClone self.sharing
  let i ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.at_once)
  let f ← circuit.Form.Insts.CoreCloneClone.clone self.form
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone
      task.Committee.Insts.CoreCloneClone self.target
  ok
    {
      kind := k,
      committee := c,
      sharing := o,
      attempts := i,
      at_once := i1,
      form := f,
      target := o1
    }

/-- [gyre::transport::seals_again]: loop body 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop_body]
def _root_.gyre.transport.seals_again_loop.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U8) (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize)
  (i1 : Std.Usize) (dealer : Std.U32) (seed : Array Std.U8 32#usize)
  (sent : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i2
    let b ←
      transport.objected
        {
          session := a,
          listed := v,
          spare := v1,
          objections := v2,
          f := i,
          len := i1
        } dealer i3
    if b
    then
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          i2
      let out1 ←
        transport.put_fresh out
          {
            session := a,
            listed := v,
            spare := v1,
            objections := v2,
            f := i,
            len := i1
          } dealer i4 seed
      ok (cont (iter1, out1))
    else
      let i4 ← transport.SEAL_BYTES
      let i5 ← i2 * i4
      let i6 ← i2 + 1#usize
      let i7 ← transport.SEAL_BYTES
      let i8 ← i6 * i7
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) sent
          { start := i5, «end» := i8 }
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
      ok (cont (iter1, out1))

/-- [gyre::transport::seals_again]: loop 0:
    Source: 'gyre/src/transport.rs' -/
@[rust_loop]
def _root_.gyre.transport.seals_again_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U8)
  (v2 : alloc.vec.Vec Std.U32) (i : Std.Usize) (i1 : Std.Usize)
  (dealer : Std.U32) (seed : Array Std.U8 32#usize) (sent : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => transport.seals_again_loop.body a v v1 v2 i i1 dealer
      seed sent iter1 out1)
    (iter, out)

/-- [gyre::transport::seals_again]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.seals_again
  (shape : deal.Shape) (dealer : Std.U32) (seed : Array Std.U8 32#usize)
  (sent : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len sent
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 := alloc.vec.Vec.len shape.listed
  transport.seals_again_loop { start := 0#usize, «end» := i1 } shape.session
    shape.listed shape.spare shape.objections shape.f shape.len dealer seed
    sent out

/-- [gyre::task::origins_fit]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.origins_fit (task1 : task.Task) : Result Bool := do
  match task1.target with
  | none =>
    match task1.sharing with
    | none =>
      let a := Array.repeat 64#usize 0#u8
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          task1.committee.origin a
      if b
      then
        let a1 := Array.repeat 64#usize 0#u8
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
          task1.committee.parent a1
      else ok false
    | some _ => ok true
  | some next =>
    match task1.sharing with
    | none => ok true
    | some old =>
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 next.origin
          old.name
      if b
      then
        let a ← task.Committee.name task1.committee
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 next.parent
          a
      else ok false

/-- [gyre::task::{gyre::task::Committee}::same_link]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.same_link
  (self : task.Committee) (i : Std.Usize) (j : Std.Usize) : Result Bool := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.links i
  let i1 := alloc.vec.Vec.len v
  let i2 ← transport.LINK_BYTES
  if i1 != i2
  then ok false
  else
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.links j
    let i3 := alloc.vec.Vec.len v1
    let i4 ← transport.LINK_BYTES
    if i3 != i4
    then ok false
    else
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.links i
      let i5 ← ext.KEM_BYTES
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v2 { «end» := i5 }
      let v3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.links j
      let i6 ← ext.KEM_BYTES
      let s1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v3 { «end» := i6 }
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1

/-- [gyre::transport::link_statement]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.link_statement
  (purpose : Array Std.U8 64#usize) (key : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice purpose)
  let bytes ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes key
  let s1 := alloc.vec.Vec.deref bytes1
  hash.digest message.OF_LINK s1

/-- [gyre::task::{gyre::task::Committee}::entry_holds]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.entry_holds
  (self : task.Committee) (purpose : Array Std.U8 64#usize) (i : Std.Usize) :
  Result Bool
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.keys i
  let i1 := alloc.vec.Vec.len v
  if i1 != task.ID_BYTES
  then ok false
  else
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) self.links i
    let i2 := alloc.vec.Vec.len v1
    let i3 ← transport.LINK_BYTES
    if i2 != i3
    then ok false
    else
      let i4 ← lift (UScalar.cast .U32 i)
      let i5 ← i4 + 1#u32
      let key ← task.Committee.link_key self i5
      let b ← ext.valid_key key
      if b
      then
        let i6 ← lift (UScalar.cast .U32 i)
        let i7 ← i6 + 1#u32
        let a ← transport.link_statement purpose key
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U8)) self.links i
        let i8 ← ext.KEM_BYTES
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            Std.U8) v2 { start := i8 }
        task.Committee.signed self i7 message.LINK a s
      else ok false

/-- [gyre::task::{gyre::task::Committee}::valid]: loop body 1:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.valid_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i2 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some j =>
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i2
    let v3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v j
    let b ← alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 v2 v3
    if b
    then ok (cont (iter1, false))
    else
      let b1 ←
        task.Committee.same_link
          {
            f := i,
            t := i1,
            label := a,
            origin := a1,
            parent := a2,
            keys := v,
            links := v1
          } i2 j
      if b1
      then ok (cont (iter1, false))
      else ok (cont (iter1, ok1))

/-- [gyre::task::{gyre::task::Committee}::valid]: loop 1:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.valid_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) (i2 : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => task.Committee.valid_loop0_loop0.body i i1 a a1 a2 v
      v1 i2 iter1 ok2)
    (iter, ok1)

/-- [gyre::task::{gyre::task::Committee}::valid]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.valid_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 32#usize)
  (a1 : Array Std.U8 64#usize) (a2 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (purpose : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i2 =>
    let b ←
      task.Committee.entry_holds
        {
          f := i,
          t := i1,
          label := a,
          origin := a1,
          parent := a2,
          keys := v,
          links := v1
        } purpose i2
    let ok2 ← if b
              then ok ok1
              else ok false
    let ok3 ←
      task.Committee.valid_loop0_loop0 { start := 0#usize, «end» := i2 } i i1 a
        a1 a2 v v1 ok2 i2
    ok (cont (iter1, ok3))

/-- [gyre::task::{gyre::task::Committee}::valid]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.valid_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 32#usize) (a1 : Array Std.U8 64#usize)
  (a2 : Array Std.U8 64#usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (purpose : Array Std.U8 64#usize)
  (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => task.Committee.valid_loop0.body i i1 a a1 a2 v v1
      purpose iter1 ok2)
    (iter, ok1)

/-- [gyre::task::{gyre::task::Committee}::valid]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.valid (self : task.Committee) : Result Bool := do
  let n := alloc.vec.Vec.len self.keys
  let b ← task.Committee.in_range self
  if b
  then
    let i := alloc.vec.Vec.len self.links
    if i != n
    then ok false
    else
      let purpose ← task.Committee.joined self
      task.Committee.valid_loop0 { start := 0#usize, «end» := n } self.f 
        self.t self.label self.origin self.parent self.keys self.links purpose
        true
  else ok false

/-- [gyre::task::target_fits]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.target_fits
  (target : Option task.Committee) (kind : task.Kind) : Result Bool := do
  match target with
  | none =>
    core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind
      kind task.Kind.Reshare
  | some next =>
    let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq kind task.Kind.Reshare
    if b
    then task.Committee.valid next
    else ok false

/-- [gyre::task::{gyre::task::Task}::valid]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Task.valid (self : task.Task) : Result Bool := do
  let sized : Bool ←
    if self.attempts >= 1#usize
    then
      if self.attempts <= 64#usize
      then
        if self.at_once >= 1#usize
        then ok (self.at_once <= 8#usize)
        else ok false
      else ok false
    else ok false
  let target ← task.target_fits self.target self.kind
  let b := core.option.Option.is_some self.sharing
  let b1 ←
    core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind
      self.kind task.Kind.Keygen
  let b2 ← task.Committee.valid self.committee
  if b2
  then
    if target
    then
      if b = b1
      then
        let b3 ← task.origins_fit self
        if b3
        then
          if sized
          then ok true
          else
            core.cmp.PartialEq.ne.trait_default
              task.Kind.Insts.CoreCmpPartialEqKind self.kind task.Kind.Sign
        else ok false
      else ok false
    else ok false
  else ok false

/-- [gyre::task::STACK]
    Source: 'gyre/src/task.rs' -/
@[global_simps, irreducible]
def _root_.gyre.task.STACK : Result Std.Usize := 320#usize * 1024#usize

/-- [gyre::task::{gyre::task::Committee}::purpose]: loop body 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop_body]
def _root_.gyre.task.Committee.purpose_loop.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (ok1 : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ok1)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s := alloc.vec.Vec.deref v1
    let b ← mldsa.listed.filled mldsa.params.Set.MlDsa87 s
    if b
    then ok (cont (iter1, ok1))
    else ok (cont (iter1, false))

/-- [gyre::task::{gyre::task::Committee}::purpose]: loop 0:
    Source: 'gyre/src/task.rs' -/
@[rust_loop]
def _root_.gyre.task.Committee.purpose_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (ok1 : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, ok2) => task.Committee.purpose_loop.body v iter1 ok2)
    (iter, ok1)

/-- [gyre::task::{gyre::task::Committee}::purpose]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Committee.purpose
  (self : task.Committee) : Result (Option (Array Std.U8 64#usize)) := do
  let o ← task.Committee.sized self
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len self.keys
    let ok1 ←
      task.Committee.purpose_loop { start := 0#usize, «end» := i } self.keys
        true
    if ok1
    then ok (some val)
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (Array Std.U8 64#usize) residual

/-- Trait implementation: [gyre::task::{impl core::clone::Clone for gyre::task::Kind}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Kind.Insts.CoreCloneClone : core.clone.Clone task.Kind := {
  clone := task.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [gyre::task::{impl core::marker::Copy for gyre::task::Kind}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Kind.Insts.CoreMarkerCopy : core.marker.Copy task.Kind := {
  cloneInst := task.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [gyre::task::{impl core::marker::StructuralPartialEq for gyre::task::Kind}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq task.Kind := {
}

/-- [gyre::task::{impl core::cmp::Eq for gyre::task::Kind}::assert_fields_are_eq]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : task.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [gyre::task::{impl core::cmp::Eq for gyre::task::Kind}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Kind.Insts.CoreCmpEq : core.cmp.Eq task.Kind := {
  partialEqInst := task.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := task.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [gyre::task::{impl core::fmt::Debug for gyre::task::Kind}::fmt]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Kind.Insts.CoreFmtDebug.fmt
  (self : task.Kind) (f : core.fmt.Formatter) :
  Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)
  := do
  match self with
  | task.Kind.Keygen => core.fmt.Formatter.write_str f (Rust.toStr "Keygen")
  | task.Kind.Sign => core.fmt.Formatter.write_str f (Rust.toStr "Sign")
  | task.Kind.Reshare => core.fmt.Formatter.write_str f (Rust.toStr "Reshare")

/-- Trait implementation: [gyre::task::{impl core::fmt::Debug for gyre::task::Kind}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Kind.Insts.CoreFmtDebug : core.fmt.Debug task.Kind := {
  fmt := task.Kind.Insts.CoreFmtDebug.fmt
}

/-- Trait implementation: [gyre::task::{impl core::clone::Clone for gyre::task::Task}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Task.Insts.CoreCloneClone : core.clone.Clone task.Task := {
  clone := task.Task.Insts.CoreCloneClone.clone
}

/-- [gyre::task::certified]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.certified
  (task1 : task.Task) (sharing : task.Sharing) (bytes : Slice Std.U8) :
  Result Bool
  := do
  let b ← task.Task.valid task1
  if b
  then
    let b1 ←
      core.cmp.PartialEq.ne.trait_default task.Kind.Insts.CoreCmpPartialEqKind
        task1.kind task.Kind.Keygen
    if b1
    then ok false
    else
      let v ← task.Committee.parties task1.committee
      let s := alloc.vec.Vec.deref v
      let o ← wire.parties_at bytes 0#usize s
      match o with
      | none => ok false
      | some parties =>
        let i := alloc.vec.Vec.len parties
        if i <= task1.committee.f
        then ok false
        else
          let i1 := Slice.len bytes
          let i2 := alloc.vec.Vec.len parties
          let i3 ← 1#usize + task.ID_SIG_BYTES
          let i4 ← i2 * i3
          let i5 ← 1#usize + i4
          if i1 != i5
          then ok false
          else
            let s1 := alloc.vec.Vec.deref parties
            let a ← task.Task.name task1
            let a1 ← task.Sharing.certificate sharing a
            let i6 := alloc.vec.Vec.len parties
            let i7 ← 1#usize + i6
            task.Committee.all_signed task1.committee s1 message.CERTIFICATE a1
              bytes i7
  else ok false

/-- [gyre::task::{gyre::task::Share}::to_bytes]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Share.to_bytes
  (self : task.Share) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let i ← wire.packed_len circuit.N2
  let i1 ← 226#usize + i
  let i2 ← wire.packed_len circuit.N1
  let i3 ← i1 + i2
  let i4 ← i3 + 64#usize
  let out := alloc.vec.Vec.with_capacity Std.U8 i4
  let i5 ← lift (UScalar.cast .U8 self.party)
  let out1 ← alloc.vec.Vec.push out i5
  let s ← lift (Array.to_slice self.committee)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let s1 ← lift (Array.to_slice self.sharing.name)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1
  let s2 ← lift (Array.to_slice self.sharing.key.rho)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s2
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.link
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s3
  let i6 := read_discriminant self.form
  let i7 ← lift (IScalar.hcast .U8 i6)
  let out6 ← alloc.vec.Vec.push out5 i7
  let s4 := alloc.vec.Vec.deref self.sharing.key.t
  let out7 ← wire.pack out6 s4 0#usize circuit.N2
  let v := self.s1
  let s5 := alloc.vec.Vec.deref v
  let out8 ← wire.pack out7 s5 0#usize circuit.N1
  let s6 := alloc.vec.Vec.deref out8
  let check1 ← hash.digest message.OF_STORED s6
  let s7 ← lift (Array.to_slice check1)
  let out9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out8 s7
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) out9

/-- [gyre::task::{gyre::task::Share}::from_fields]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Share.from_fields
  (bytes : Slice Std.U8) : Result (Option task.Share) := do
  let i := Slice.len bytes
  let i1 ← wire.packed_len circuit.N2
  let i2 ← 226#usize + i1
  let i3 ← wire.packed_len circuit.N1
  let i4 ← i2 + i3
  if i != i4
  then ok none
  else
    let i5 ← Slice.index_usize bytes 225#usize
    if i5 > 1#u8
    then ok none
    else
      let a ← wire.seed_at bytes 129#usize
      let o ← wire.unpack bytes 226#usize circuit.N2
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val
        let o1 ← finish.Key.new a s
        let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i6 ← wire.packed_len circuit.N2
          let i7 ← 226#usize + i6
          let o2 ← wire.unpack bytes i7 circuit.N1
          let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let a1 ← wire.digest_at bytes 161#usize
            let z ←
              zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
            let i8 ← Slice.index_usize bytes 225#usize
            let form ←
              if i8 = 0#u8
              then ok circuit.Form.Short
              else ok circuit.Form.Wide
            let a2 ← wire.digest_at bytes 65#usize
            let a3 ← wire.digest_at bytes 1#usize
            let i9 ← Slice.index_usize bytes 0#usize
            let i10 ← lift (UScalar.cast .U32 i9)
            ok (some
              {
                sharing := { key := val1, «name» := a2 },
                committee := a3,
                party := i10,
                form,
                s1 := val2,
                link := z
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
              task.Share residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
            task.Share residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          task.Share residual

/-- [gyre::task::{gyre::task::Share}::from_bytes]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Share.from_bytes
  (bytes : Slice Std.U8) : Result (Option task.Share) := do
  let i := Slice.len bytes
  if i < 64#usize
  then ok none
  else
    let i1 := Slice.len bytes
    let «end» ← i1 - 64#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes { «end» }
    let a ← hash.digest message.OF_STORED s
    let a1 ← wire.digest_at bytes «end»
    let b ← wire.same a a1
    if b
    then
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) bytes 
          { «end» }
      task.Share.from_fields s1
    else ok none

/-- [gyre::task::{gyre::task::Held<gyre::task::Share>}::read]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.HeldShare.read
  (stored : Option (Slice Std.U8)) : Result (task.Held task.Share) := do
  match stored with
  | none => ok task.Held.Nothing
  | some bytes =>
    let o ← task.Share.from_bytes bytes
    match o with
    | none => ok task.Held.Damaged
    | some share => ok (task.Held.Whole share)

/-- [gyre::task::{gyre::task::Held<gyre::task::Share>}::as_ref]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.HeldShare.as_ref
  (self : task.Held task.Share) : Result (task.Held task.Share) := do
  match self with
  | task.Held.Nothing => ok task.Held.Nothing
  | task.Held.Whole _ => ok self
  | task.Held.Damaged => ok task.Held.Damaged

/-- [gyre::task::{impl core::ops::drop::Drop for gyre::task::Identity}::drop]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Identity.Insts.CoreOpsDropDrop.drop
  (self : task.Identity) : Result task.Identity := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.secret
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.coins
  ok { self with secret := v, coins := a }

/-- Trait implementation: [gyre::task::{impl core::ops::drop::Drop for gyre::task::Identity}]
    Source: 'gyre/src/task.rs' -/
@[reducible]
def _root_.gyre.task.Identity.Insts.CoreOpsDropDrop : core.ops.drop.Drop task.Identity := {
  drop := task.Identity.Insts.CoreOpsDropDrop.drop
}

/-- [gyre::task::reserved]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.reserved (context : Slice Std.U8) : Result Bool := do
  let i := Slice.len context
  if i >= 5#usize
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) context
        { «end» := 5#usize }
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) message.LINK
        { «end» := 5#usize }
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1
  else ok false

/-- [gyre::task::{gyre::task::Identity}::new]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Identity.new
  (seed : Array Std.U8 64#usize) : Result (Option task.Identity) := do
  let «public» ← alloc.vec.from_elem core.clone.CloneU8 0#u8 task.ID_BYTES
  let i ← mldsa.params.Set.sk_len mldsa.params.Set.MlDsa87
  let secret ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let s ← lift (Array.to_slice seed)
  let a ← wire.seed_at s 0#usize
  let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «public»)
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut secret)
  let (made, s3, s4) ← mldsa.sign.keygen mldsa.params.Set.MlDsa87 a s1 s2
  let public1 := deref_mut_back s3
  let secret1 := deref_mut_back1 s4
  let s5 ← lift (Array.to_slice seed)
  let a1 ← wire.seed_at s5 32#usize
  if made
  then ok (some { «public» := public1, secret := secret1, coins := a1 })
  else ok none

/-- [gyre::task::{gyre::task::Identity}::link_seed]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Identity.link_seed
  (self : task.Identity) (purpose : Array Std.U8 64#usize)
  (fresh : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s := alloc.vec.Vec.deref self.public
  let a ← hash.digest message.OF_IDENTITY s
  hash.link_seed self.coins a purpose fresh

/-- [gyre::task::{gyre::task::Identity}::sign]:
    Source: 'gyre/src/task.rs' -/
def _root_.gyre.task.Identity.sign
  (self : task.Identity) (context : Slice Std.U8)
  (what : Array Std.U8 64#usize) (hedge : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ← task.reserved context
  if b
  then alloc.vec.from_elem core.clone.CloneU8 0#u8 task.ID_SIG_BYTES
  else task.Identity.sign_under self context what hedge

/-- [gyre::transport::link_record]:
    Source: 'gyre/src/transport.rs' -/
def _root_.gyre.transport.link_record
  (me : task.Identity) (link : Array Std.U8 64#usize)
  (purpose : Array Std.U8 64#usize) (hedge : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let z ← hash.link_kem_seed link
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) z
  let out ← ext.kem_key a
  let s := alloc.vec.Vec.deref out
  let a1 ← transport.link_statement purpose s
  let sig ← task.Identity.sign_under me message.LINK a1 hedge
  let s1 := alloc.vec.Vec.deref sig
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1

end gyre
