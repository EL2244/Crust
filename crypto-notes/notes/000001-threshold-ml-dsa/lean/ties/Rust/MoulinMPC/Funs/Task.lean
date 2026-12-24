-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::task::{impl core::cmp::PartialEq<moulin_mpc::task::Kind> for moulin_mpc::task::Kind}::eq]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : task.Kind) (other : task.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [moulin_mpc::task::{impl core::cmp::PartialEq<moulin_mpc::task::Kind> for moulin_mpc::task::Kind}]
    Source: 'moulin/mpc/src/task.rs' -/
@[reducible]
impl_def task.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq task.Kind
  task.Kind := {
  eq := task.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    task.Kind.Insts.CoreCmpPartialEqKind
}

/-- [moulin_mpc::task::{impl core::clone::Clone for moulin_mpc::task::Kind}::clone]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Kind.Insts.CoreCloneClone.clone
  (self : task.Kind) : Result task.Kind := do
  ok self

/-- [moulin_mpc::task::widened]: loop body 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.task.widened_loop.body
  (signers : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize signers i
    let out1 ← alloc.vec.Vec.push out i1
    let out2 ← alloc.vec.Vec.push out1 0#u8
    ok (cont (iter1, out2))

/-- [moulin_mpc::task::widened]: loop 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop]
def _root_.moulin_mpc.task.widened_loop
  (iter : core.ops.range.Range Std.Usize) (signers : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => task.widened_loop.body signers iter1 out1)
    (iter, out)

/-- [moulin_mpc::task::widened]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.widened (signers : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len signers
  let i1 ← lift (UScalar.cast .U8 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i2 := Slice.len signers
  task.widened_loop { start := 0#usize, «end» := i2 } signers ret

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::parts]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.parts
  (self : task.Task) : Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) := do
  let kind ←
    match self.kind with
    | task.Kind.KeyGen => ok 1#u8
    | task.Kind.Batch => ok 2#u8
    | task.Kind.Reshare => ok 3#u8
  let s ← lift (Array.to_slice self.design)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ kind ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let y1 ←
    lift (Std.Array.to_slice (Array.make 1#usize [ self.attempts ] : Array
      Std.U8 1#usize))
  let ret1 := alloc.slice.Slice.into_vec y1
  let y2 ←
    lift (Std.Array.to_slice (Array.make 3#usize [ v, ret, ret1 ] : Array
      (alloc.vec.Vec Std.U8) 3#usize))
  let ret2 := alloc.slice.Slice.into_vec y2
  let s1 ← lift (Array.to_slice self.committee)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let ret3 ← alloc.vec.Vec.push ret2 v1
  let s2 := alloc.vec.Vec.deref self.signers
  let v2 ← task.widened s2
  let ret4 ← alloc.vec.Vec.push ret3 v2
  let parts ←
    match self.name with
    | none => alloc.vec.Vec.push ret4 (alloc.vec.Vec.new Std.U8)
    | some «name» =>
      do
      let s3 ← lift (Array.to_slice «name»)
      let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
      alloc.vec.Vec.push ret4 v3
  match self.resharing with
  | none => ok parts
  | some hashes =>
    let a ← Array.index_usize hashes 0#usize
    let s3 ← lift (Array.to_slice a)
    let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
    let parts1 ← alloc.vec.Vec.push parts v3
    let a1 ← Array.index_usize hashes 1#usize
    let s4 ← lift (Array.to_slice a1)
    let v4 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
    alloc.vec.Vec.push parts1 v4

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::sid]: loop body 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.task.Task.sid_loop.body
  (nonces : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let i1 ← 64#usize * i
    let i2 ← i + 1#usize
    let i3 ← 64#usize * i2
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) nonces { start := i1, «end» := i3 }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let parts1 ← alloc.vec.Vec.push parts v
    ok (cont (iter1, parts1))

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::sid]: loop 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop]
def _root_.moulin_mpc.task.Task.sid_loop
  (iter : core.ops.range.Range Std.Usize) (nonces : Slice Std.U8)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, parts1) => task.Task.sid_loop.body nonces iter1 parts1)
    (iter, parts)

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::sid]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.sid
  (self : task.Task) (nonces : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let parts ← task.Task.parts self
  let i := Slice.len nonces
  let i1 ← i / 64#usize
  let parts1 ←
    task.Task.sid_loop { start := 0#usize, «end» := i1 } nonces parts
  let s := alloc.vec.Vec.deref parts1
  moulin_core.hash.hash_owned labels.SID s

/-- [moulin_mpc::task::batch_size]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.batch_size (attempts : Std.Usize) : Result Bool := do
  let i ← moulin_core.dist.ATTEMPTS
  let i1 ← i - 1#usize
  let i2 ← lift (attempts &&& i1)
  if i2 = 0#usize
  then
    let i3 ← moulin_core.dist.ATTEMPTS
    if i3 <= attempts
    then ok (attempts <= moulin_core.dist.MOST_ATTEMPTS)
    else ok false
  else ok false

/-- Trait implementation: [moulin_mpc::task::{impl core::clone::Clone for moulin_mpc::task::Kind}]
    Source: 'moulin/mpc/src/task.rs' -/
@[reducible]
def _root_.moulin_mpc.task.Kind.Insts.CoreCloneClone : core.clone.Clone task.Kind := {
  clone := task.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [moulin_mpc::task::{impl core::marker::Copy for moulin_mpc::task::Kind}]
    Source: 'moulin/mpc/src/task.rs' -/
@[reducible]
def _root_.moulin_mpc.task.Kind.Insts.CoreMarkerCopy : core.marker.Copy task.Kind := {
  cloneInst := task.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [moulin_mpc::task::{impl core::marker::StructuralPartialEq for moulin_mpc::task::Kind}]
    Source: 'moulin/mpc/src/task.rs' -/
@[reducible]
def _root_.moulin_mpc.task.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq task.Kind := {
}

/-- [moulin_mpc::task::{impl core::cmp::Eq for moulin_mpc::task::Kind}::assert_fields_are_eq]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : task.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_mpc::task::{impl core::cmp::Eq for moulin_mpc::task::Kind}]
    Source: 'moulin/mpc/src/task.rs' -/
@[reducible]
def _root_.moulin_mpc.task.Kind.Insts.CoreCmpEq : core.cmp.Eq task.Kind := {
  partialEqInst := task.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := task.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_mpc::task::{impl core::clone::Clone for moulin_mpc::task::Task}::clone]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.Insts.CoreCloneClone.clone
  (self : task.Task) : Result task.Task := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.design
  let k ← task.Kind.Insts.CoreCloneClone.clone self.kind
  let i ← lift (core.clone.impls.CloneU8.clone self.attempts)
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.committee
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.signers
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      64#usize core.clone.CloneU8) self.name
  let o1 ←
    core.option.Option.Insts.CoreCloneClone.clone (core.clone.CloneArray
      2#usize (core.clone.CloneArray 64#usize core.clone.CloneU8))
      self.resharing
  ok
    {
      design := a,
      kind := k,
      attempts := i,
      committee := a1,
      signers := v,
      «name» := o,
      resharing := o1
    }

/-- Trait implementation: [moulin_mpc::task::{impl core::clone::Clone for moulin_mpc::task::Task}]
    Source: 'moulin/mpc/src/task.rs' -/
@[reducible]
def _root_.moulin_mpc.task.Task.Insts.CoreCloneClone : core.clone.Clone task.Task := {
  clone := task.Task.Insts.CoreCloneClone.clone
}

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::write]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.write (self : task.Task) : Result (alloc.vec.Vec Std.U8) := do
  let v ← task.Task.parts self
  let s := alloc.vec.Vec.deref v
  let s1 ← moulin_core.hash.encode_owned s
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v1
  alloc.slice.Slice.to_vec core.clone.CloneU8 s2

/-- [moulin_mpc::task::rising]: loop body 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.task.rising_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (rises : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rises)
  | some i =>
    let i1 ← i - 1#usize
    let i2 ← Slice.index_usize bytes i1
    let i3 ← Slice.index_usize bytes i
    ok (cont (iter1, rises && (i2 < i3)))

/-- [moulin_mpc::task::rising]: loop 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop]
def _root_.moulin_mpc.task.rising_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8) (rises : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, rises1) => task.rising_loop.body bytes iter1 rises1)
    (iter, rises)

/-- [moulin_mpc::task::rising]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.rising
  (bytes : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let b ← core.slice.Slice.is_empty bytes
  if b
  then ok none
  else
    let i ← Slice.index_usize bytes 0#usize
    let i1 ← lift (UScalar.cast .Usize i)
    let i2 := Slice.len bytes
    let i3 ← i2 - 1#usize
    if i1 != i3
    then ok none
    else
      let i4 := Slice.len bytes
      let rises ← task.rising_loop { start := 2#usize, «end» := i4 } bytes true
      if rises
      then
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
            { start := 1#usize }
        let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
        ok (some v)
      else ok none

/-- [moulin_mpc::task::narrowed]: loop body 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.task.narrowed_loop.body
  (bytes : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) (high : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × Std.U8) ((alloc.vec.Vec Std.U8) × Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, high))
  | some i =>
    let i1 ← 2#usize * i
    let i2 ← i1 + 1#usize
    let i3 ← Slice.index_usize bytes i2
    let out1 ← alloc.vec.Vec.push out i3
    let i4 ← 2#usize * i
    let i5 ← i4 + 2#usize
    let i6 ← Slice.index_usize bytes i5
    let high1 ← lift (high ||| i6)
    ok (cont (iter1, out1, high1))

/-- [moulin_mpc::task::narrowed]: loop 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop]
def _root_.moulin_mpc.task.narrowed_loop
  (iter : core.ops.range.Range Std.Usize) (bytes : Slice Std.U8)
  (out : alloc.vec.Vec Std.U8) (high : Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × Std.U8)
  := do
  loop
    (fun (iter1, out1, high1) => task.narrowed_loop.body bytes iter1 out1
      high1)
    (iter, out, high)

/-- [moulin_mpc::task::narrowed]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.narrowed
  (bytes : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8)) := do
  let i := Slice.len bytes
  let i1 ← i % 2#usize
  if i1 != 1#usize
  then ok none
  else
    let i2 ← Slice.index_usize bytes 0#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ i2 ] : Array Std.U8
        1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let i3 := Slice.len bytes
    let i4 ← i3 / 2#usize
    let (out, high) ←
      task.narrowed_loop { start := 0#usize, «end» := i4 } bytes ret 0#u8
    if high = 0#u8
    then ok (some out)
    else ok none

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::read]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.read
  (design : Array Std.U8 8#usize) (bytes : Slice Std.U8) :
  Result (Option task.Task)
  := do
  let o ← moulin_core.hash.spans_most bytes 8#usize
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    if i < 6#usize
    then ok none
    else
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          moulin_core.hash.Span) val 0#usize
      let s1 ← moulin_core.hash.Span.of s bytes
      let s2 ← lift (Array.to_slice design)
      let b ← channel.same s1 s2
      if b
      then
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) val 1#usize
        let s4 ← moulin_core.hash.Span.of s3 bytes
        let i1 := Slice.len s4
        if i1 != 1#usize
        then ok none
        else
          let s5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              moulin_core.hash.Span) val 2#usize
          let s6 ← moulin_core.hash.Span.of s5 bytes
          let i2 := Slice.len s6
          if i2 != 1#usize
          then ok none
          else
            let s7 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.hash.Span) val 1#usize
            let s8 ← moulin_core.hash.Span.of s7 bytes
            let kind ← Slice.index_usize s8 0#usize
            let s9 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.hash.Span) val 2#usize
            let s10 ← moulin_core.hash.Span.of s9 bytes
            let attempts ← Slice.index_usize s10 0#usize
            let s11 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.hash.Span) val 5#usize
            let «name» ← moulin_core.hash.Span.of s11 bytes
            let s12 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.hash.Span) val 3#usize
            let s13 ← moulin_core.hash.Span.of s12 bytes
            let o1 ← moulin_core.hash.digest s13
            let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s14 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  moulin_core.hash.Span) val 4#usize
              let s15 ← moulin_core.hash.Span.of s14 bytes
              let o2 ← task.narrowed s15
              let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                let s16 := alloc.vec.Vec.deref val2
                let o3 ← task.rising s16
                let cf3 ←
                  core.option.Option.Insts.CoreOpsTry_traitTry.branch o3
                match cf3 with
                | core.ops.control_flow.ControlFlow.Continue val3 =>
                  if kind = 1#u8
                  then
                    let i3 := alloc.vec.Vec.len val
                    if i3 = 6#usize
                    then
                      let b1 ← core.slice.Slice.is_empty «name»
                      if b1
                      then
                        ok (some
                          {
                            design,
                            kind := task.Kind.KeyGen,
                            attempts,
                            committee := val1,
                            signers := val3,
                            «name» := none,
                            resharing := none
                          })
                      else
                        if kind = 2#u8
                        then
                          let i4 := alloc.vec.Vec.len val
                          if i4 = 6#usize
                          then
                            let o4 ← moulin_core.hash.digest «name»
                            let cf4 ←
                              core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                o4
                            match cf4 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              ok (some
                                {
                                  design,
                                  kind := task.Kind.Batch,
                                  attempts,
                                  committee := val1,
                                  signers := val3,
                                  «name» := (some val4),
                                  resharing := none
                                })
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                task.Task residual
                          else
                            if kind = 3#u8
                            then
                              let i5 := alloc.vec.Vec.len val
                              if i5 = 8#usize
                              then
                                let o4 ← moulin_core.hash.digest «name»
                                let cf4 ←
                                  core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                    o4
                                match cf4 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val4 =>
                                  let s17 ←
                                    alloc.vec.Vec.index
                                      (core.slice.index.SliceIndexUsizeSlice
                                      moulin_core.hash.Span) val 6#usize
                                  let s18 ← moulin_core.hash.Span.of s17 bytes
                                  let o5 ← moulin_core.hash.digest s18
                                  let cf5 ←
                                    core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                      o5
                                  match cf5 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    val5 =>
                                    let s19 ←
                                      alloc.vec.Vec.index
                                        (core.slice.index.SliceIndexUsizeSlice
                                        moulin_core.hash.Span) val 7#usize
                                    let s20 ←
                                      moulin_core.hash.Span.of s19 bytes
                                    let o6 ← moulin_core.hash.digest s20
                                    let cf6 ←
                                      core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                        o6
                                    match cf6 with
                                    |
                                      core.ops.control_flow.ControlFlow.Continue
                                      val6 =>
                                      ok (some
                                        {
                                          design,
                                          kind := task.Kind.Reshare,
                                          attempts,
                                          committee := val1,
                                          signers := val3,
                                          «name» := (some val4),
                                          resharing :=
                                            (some
                                              (Array.make 2#usize [
                                                val5, val6
                                                ]))
                                        })
                                    | core.ops.control_flow.ControlFlow.Break
                                      residual =>
                                      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                        task.Task residual
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                      task.Task residual
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                    task.Task residual
                              else ok none
                            else ok none
                        else
                          if kind = 3#u8
                          then
                            let i4 := alloc.vec.Vec.len val
                            if i4 = 8#usize
                            then
                              let o4 ← moulin_core.hash.digest «name»
                              let cf4 ←
                                core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                  o4
                              match cf4 with
                              | core.ops.control_flow.ControlFlow.Continue val4
                                =>
                                let s17 ←
                                  alloc.vec.Vec.index
                                    (core.slice.index.SliceIndexUsizeSlice
                                    moulin_core.hash.Span) val 6#usize
                                let s18 ← moulin_core.hash.Span.of s17 bytes
                                let o5 ← moulin_core.hash.digest s18
                                let cf5 ←
                                  core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                    o5
                                match cf5 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val5 =>
                                  let s19 ←
                                    alloc.vec.Vec.index
                                      (core.slice.index.SliceIndexUsizeSlice
                                      moulin_core.hash.Span) val 7#usize
                                  let s20 ← moulin_core.hash.Span.of s19 bytes
                                  let o6 ← moulin_core.hash.digest s20
                                  let cf6 ←
                                    core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                      o6
                                  match cf6 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    val6 =>
                                    ok (some
                                      {
                                        design,
                                        kind := task.Kind.Reshare,
                                        attempts,
                                        committee := val1,
                                        signers := val3,
                                        «name» := (some val4),
                                        resharing :=
                                          (some
                                            (Array.make 2#usize [ val5, val6 ]))
                                      })
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                      task.Task residual
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                    task.Task residual
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                  task.Task residual
                            else ok none
                          else ok none
                    else
                      if kind = 2#u8
                      then
                        let i4 := alloc.vec.Vec.len val
                        if i4 = 6#usize
                        then
                          let o4 ← moulin_core.hash.digest «name»
                          let cf4 ←
                            core.option.Option.Insts.CoreOpsTry_traitTry.branch
                              o4
                          match cf4 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            ok (some
                              {
                                design,
                                kind := task.Kind.Batch,
                                attempts,
                                committee := val1,
                                signers := val3,
                                «name» := (some val4),
                                resharing := none
                              })
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                              task.Task residual
                        else
                          if kind = 3#u8
                          then
                            let i5 := alloc.vec.Vec.len val
                            if i5 = 8#usize
                            then
                              let o4 ← moulin_core.hash.digest «name»
                              let cf4 ←
                                core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                  o4
                              match cf4 with
                              | core.ops.control_flow.ControlFlow.Continue val4
                                =>
                                let s17 ←
                                  alloc.vec.Vec.index
                                    (core.slice.index.SliceIndexUsizeSlice
                                    moulin_core.hash.Span) val 6#usize
                                let s18 ← moulin_core.hash.Span.of s17 bytes
                                let o5 ← moulin_core.hash.digest s18
                                let cf5 ←
                                  core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                    o5
                                match cf5 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val5 =>
                                  let s19 ←
                                    alloc.vec.Vec.index
                                      (core.slice.index.SliceIndexUsizeSlice
                                      moulin_core.hash.Span) val 7#usize
                                  let s20 ← moulin_core.hash.Span.of s19 bytes
                                  let o6 ← moulin_core.hash.digest s20
                                  let cf6 ←
                                    core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                      o6
                                  match cf6 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    val6 =>
                                    ok (some
                                      {
                                        design,
                                        kind := task.Kind.Reshare,
                                        attempts,
                                        committee := val1,
                                        signers := val3,
                                        «name» := (some val4),
                                        resharing :=
                                          (some
                                            (Array.make 2#usize [ val5, val6 ]))
                                      })
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                      task.Task residual
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                    task.Task residual
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                  task.Task residual
                            else ok none
                          else ok none
                      else
                        if kind = 3#u8
                        then
                          let i4 := alloc.vec.Vec.len val
                          if i4 = 8#usize
                          then
                            let o4 ← moulin_core.hash.digest «name»
                            let cf4 ←
                              core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                o4
                            match cf4 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              let s17 ←
                                alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexUsizeSlice
                                  moulin_core.hash.Span) val 6#usize
                              let s18 ← moulin_core.hash.Span.of s17 bytes
                              let o5 ← moulin_core.hash.digest s18
                              let cf5 ←
                                core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                  o5
                              match cf5 with
                              | core.ops.control_flow.ControlFlow.Continue val5
                                =>
                                let s19 ←
                                  alloc.vec.Vec.index
                                    (core.slice.index.SliceIndexUsizeSlice
                                    moulin_core.hash.Span) val 7#usize
                                let s20 ← moulin_core.hash.Span.of s19 bytes
                                let o6 ← moulin_core.hash.digest s20
                                let cf6 ←
                                  core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                    o6
                                match cf6 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val6 =>
                                  ok (some
                                    {
                                      design,
                                      kind := task.Kind.Reshare,
                                      attempts,
                                      committee := val1,
                                      signers := val3,
                                      «name» := (some val4),
                                      resharing :=
                                        (some
                                          (Array.make 2#usize [ val5, val6 ]))
                                    })
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                    task.Task residual
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                  task.Task residual
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                task.Task residual
                          else ok none
                        else ok none
                  else
                    if kind = 2#u8
                    then
                      let i3 := alloc.vec.Vec.len val
                      if i3 = 6#usize
                      then
                        let o4 ← moulin_core.hash.digest «name»
                        let cf4 ←
                          core.option.Option.Insts.CoreOpsTry_traitTry.branch
                            o4
                        match cf4 with
                        | core.ops.control_flow.ControlFlow.Continue val4 =>
                          ok (some
                            {
                              design,
                              kind := task.Kind.Batch,
                              attempts,
                              committee := val1,
                              signers := val3,
                              «name» := (some val4),
                              resharing := none
                            })
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                            task.Task residual
                      else
                        if kind = 3#u8
                        then
                          let i4 := alloc.vec.Vec.len val
                          if i4 = 8#usize
                          then
                            let o4 ← moulin_core.hash.digest «name»
                            let cf4 ←
                              core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                o4
                            match cf4 with
                            | core.ops.control_flow.ControlFlow.Continue val4
                              =>
                              let s17 ←
                                alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexUsizeSlice
                                  moulin_core.hash.Span) val 6#usize
                              let s18 ← moulin_core.hash.Span.of s17 bytes
                              let o5 ← moulin_core.hash.digest s18
                              let cf5 ←
                                core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                  o5
                              match cf5 with
                              | core.ops.control_flow.ControlFlow.Continue val5
                                =>
                                let s19 ←
                                  alloc.vec.Vec.index
                                    (core.slice.index.SliceIndexUsizeSlice
                                    moulin_core.hash.Span) val 7#usize
                                let s20 ← moulin_core.hash.Span.of s19 bytes
                                let o6 ← moulin_core.hash.digest s20
                                let cf6 ←
                                  core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                    o6
                                match cf6 with
                                | core.ops.control_flow.ControlFlow.Continue
                                  val6 =>
                                  ok (some
                                    {
                                      design,
                                      kind := task.Kind.Reshare,
                                      attempts,
                                      committee := val1,
                                      signers := val3,
                                      «name» := (some val4),
                                      resharing :=
                                        (some
                                          (Array.make 2#usize [ val5, val6 ]))
                                    })
                                | core.ops.control_flow.ControlFlow.Break
                                  residual =>
                                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                    task.Task residual
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                  task.Task residual
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                task.Task residual
                          else ok none
                        else ok none
                    else
                      if kind = 3#u8
                      then
                        let i3 := alloc.vec.Vec.len val
                        if i3 = 8#usize
                        then
                          let o4 ← moulin_core.hash.digest «name»
                          let cf4 ←
                            core.option.Option.Insts.CoreOpsTry_traitTry.branch
                              o4
                          match cf4 with
                          | core.ops.control_flow.ControlFlow.Continue val4 =>
                            let s17 ←
                              alloc.vec.Vec.index
                                (core.slice.index.SliceIndexUsizeSlice
                                moulin_core.hash.Span) val 6#usize
                            let s18 ← moulin_core.hash.Span.of s17 bytes
                            let o5 ← moulin_core.hash.digest s18
                            let cf5 ←
                              core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                o5
                            match cf5 with
                            | core.ops.control_flow.ControlFlow.Continue val5
                              =>
                              let s19 ←
                                alloc.vec.Vec.index
                                  (core.slice.index.SliceIndexUsizeSlice
                                  moulin_core.hash.Span) val 7#usize
                              let s20 ← moulin_core.hash.Span.of s19 bytes
                              let o6 ← moulin_core.hash.digest s20
                              let cf6 ←
                                core.option.Option.Insts.CoreOpsTry_traitTry.branch
                                  o6
                              match cf6 with
                              | core.ops.control_flow.ControlFlow.Continue val6
                                =>
                                ok (some
                                  {
                                    design,
                                    kind := task.Kind.Reshare,
                                    attempts,
                                    committee := val1,
                                    signers := val3,
                                    «name» := (some val4),
                                    resharing :=
                                      (some
                                        (Array.make 2#usize [ val5, val6 ]))
                                  })
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                  task.Task residual
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                                task.Task residual
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                              task.Task residual
                        else ok none
                      else ok none
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                    task.Task residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                  task.Task residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
                task.Task residual
      else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      task.Task residual

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::admit]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.admit
  (design : Array Std.U8 8#usize) (bytes : Slice Std.U8) :
  Result (core.result.Result task.Task error.Abort)
  := do
  let o ← task.Task.read design bytes
  match o with
  | none => ok (core.result.Result.Err error.Abort.Task)
  | some task1 => ok (core.result.Result.Ok task1)

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::is]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.is
  (self : task.Task) (bytes : Slice Std.U8) :
  Result (core.result.Result Unit error.Abort)
  := do
  let v ← task.Task.write self
  let s := alloc.vec.Vec.deref v
  let b ← channel.same s bytes
  error.check error.Abort.Task b

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::place]: loop body 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.task.Task.place_loop.body
  (v : alloc.vec.Vec Std.U8) (index : Std.U8)
  (iter : core.ops.range.Range Std.Usize) (found : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some place =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        place
    if i = index
    then ok (cont (iter1, place))
    else ok (cont (iter1, found))

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::place]: loop 0:
    Source: 'moulin/mpc/src/task.rs' -/
@[rust_loop]
def _root_.moulin_mpc.task.Task.place_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U8)
  (index : Std.U8) (found : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, found1) => task.Task.place_loop.body v index iter1 found1)
    (iter, found)

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::place]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.place
  (self : task.Task) (index : Std.U8) :
  Result (core.result.Result Std.Usize error.Abort)
  := do
  let found := alloc.vec.Vec.len self.signers
  let i := alloc.vec.Vec.len self.signers
  let found1 ←
    task.Task.place_loop { start := 0#usize, «end» := i } self.signers index
      found
  let i1 := alloc.vec.Vec.len self.signers
  let r ← error.check error.Abort.Task (found1 < i1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok found1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame error.Abort) residual

/-- [moulin_mpc::task::{moulin_mpc::task::Task}::hash]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.Task.hash (self : task.Task) : Result (Array Std.U8 64#usize) := do
  let v ← task.Task.parts self
  let s := alloc.vec.Vec.deref v
  moulin_core.hash.hash_owned labels.TASK s

/-- [moulin_mpc::task::counted]:
    Source: 'moulin/mpc/src/task.rs' -/
def _root_.moulin_mpc.task.counted (numbers : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len numbers
  let i1 ← lift (UScalar.cast .U8 i)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ i1 ] : Array Std.U8
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret numbers

end moulin_mpc
