-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Hash
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Labels
import Rust.MoulinMPC.Funs.Parties
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::commitment::FINGERPRINT]
    Source: 'moulin/mpc/src/commitment.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.commitment.FINGERPRINT : Std.Usize := 64#usize

/-- [moulin_mpc::commitment::form]:
    Source: 'moulin/mpc/src/commitment.rs' -/
def _root_.moulin_mpc.commitment.form
  (bytes : Std.Usize) : Result (alloc.vec.Vec moulin_core.pack.Vector) := do
  let i ← commitment.FINGERPRINT + bytes
  let v ← moulin_core.pack.Vector.bytes i
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
      moulin_core.pack.Vector 1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_mpc::commitment::expand]:
    Source: 'moulin/mpc/src/commitment.rs' -/
def _root_.moulin_mpc.commitment.expand
  (channel1 : channel.Channel) (number : Std.U16) (echo : labels.Echo)
  (rnd : Slice Std.U8) (bytes : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i ← commitment.FINGERPRINT + bytes
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let s ← lift (Array.to_slice channel1.sid)
  let a ← lift (core.num.U16.to_le_bytes number)
  let s1 ← lift (Array.to_slice a)
  let v1 ← labels.Echo.name echo
  let s2 := alloc.vec.Vec.deref v1
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, rnd ]))
  let s4 ← moulin_core.hash.g labels.COMMIT s3
  let (v2, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) out
  let (s5, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v2)
  let (_, s6) ← moulin_core.hash.Stream.fill s4 s5
  let v3 := deref_mut_back1 s6
  ok (deref_mut_back v3)

/-- [moulin_mpc::commitment::commit]: loop body 0:
    Source: 'moulin/mpc/src/commitment.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.commitment.commit_loop.body
  (value : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (commitment1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done commitment1)
  | some i =>
    let i1 ← Slice.index_usize value i
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) commitment1
    let i2 ← commitment.FINGERPRINT + i
    let (i3, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v
        i2
    let i4 ← lift (i3 ^^^ i1)
    let v1 := index_mut_back i4
    let commitment2 := deref_mut_back v1
    ok (cont (iter1, commitment2))

/-- [moulin_mpc::commitment::commit]: loop 0:
    Source: 'moulin/mpc/src/commitment.rs' -/
@[rust_loop]
def _root_.moulin_mpc.commitment.commit_loop
  (iter : core.ops.range.Range Std.Usize) (value : Slice Std.U8)
  (commitment1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, commitment2) => commitment.commit_loop.body value iter1
      commitment2)
    (iter, commitment1)

/-- [moulin_mpc::commitment::commit]:
    Source: 'moulin/mpc/src/commitment.rs' -/
def _root_.moulin_mpc.commitment.commit
  (channel1 : channel.Channel) (echo : labels.Echo) (value : Slice Std.U8)
  (coins1 : moulin_core.hash.Stream) :
  Result (((alloc.vec.Vec Std.U8) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.U8))) × moulin_core.hash.Stream)
  := do
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 64#usize
  let rnd ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) rnd
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let (coins2, s1) ← moulin_core.hash.Stream.fill coins1 s
  let i ← parties.Parties.number channel1.parties channel1.place
  let v2 := deref_mut_back1 s1
  let rnd1 := deref_mut_back v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) rnd1
  let s2 := alloc.vec.Vec.deref v3
  let i1 := Slice.len value
  let commitment1 ← commitment.expand channel1 i echo s2 i1
  let i2 := Slice.len value
  let commitment2 ←
    commitment.commit_loop { start := 0#usize, «end» := i2 } value commitment1
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) commitment2
  let s3 := alloc.vec.Vec.deref v4
  let v5 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s3
  ok ((v5, rnd1), coins2)

/-- [moulin_mpc::commitment::opening_form]:
    Source: 'moulin/mpc/src/commitment.rs' -/
def _root_.moulin_mpc.commitment.opening_form
  : Result (alloc.vec.Vec moulin_core.pack.Vector) := do
  let v ← moulin_core.pack.Vector.bytes 64#usize
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
      moulin_core.pack.Vector 1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_mpc::commitment::open]: loop body 0:
    Source: 'moulin/mpc/src/commitment.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.commitment.open_loop.body
  (commitment1 : Slice Std.U8)
  (due : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (value : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) due
    let i1 ← commitment.FINGERPRINT + i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v i1
    let i3 ← commitment.FINGERPRINT + i
    let i4 ← Slice.index_usize commitment1 i3
    let i5 ← lift (i2 ^^^ i4)
    let value1 ← alloc.vec.Vec.push value i5
    ok (cont (iter1, value1))

/-- [moulin_mpc::commitment::open]: loop 0:
    Source: 'moulin/mpc/src/commitment.rs' -/
@[rust_loop]
def _root_.moulin_mpc.commitment.open_loop
  (iter : core.ops.range.Range Std.Usize) (commitment1 : Slice Std.U8)
  (due : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  (value : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, value1) => commitment.open_loop.body commitment1 due iter1
      value1)
    (iter, value)

/-- [moulin_mpc::commitment::open]:
    Source: 'moulin/mpc/src/commitment.rs' -/
def _root_.moulin_mpc.commitment.open
  (channel1 : channel.Channel) (place : Std.Usize) (echo : labels.Echo)
  (commitment1 : Slice Std.U8) (opening : Slice Std.U8) (bytes : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × Bool)
  := do
  let i ← parties.Parties.number channel1.parties place
  let due ← commitment.expand channel1 i echo opening bytes
  let value := alloc.vec.Vec.with_capacity Std.U8 bytes
  let value1 ←
    commitment.open_loop { start := 0#usize, «end» := bytes } commitment1 due
      value
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) due
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) v
      { «end» := commitment.FINGERPRINT }
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.U8) commitment1 { «end» := commitment.FINGERPRINT }
  let b ← channel.same s s1
  ok (value1, b)

end moulin_mpc
