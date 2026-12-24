-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Channel
import Rust.MoulinMPC.Funs.EngineMod
import Rust.MoulinMPC.Funs.Labels
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::pads::pad_check]:
    Source: 'moulin/mpc/src/pads.rs' -/
def _root_.moulin_mpc.pads.pad_check
  (channel1 : channel.Channel) (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let s ← lift (Array.to_slice channel1.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  channel.Channel.add_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    channel1 labels.CHECK s1 values

/-- [moulin_mpc::pads::pad_openings]:
    Source: 'moulin/mpc/src/pads.rs' -/
def _root_.moulin_mpc.pads.pad_openings
  (channel1 : channel.Channel) (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let i ← channel.Channel.round channel1
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice channel1.digest)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let s2 ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  channel.Channel.add_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    channel1 labels.PREP s2 values

/-- [moulin_mpc::pads::add_key_pad]:
    Source: 'moulin/mpc/src/pads.rs' -/
def _root_.moulin_mpc.pads.add_key_pad
  (pad : engine.KeyPad) (channel1 : channel.Channel) (other : Std.Usize)
  (input : Slice (alloc.vec.Vec Std.U8)) :
  Result engine.KeyPad
  := do
  let s ← channel.Channel.zero_stream channel1 other labels.PREP input
  let (pad1, _) ← engine.KeyPad.add pad s (other < channel1.place)
  ok pad1

/-- [moulin_mpc::pads::key_pad]: loop body 0:
    Source: 'moulin/mpc/src/pads.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.pads.key_pad_loop.body
  (k : task.Kind) (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize)
  (b : Bool) (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (input : Array (alloc.vec.Vec Std.U8) 2#usize)
  (iter : core.ops.range.Range Std.Usize) (pad : engine.KeyPad) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × engine.KeyPad)
    engine.KeyPad)
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done pad)
  | some other =>
    if other != i1
    then
      let s1 ← lift (Array.to_slice input)
      let pad1 ←
        pads.add_key_pad pad
          {
            parties := { kind := k, signers := v, new := i },
            place := i1,
            is_party := b,
            sid := a,
            digest := a1,
            crs_seed := o,
            keys := s,
            next := i2,
            task := o1,
            waiting := o2,
            own := v1
          } other s1
      ok (cont (iter1, pad1))
    else ok (cont (iter1, pad))

/-- [moulin_mpc::pads::key_pad]: loop 0:
    Source: 'moulin/mpc/src/pads.rs' -/
@[rust_loop]
def _root_.moulin_mpc.pads.key_pad_loop
  (iter : core.ops.range.Range Std.Usize) (k : task.Kind)
  (v : alloc.vec.Vec Std.U8) (i : Std.Usize) (i1 : Std.Usize) (b : Bool)
  (a : Array Std.U8 64#usize) (a1 : Array Std.U8 64#usize)
  (o : Option (Array Std.U8 64#usize))
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) (i2 : Std.U16)
  (o1 : Option task.Task) (o2 : Option (alloc.vec.Vec wire.Field))
  (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (pad : engine.KeyPad)
  (input : Array (alloc.vec.Vec Std.U8) 2#usize) :
  Result engine.KeyPad
  := do
  loop
    (fun (iter1, pad1) => pads.key_pad_loop.body k v i i1 b a a1 o s i2 o1 o2
      v1 input iter1 pad1)
    (iter, pad)

/-- [moulin_mpc::pads::key_pad]:
    Source: 'moulin/mpc/src/pads.rs' -/
def _root_.moulin_mpc.pads.key_pad (channel1 : channel.Channel) : Result engine.KeyPad := do
  let pad ← engine.KeyPad.zero
  let i ← channel.Channel.round channel1
  let a ← lift (core.num.U16.to_le_bytes i)
  let s ← lift (Array.to_slice a)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice channel1.digest)
  let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
  let i1 := alloc.vec.Vec.len channel1.parties.signers
  pads.key_pad_loop { start := 0#usize, «end» := i1 } channel1.parties.kind
    channel1.parties.signers channel1.parties.new channel1.place
    channel1.is_party channel1.sid channel1.digest channel1.crs_seed
    channel1.keys channel1.next channel1.task channel1.waiting channel1.own pad
    (Array.make 2#usize [ v, v1 ])

/-- [moulin_mpc::pads::pad_reveal]:
    Source: 'moulin/mpc/src/pads.rs' -/
def _root_.moulin_mpc.pads.pad_reveal
  (channel1 : channel.Channel) (values : Slice moulin_core.field.Fp) :
  Result (Slice moulin_core.field.Fp)
  := do
  let s ← lift (Array.to_slice channel1.digest)
  let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  channel.Channel.add_zero moulin_core.field.Fp.Insts.Moulin_coreFieldScalar
    channel1 labels.REVEAL s1 values

end moulin_mpc
