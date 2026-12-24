-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Commitment
import Rust.MoulinMPC.Funs.Wire
import Rust.Std.Extra.VecAppend
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::rounds::CHECK_SHARE]
    Source: 'moulin/mpc/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.moulin_mpc.rounds.CHECK_SHARE : Std.Usize := 17#usize

/-- [moulin_mpc::rounds::check_commit]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.check_commit (echo : labels.Echo) : Result wire.Field := do
  let v ← commitment.form rounds.CHECK_SHARE
  let s := alloc.vec.Vec.deref v
  wire.Field.new (wire.Route.Echo echo) s

/-- [moulin_mpc::rounds::check_open]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.check_open (echo : labels.Echo) : Result wire.Field := do
  let v ← commitment.opening_form
  let s := alloc.vec.Vec.deref v
  wire.Field.new (wire.Route.Echo echo) s

/-- [moulin_mpc::rounds::empty_echo]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.empty_echo
  (echo : labels.Echo) («from» : parties.Side) («to» : parties.Side) :
  Result wire.Field
  := do
  let s ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
  let f ← wire.Field.new (wire.Route.Echo echo) s
  wire.Field.between f «from» «to»

/-- [moulin_mpc::rounds::toss]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.toss (number : Std.U8) : Result wire.Field := do
  let v ← commitment.opening_form
  let s := alloc.vec.Vec.deref v
  wire.Field.new (wire.Route.Echo (labels.Echo.Toss number)) s

/-- [moulin_mpc::rounds::final_check]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.final_check
  {E : Type} (engineEngineInst : engine.Engine E) (round : Std.Usize)
  (layout1 : layout.Layout) (signers : Std.Usize) :
  Result (alloc.vec.Vec wire.Field)
  := do
  match round.val with
  | 0 =>
    let f ← rounds.toss 2#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 1 => engineEngineInst.fields engine.Step.Commit layout1 signers
  | 2 =>
    let f ← rounds.toss 3#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
        1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 3 => engineEngineInst.fields engine.Step.Respond layout1 signers
  | _ =>
    let f ←
      rounds.empty_echo labels.Echo.FinalCheck parties.Side.All
        parties.Side.Signers
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array wire.Field
        1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [moulin_mpc::rounds::nonces]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.nonces
  («from» : parties.Side) : Result (alloc.vec.Vec wire.Field) := do
  let v ← moulin_core.pack.Vector.bytes 64#usize
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ← wire.Field.new wire.Route.Listed s
  let f1 ← wire.Field.between f «from» parties.Side.All
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array wire.Field
      1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_mpc::rounds::commitments]: loop body 0:
    Source: 'moulin/mpc/src/rounds.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.rounds.commitments_loop.body
  (form : alloc.vec.Vec moulin_core.pack.Vector)
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some _ =>
    let s := alloc.vec.Vec.deref form
    let entry1 ←
      alloc.vec.Vec.extend_from_slice
        moulin_core.pack.Vector.Insts.CoreCloneClone entry s
    ok (cont (iter1, entry1))

/-- [moulin_mpc::rounds::commitments]: loop 0:
    Source: 'moulin/mpc/src/rounds.rs' -/
@[rust_loop]
def _root_.moulin_mpc.rounds.commitments_loop
  (iter : core.ops.range.Range Std.Usize)
  (form : alloc.vec.Vec moulin_core.pack.Vector)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, entry1) => rounds.commitments_loop.body form iter1 entry1)
    (iter, entry)

/-- [moulin_mpc::rounds::commitments]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.commitments (count : Std.Usize) : Result wire.Field := do
  let form ← commitment.form 64#usize
  let entry ←
    rounds.commitments_loop { start := 0#usize, «end» := count } form
      (alloc.vec.Vec.new moulin_core.pack.Vector)
  let s := alloc.vec.Vec.deref entry
  wire.Field.new wire.Route.Listed s

/-- [moulin_mpc::rounds::around]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.around
  {E : Type} (engineEngineInst : engine.Engine E)
  (before : alloc.vec.Vec wire.Field) (step : engine.Step)
  (layout1 : layout.Layout) (signers : Std.Usize)
  (after : alloc.vec.Vec wire.Field) :
  Result (alloc.vec.Vec wire.Field)
  := do
  let v ← engineEngineInst.fields step layout1 signers
  let (before1, _) ← alloc.vec.Vec.append Global before v
  let (before2, _) ← alloc.vec.Vec.append Global before1 after
  ok before2

/-- [moulin_mpc::rounds::opened_to_all]:
    Source: 'moulin/mpc/src/rounds.rs' -/
def _root_.moulin_mpc.rounds.opened_to_all (count : Std.Usize) : Result wire.Field := do
  let f ← wire.Field.values count
  wire.Field.between f parties.Side.Signers parties.Side.All

end moulin_mpc
