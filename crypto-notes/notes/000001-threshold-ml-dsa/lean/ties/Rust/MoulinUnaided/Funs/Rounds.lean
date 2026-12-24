-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Convert
import Rust.MoulinUnaided.Funs.Ext
import Rust.MoulinUnaided.Funs.Placement
import Rust.MoulinUnaided.Funs.Share
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::rounds::batch_opening]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.batch_opening
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (round : Std.Usize) (layout : moulin_mpc.layout.Layout) (signers : Std.Usize)
  :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  match round.val with
  | 1 =>
    let f ← moulin_mpc.rounds.commitments 3#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.Upload layout signers (alloc.vec.Vec.new
      moulin_mpc.wire.Field)
  | 2 =>
    let f ← moulin_mpc.rounds.toss 1#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.JointKey layout signers (alloc.vec.Vec.new
      moulin_mpc.wire.Field)
  | _ =>
    moulin_mpc.rounds.around moulin_mpcengineEngineInst (alloc.vec.Vec.new
      moulin_mpc.wire.Field) moulin_mpc.engine.Step.Multiply layout signers
      (alloc.vec.Vec.new moulin_mpc.wire.Field)

/-- [moulin_unaided::rounds::TESTS_Q]
    Source: 'moulin/unaided/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.moulin_unaided.rounds.TESTS_Q : Std.Usize := 21#usize

/-- [moulin_unaided::rounds::DEALT_Q]
    Source: 'moulin/unaided/src/rounds.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.rounds.DEALT_Q : Result Std.Usize := do
  let i ← share.SHARE_Q
  i + rounds.TESTS_Q

/-- [moulin_unaided::rounds::TESTS_P]
    Source: 'moulin/unaided/src/rounds.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.rounds.TESTS_P : Std.Usize := placement.DEAL_SUMS

/-- [moulin_unaided::rounds::DEALT_P]
    Source: 'moulin/unaided/src/rounds.rs' -/
@[global_simps, irreducible]
def _root_.moulin_unaided.rounds.DEALT_P : Result Std.Usize := share.SHARE_P + rounds.TESTS_P

/-- [moulin_unaided::rounds::deal_test]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.deal_test
  (receivers : moulin_mpc.parties.Side) (others : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let v ← moulin_core.pack.Vector.values rounds.TESTS_P
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s
  let listed ←
    moulin_mpc.wire.Field.between f receivers moulin_mpc.parties.Side.All
  let f1 ← moulin_mpc.wire.Field.values rounds.TESTS_P
  let f2 ←
    moulin_mpc.wire.Field.between f1 moulin_mpc.parties.Side.Signers
      moulin_mpc.parties.Side.All
  let f3 ← moulin_mpc.wire.Field.values others
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ f2, listed, f3 ] : Array
      moulin_mpc.wire.Field 3#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_unaided::rounds::dealt]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.dealt : Result moulin_mpc.wire.Field := do
  let i ← rounds.DEALT_P
  let v ← moulin_core.pack.Vector.values i
  let i1 ← rounds.DEALT_Q
  let v1 ← moulin_core.pack.Vector.values_q i1
  let s ← lift (Array.to_slice (Array.make 2#usize [ v, v1 ]))
  moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s

/-- [moulin_unaided::rounds::ciphertexts]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.ciphertexts : Result moulin_mpc.wire.Field := do
  let v ← moulin_core.pack.Vector.bytes ext.KEM_CIPHERTEXT
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s

/-- [moulin_unaided::rounds::keygen_opening]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.keygen_opening
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (round : Std.Usize) (layout : moulin_mpc.layout.Layout) (signers : Std.Usize)
  :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  match round.val with
  | 1 =>
    let f ← moulin_mpc.rounds.commitments 4#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f1 ← rounds.ciphertexts
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.Upload layout signers ret1
  | 2 =>
    let f ← moulin_mpc.rounds.toss 1#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f1 ← rounds.dealt
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.JointKey layout signers ret1
  | _ =>
    let f ← moulin_mpc.rounds.toss 4#u8
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.Multiply layout signers (alloc.vec.Vec.new
      moulin_mpc.wire.Field)

/-- [moulin_unaided::rounds::listed_mod_q]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.listed_mod_q
  (receivers : moulin_mpc.parties.Side) : Result moulin_mpc.wire.Field := do
  let v ← moulin_core.pack.Vector.values_q rounds.TESTS_Q
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s
  moulin_mpc.wire.Field.between f receivers moulin_mpc.parties.Side.All

/-- [moulin_unaided::rounds::stored]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.stored
  (group : moulin_mpc.parties.Side) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let f ←
    moulin_mpc.rounds.empty_echo moulin_mpc.labels.Echo.Stored group group
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
      moulin_mpc.wire.Field 1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_unaided::rounds::reshare_opening]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.reshare_opening
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (round : Std.Usize) (layout : moulin_mpc.layout.Layout) (signers : Std.Usize)
  :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  match round.val with
  | 1 =>
    let f ← moulin_mpc.rounds.commitments 1#usize
    let f1 ←
      moulin_mpc.wire.Field.between f moulin_mpc.parties.Side.New
        moulin_mpc.parties.Side.All
    let f2 ← moulin_mpc.rounds.commitments 3#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f1, f2 ] : Array
        moulin_mpc.wire.Field 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f3 ← rounds.ciphertexts
    let f4 ←
      moulin_mpc.wire.Field.between f3 moulin_mpc.parties.Side.Signers
        moulin_mpc.parties.Side.New
    let f5 ← rounds.ciphertexts
    let f6 ←
      moulin_mpc.wire.Field.between f5 moulin_mpc.parties.Side.New
        moulin_mpc.parties.Side.All
    let y1 ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f4, f6 ] : Array
        moulin_mpc.wire.Field 2#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.Upload layout signers ret1
  | 2 =>
    let f ← moulin_mpc.rounds.toss 1#u8
    let f1 ←
      moulin_mpc.wire.Field.between f moulin_mpc.parties.Side.All
        moulin_mpc.parties.Side.All
    let s ← lift (Array.to_slice (Std.Array.empty moulin_core.pack.Vector))
    let f2 ← moulin_mpc.wire.Field.with_new_entry f1 s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f2 ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let f3 ← rounds.dealt
    let f4 ←
      moulin_mpc.wire.Field.between f3 moulin_mpc.parties.Side.Signers
        moulin_mpc.parties.Side.New
    let y1 ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f4 ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret1 := alloc.slice.Slice.into_vec y1
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.JointKey layout signers ret1
  | _ =>
    let f ← moulin_mpc.rounds.toss 4#u8
    let f1 ←
      moulin_mpc.wire.Field.between f moulin_mpc.parties.Side.New
        moulin_mpc.parties.Side.All
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f1 ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    moulin_mpc.rounds.around moulin_mpcengineEngineInst ret
      moulin_mpc.engine.Step.Multiply layout signers (alloc.vec.Vec.new
      moulin_mpc.wire.Field)

/-- [moulin_unaided::rounds::loading]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.loading : Result moulin_mpc.wire.Field := do
  let i ← rounds.DEALT_Q
  let i1 ← share.SHARE_P + i
  moulin_mpc.rounds.opened_to_all i1

/-- [moulin_unaided::rounds::handed]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.handed : Result moulin_mpc.wire.Field := do
  let v ← moulin_core.pack.Vector.bytes 64#usize
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ←
    moulin_mpc.wire.Field.new (moulin_mpc.wire.Route.Echo
      moulin_mpc.labels.Echo.Handed) s
  moulin_mpc.wire.Field.between f moulin_mpc.parties.Side.Signers
    moulin_mpc.parties.Side.New

/-- [moulin_unaided::rounds::conversion_sums]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.conversion_sums : Result (alloc.vec.Vec moulin_mpc.wire.Field) := do
  let f ← moulin_mpc.rounds.opened_to_all rounds.TESTS_Q
  let f1 ←
    moulin_mpc.rounds.empty_echo moulin_mpc.labels.Echo.Weights
      moulin_mpc.parties.Side.Signers moulin_mpc.parties.Side.New
  let y ←
    lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
      moulin_mpc.wire.Field 2#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [moulin_unaided::rounds::seed]:
    Source: 'moulin/unaided/src/rounds.rs' -/
def _root_.moulin_unaided.rounds.seed : Result moulin_mpc.wire.Field := do
  moulin_mpc.rounds.opened_to_all convert.SEED

end moulin_unaided
