-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GraupelKeygen.Types
import Rust.GraupelKeygen.Ext
import Rust.GraupelKeygen.Funs.Claims
import Rust.GraupelKeygen.Funs.Draws
import Rust.GraupelKeygen.Funs.Layout
import Rust.GraupelKeygen.Funs.Projection
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

variable [X : Ext]

/-- [graupel_keygen::rounds::projections]: loop body 0:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.rounds.projections_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some b =>
    let i ← projection.width b
    let v ← moulin_core.pack.Vector.integers draws.places.PROJECTION i
    let entry1 ← alloc.vec.Vec.push entry v
    ok (cont (iter1, entry1))

/-- [graupel_keygen::rounds::projections]: loop 0:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop]
def _root_.graupel_keygen.rounds.projections_loop
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, entry1) => rounds.projections_loop.body iter1 entry1)
    (iter, entry)

/-- [graupel_keygen::rounds::projections]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.projections : Result (alloc.vec.Vec moulin_core.pack.Vector) := do
  let i ← projection.ALL_GROUPS
  let entry := alloc.vec.Vec.with_capacity moulin_core.pack.Vector i
  let i1 ← projection.ALL_GROUPS
  rounds.projections_loop { start := 0#usize, «end» := i1 } entry

/-- [graupel_keygen::rounds::below]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.below
  (count : Std.Usize) (modulus : Std.U64) :
  Result moulin_core.pack.Vector
  := do
  let i ← graupel.hash.width modulus
  ok { count, bits := i, modulus }

/-- [graupel_keygen::rounds::upload]: loop body 1:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.rounds.upload_loop0_loop0.body
  (rows : alloc.vec.Vec graupel_fhe.table.Row) (r : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some i =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        r2.primes i
    let v ← rounds.below r1.count i1
    let entry1 ← alloc.vec.Vec.push entry v
    ok (cont (iter1, entry1))

/-- [graupel_keygen::rounds::upload]: loop 1:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop]
def _root_.graupel_keygen.rounds.upload_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) (r : Std.Usize) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, entry1) => rounds.upload_loop0_loop0.body rows r iter1 entry1)
    (iter, entry)

/-- [graupel_keygen::rounds::upload]: loop body 0:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.rounds.upload_loop0.body
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (iter : core.ops.range.Range Std.Usize)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done entry)
  | some r =>
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        graupel_fhe.table.Row) rows r
    let i := alloc.vec.Vec.len r1.primes
    let entry1 ←
      rounds.upload_loop0_loop0 { start := 0#usize, «end» := i } rows entry r
    ok (cont (iter1, entry1))

/-- [graupel_keygen::rounds::upload]: loop 0:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop]
def _root_.graupel_keygen.rounds.upload_loop0
  (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec graupel_fhe.table.Row)
  (entry : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, entry1) => rounds.upload_loop0.body rows iter1 entry1)
    (iter, entry)

/-- [graupel_keygen::rounds::upload]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.upload : Result (alloc.vec.Vec moulin_core.pack.Vector) := do
  let rows ← ext.rows_in_order
  let i := alloc.vec.Vec.len rows
  let entry ←
    rounds.upload_loop0 { start := 0#usize, «end» := i } rows
      (alloc.vec.Vec.new moulin_core.pack.Vector)
  let i1 ← graupel.fips.LEN_K
  let i2 ← graupel.fips.Q
  let v ← rounds.below i1 i2
  alloc.vec.Vec.push entry v

/-- [graupel_keygen::rounds::PROJECT]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.rounds.PROJECT : Std.Usize := 26#usize

/-- [graupel_keygen::rounds::UPLOAD]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.rounds.UPLOAD : Std.Usize := 24#usize

/-- [graupel_keygen::rounds::of_uploaders]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.of_uploaders
  (round : Std.Usize) : Result (Option moulin_mpc.wire.Field) := do
  if round = rounds.UPLOAD
  then
    let v ← rounds.upload
    let s := alloc.vec.Vec.deref v
    let f ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s
    ok (some f)
  else
    if round = rounds.PROJECT
    then
      let v ← rounds.projections
      let s := alloc.vec.Vec.deref v
      let f ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Summed s
      ok (some f)
    else ok none

/-- [graupel_keygen::rounds::list]: loop body 0:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop_body]
def _root_.graupel_keygen.rounds.list_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.pack.Vector)) (alloc.vec.Vec moulin_core.pack.Vector))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← claims.ON_SHARES
    let i2 ← i1 / graupel_fhe.opening.LIMBS
    let i3 ← Array.index_usize graupel_fhe.opening.PRIMES i
    let v ← rounds.below i2 i3
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [graupel_keygen::rounds::list]: loop 0:
    Source: 'graupel/keygen/src/rounds.rs' -/
@[rust_loop]
def _root_.graupel_keygen.rounds.list_loop
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec moulin_core.pack.Vector) :
  Result (alloc.vec.Vec moulin_core.pack.Vector)
  := do
  loop
    (fun (iter1, out1) => rounds.list_loop.body iter1 out1)
    (iter, out)

/-- [graupel_keygen::rounds::list]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.list : Result (alloc.vec.Vec moulin_core.pack.Vector) := do
  let out :=
    alloc.vec.Vec.with_capacity moulin_core.pack.Vector
      graupel_fhe.opening.LIMBS
  rounds.list_loop { start := 0#usize, «end» := graupel_fhe.opening.LIMBS } out

/-- [graupel_keygen::rounds::CHECK_ECHOES]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.rounds.CHECK_ECHOES : Array moulin_mpc.labels.Echo 2#usize :=
  Array.make 2#usize [
    moulin_mpc.labels.Echo.KeyCommit, moulin_mpc.labels.Echo.KeyOpen
    ]

/-- [graupel_keygen::rounds::of_all]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.of_all
  (round : Std.Usize) : Result (alloc.vec.Vec moulin_mpc.wire.Field) := do
  match round.val with
  | 23 =>
    let i ← layout.LONG_MASKS + claims.COIN
    let f ← moulin_mpc.wire.Field.values i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 24 => ok (alloc.vec.Vec.new moulin_mpc.wire.Field)
  | 26 =>
    let i ← 2#usize * draws.places.PROJECTION
    let f ← moulin_mpc.wire.Field.values i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 28 =>
    let f ← moulin_mpc.wire.Field.values draws.places.DIGITS
    let f1 ←
      moulin_mpc.rounds.empty_echo moulin_mpc.labels.Echo.Weights
        moulin_mpc.parties.Side.Signers moulin_mpc.parties.Side.Signers
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
        moulin_mpc.wire.Field 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 29 =>
    let f ← moulin_mpc.wire.Field.values claims.COIN
    let v ← rounds.list
    let s := alloc.vec.Vec.deref v
    let f1 ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
        moulin_mpc.wire.Field 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 30 =>
    let e ← Array.index_usize rounds.CHECK_ECHOES 0#usize
    let f ← moulin_mpc.rounds.check_commit e
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 31 =>
    let e ← Array.index_usize rounds.CHECK_ECHOES 1#usize
    let f ← moulin_mpc.rounds.check_open e
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | 32 =>
    let v ← moulin_core.pack.Vector.bytes moulin_mpc.wire.TAG
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let f ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Handed s
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)
  | _ =>
    let f ← moulin_mpc.wire.Field.values claims.COIN
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [graupel_keygen::rounds::first]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.first (count : Std.Usize) : Result moulin_mpc.parties.Parties := do
  let v ← claims.numbers count
  ok { kind := moulin_mpc.task.Kind.KeyGen, signers := v, new := 0#usize }

/-- [graupel_keygen::rounds::POINT]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.rounds.POINT : Result Std.Usize := do
  let i ← claims.ON_SHARES
  draws.places.OPENING + i

/-- [graupel_keygen::rounds::POINT_BYTES]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible]
def _root_.graupel_keygen.rounds.POINT_BYTES : Result Std.Usize := do
  let i ← rounds.POINT
  graupel.sharing.length i

/-- [graupel_keygen::rounds::streamed]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.streamed
  («from» : Std.Usize) («to» : Std.Usize) (threshold : Std.Usize)
  (parties : Std.Usize) :
  Result Bool
  := do
  if «to» != «from»
  then
    let i ← «to» + parties
    let i1 ← i - «from»
    let i2 ← i1 % parties
    ok (i2 < threshold)
  else ok false

/-- [graupel_keygen::rounds::travels]:
    Source: 'graupel/keygen/src/rounds.rs' -/
def _root_.graupel_keygen.rounds.travels
  («from» : Std.Usize) («to» : Std.Usize) (threshold : Std.Usize)
  (parties : Std.Usize) :
  Result Bool
  := do
  if «to» != «from»
  then let b ← rounds.streamed «from» «to» threshold parties
       ok (¬ b)
  else ok false

/-- [graupel_keygen::rounds::STORE]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.rounds.STORE : Std.Usize := 32#usize

/-- [graupel_keygen::rounds::MASK]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.rounds.MASK : Std.Usize := 23#usize

/-- [graupel_keygen::rounds::LIST]
    Source: 'graupel/keygen/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.graupel_keygen.rounds.LIST : Std.Usize := 29#usize

end graupel_keygen
