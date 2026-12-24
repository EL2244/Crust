-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.Crs
import Rust.MoulinMPC.Funs.EngineParams
import Rust.MoulinMPC.Funs.EngineRecent
import Rust.MoulinMPC.Funs.EngineSample
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.LongMultiply
import Rust.MoulinMPC.Funs.LongParams
import Rust.MoulinMPC.Funs.Program
import Rust.MoulinMPC.Funs.RingEvals
import Rust.MoulinMPC.Funs.RingInt192
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingNtt
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.RingResidues
import Rust.MoulinMPC.Funs.RingSlot
import Rust.MoulinMPC.Funs.Toss
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::long::openings::joined]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.joined_loop.body
  (x : Slice ring.int192.I192) (iter : core.ops.range.Range Std.Usize)
  (sum : moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × moulin_core.field.Fp)
    moulin_core.field.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let i ← lift (IScalar.hcast .U64 engine.params.RADIX)
    let f ← moulin_core.field.Fp.reduce i
    let f1 ← moulin_core.field.Fp.Insts.CoreOpsArithMulFpFp.mul sum f
    let i1 := Slice.len x
    let i2 ← i1 - 1#usize
    let i3 ← i2 - k
    let i4 ← Slice.index_usize x i3
    let p ← ring.prime.FIELD
    let i5 ← ring.prime.Prime.of_big p i4
    let f2 ← moulin_core.field.Fp.reduce i5
    let sum1 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f1 f2
    ok (cont (iter1, sum1))

/-- [moulin_mpc::engine::long::openings::joined]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.joined_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice ring.int192.I192)
  (sum : moulin_core.field.Fp) :
  Result moulin_core.field.Fp
  := do
  loop
    (fun (iter1, sum1) => engine.long.openings.joined_loop.body x iter1 sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::openings::joined]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.joined
  (x : Slice ring.int192.I192) : Result moulin_core.field.Fp := do
  let i := Slice.len x
  engine.long.openings.joined_loop { start := 0#usize, «end» := i } x
    moulin_core.field.Fp.ZERO

/-- [moulin_mpc::engine::long::openings::OPENINGS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.OPENINGS : Result Std.Usize :=
  engine.params.LANES * engine.params.DIGITS

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop0_loop0.body
  (claims : Slice ring.residues.Residues) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (terms : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some c =>
    let s ← ring.residues.Residues.row terms g
    let x ← Slice.index_usize s c
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let r ← Slice.index_usize claims c
    let s1 ← ring.residues.Residues.row r g
    let i ← Slice.index_usize s1 0#usize
    let i1 ← ring.prime.Prime.add p x i
    let (s2, row_mut_back) ← ring.residues.Residues.row_mut terms g
    let s3 ← Slice.update s2 c i1
    let r1 := row_mut_back s3
    ok (cont (iter1, r1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (claims : Slice ring.residues.Residues) (terms : ring.residues.Residues)
  (g : Std.Usize) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, terms1) => engine.long.openings.Openings.test_loop0_loop0.body
      claims g iter1 terms1)
    (iter, terms)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop0.body
  (claims : Slice ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize) (terms : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some g =>
    let i ← engine.long.openings.OPENINGS
    let terms1 ←
      engine.long.openings.Openings.test_loop0_loop0
        { start := 0#usize, «end» := i } claims terms g
    ok (cont (iter1, terms1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop0
  (iter : core.ops.range.Range Std.Usize)
  (claims : Slice ring.residues.Residues) (terms : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, terms1) => engine.long.openings.Openings.test_loop0.body
      claims iter1 terms1)
    (iter, terms)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop body 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop1_loop0.body
  (bound : ring.int192.I192) (terms : ring.residues.Residues) (l : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool)
  (lane : alloc.vec.Vec ring.int192.I192) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool × (alloc.vec.Vec
    ring.int192.I192)) (Bool × (alloc.vec.Vec ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (holds, lane))
  | some k =>
    let i ← engine.params.DIGITS * l
    let i1 ← i + k
    let i2 ← ring.residues.Residues.centred terms i1
    let lane1 ← alloc.vec.Vec.push lane i2
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) lane1 k
    let i4 ← ring.int192.I192.above i3 bound
    ok (cont (iter1, holds && (i4 = 0#u64), lane1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (bound : ring.int192.I192)
  (terms : ring.residues.Residues) (holds : Bool) (l : Std.Usize)
  (lane : alloc.vec.Vec ring.int192.I192) :
  Result (Bool × (alloc.vec.Vec ring.int192.I192))
  := do
  loop
    (fun (iter1, holds1, lane1) =>
      engine.long.openings.Openings.test_loop1_loop0.body bound terms l iter1
      holds1 lane1)
    (iter, holds, lane)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop1.body
  (v : alloc.vec.Vec moulin_core.field.Fp) (bound : ring.int192.I192)
  (terms : ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some l =>
    let (holds1, lane) ←
      engine.long.openings.Openings.test_loop1_loop0
        { start := 0#usize, «end» := engine.params.DIGITS } bound terms holds l
        (alloc.vec.Vec.new ring.int192.I192)
    let s := alloc.vec.Vec.deref lane
    let f ← engine.long.openings.joined s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v l
    let b ← moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f f1
    ok (cont (iter1, holds1 && b))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.test_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec moulin_core.field.Fp) (bound : ring.int192.I192)
  (terms : ring.residues.Residues) (holds : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) => engine.long.openings.Openings.test_loop1.body v
      bound terms iter1 holds1)
    (iter, holds)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::test]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Openings.test
  (self : engine.long.openings.Openings)
  (claims : Slice ring.residues.Residues) (parties1 : Std.Usize) :
  Result (core.result.Result Unit error.Abort)
  := do
  let i ← lift (UScalar.cast .U64 parties1)
  let i1 ← engine.params.OPENING_BOUND
  let bound ← ring.int192.I192.mul_u64 i1 i
  let terms ← ring.residues.Residues.Insts.CoreCloneClone.clone self.public
  let terms1 ←
    engine.long.openings.Openings.test_loop0
      { start := 0#usize, «end» := 4#usize } claims terms
  let holds ←
    engine.long.openings.Openings.test_loop1
      { start := 0#usize, «end» := engine.params.LANES } self.totals bound
      terms1 true
  error.check error.Abort.Openings holds

/-- [moulin_mpc::engine::long::openings::MAP_BITS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.MAP_BITS : Result Std.U32 := do
  let i ← 49#u32 + 57#u32
  i + 14#u32

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::on]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.on_loop.body
  (self : engine.long.openings.Openings) (values : ring.evals.Evals)
  (iter : core.ops.range.Range Std.Usize) (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let i ← engine.long.openings.OPENINGS
    let i1 ← i * ring.BASE
    let i2 ← engine.long.openings.MAP_BITS
    let sum ← ring.evals.Sums.zero ring.BASE i2 i1
    let s ←
      ring.residues.Residues.centred_row self.maps g 0#usize self.maps.len
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let i3 ← engine.long.openings.MAP_BITS
    let e ← ring.evals.Evals.of_parts ring.N i3 s1
    let sum1 ← ring.evals.Sums.add_inner sum e values
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (s2, row_mut_back) ← ring.residues.Residues.row_mut out g
    let s3 ← ring.evals.Sums.residues sum1 p s2
    let out1 := row_mut_back s3
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::on]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.on_loop
  (iter : core.ops.range.Range Std.Usize)
  (self : engine.long.openings.Openings) (values : ring.evals.Evals)
  (out : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => engine.long.openings.Openings.on_loop.body self
      values iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::on]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Openings.on
  (self : engine.long.openings.Openings) (lk : Slice Std.I64)
  (sk : Slice Std.I64) :
  Result ring.residues.Residues
  := do
  let i ← 2#usize * ring.N
  let v := alloc.vec.Vec.with_capacity Std.I64 i
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  let values1 ←
    moulin_core.secret.SecretVec.extend_from_slice
      I64.Insts.ZeroizeDefaultIsZeroes values lk
  let values2 ←
    moulin_core.secret.SecretVec.extend_from_slice
      I64.Insts.ZeroizeDefaultIsZeroes values1 sk
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) values2
  let s := alloc.vec.Vec.deref v1
  let i1 ← engine.long.openings.MAP_BITS
  let values3 ← ring.evals.Evals.of_parts ring.N i1 s
  let i2 ← engine.long.openings.OPENINGS
  let i3 ← i2 * ring.BASE
  let out ← ring.residues.Residues.zero ring.prime.Modulus.Q1 i3
  engine.long.openings.Openings.on_loop { start := 0#usize, «end» := 4#usize }
    self values3 out

/-- [moulin_mpc::engine::long::openings::reflect]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.reflect_loop.body
  (g : Std.Usize) (x : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some «at» =>
    let i ← «at» / ring.BASE
    let start ← i * ring.BASE
    let j ← «at» % ring.BASE
    let i1 ←
      if start >= j
      then
        do
        let a ← ring.prime.PRIMES
        let p ← Array.index_usize a g
        let i2 ← start - j
        let i3 ← Slice.index_usize x i2
        ring.prime.Prime.sub p 0#u64 i3
      else do
           let i2 ← ring.N - j
           Slice.index_usize x i2
    let s ← Slice.update out «at» i1
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::openings::reflect]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.reflect_loop
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize) (x : Slice Std.U64)
  (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) => engine.long.openings.reflect_loop.body g x iter1
      out1)
    (iter, out)

/-- [moulin_mpc::engine::long::openings::reflect]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.long.openings.reflect
  (g : Std.Usize) (x : Slice Std.U64) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  engine.long.openings.reflect_loop { start := 0#usize, «end» := ring.N } g x
    out

/-- [moulin_mpc::engine::long::openings::LIMB_BITS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.LIMB_BITS : Std.U32 := 25#u32

/-- [moulin_mpc::engine::long::openings::FIRST_LIMB]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.FIRST_LIMB : Array Std.Usize 5#usize :=
  Array.make 5#usize [ 0#usize, 2#usize, 4#usize, 6#usize, 8#usize ]

/-- [moulin_mpc::engine::long::openings::unlimb]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.unlimb
  (g : Std.Usize) (sums : Slice Std.U64) («at» : Std.Usize) (step : Std.Usize)
  :
  Result Std.U64
  := do
  let a ← ring.prime.PRIMES
  let prime ← Array.index_usize a g
  let i ← Array.index_usize engine.long.openings.FIRST_LIMB g
  let i1 ← step * i
  let first ← «at» + i1
  let i2 ← Slice.index_usize sums first
  let i3 ← lift (UScalar.hcast .I64 i2)
  let x ← lift (IScalar.cast .I128 i3)
  let i4 ← g + 1#usize
  let i5 ← Array.index_usize engine.long.openings.FIRST_LIMB i4
  let i6 ← Array.index_usize engine.long.openings.FIRST_LIMB g
  let i7 ← i5 - i6
  let x1 ←
    if i7 = 2#usize
    then
      do
      let i8 ← first + step
      let i9 ← Slice.index_usize sums i8
      let i10 ← lift (UScalar.hcast .I64 i9)
      let i11 ← lift (IScalar.cast .I128 i10)
      let i12 ← i11 <<< engine.long.openings.LIMB_BITS
      x + i12
    else ok x
  ring.prime.Prime.of_wide prime x1

/-- [moulin_mpc::engine::long::openings::LIMBS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.LIMBS : Std.Usize := 8#usize

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop0.body
  (v : alloc.vec.Vec ring.evals.Sums) (singles : ring.residues.Residues) :
  Result (ControlFlow ((alloc.vec.Vec ring.evals.Sums) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, v1) ← alloc.vec.Vec.pop Global v
  match o with
  | none => ok (done singles)
  | some sum =>
    let i := alloc.vec.Vec.len v1
    let l ← i / 4#usize
    let i1 := alloc.vec.Vec.len v1
    let g ← i1 % 4#usize
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (s, row_mut_back) ← ring.residues.Residues.row_mut singles g
    let i2 ← ring.N * l
    let i3 ← l + 1#usize
    let i4 ← ring.N * i3
    let (s1, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) s
        { start := i2, «end» := i4 }
    let s2 ← ring.evals.Sums.residues sum p s1
    let s3 := index_mut_back s2
    let singles1 := row_mut_back s3
    ok (cont (v1, singles1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop0
  (v : alloc.vec.Vec ring.evals.Sums) (singles : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (v1, singles1) => engine.long.openings.Openings.of_loop0.body v1
      singles1)
    (v, singles)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop body 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1_loop0_loop0.body
  (singles : ring.residues.Residues)
  (limbs : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (g : Std.Usize)
  (e : Std.Usize) (l : Std.Usize) (with_singles : Bool)
  (iter : core.ops.range.Range Std.Usize) (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let single ←
      if with_singles
      then
        do
        let s ← ring.residues.Residues.row singles g
        let i1 ← ring.N * l
        let i2 ← i1 + i
        Slice.index_usize s i2
      else ok 0#u64
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U64.Insts.ZeroizeDefaultIsZeroes) limbs
    let s := alloc.vec.Vec.deref v
    let i1 ← engine.long.openings.LIMBS * ring.N
    let i2 ← i1 * e
    let i3 ← i2 + i
    let i4 ← engine.long.openings.unlimb g s i3 ring.N
    let i5 ← ring.prime.Prime.add p i4 single
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) x
        i
    let x1 := index_mut_back i5
    ok (cont (iter1, x1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (singles : ring.residues.Residues)
  (limbs : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (x : alloc.vec.Vec Std.U64) (g : Std.Usize) (e : Std.Usize) (l : Std.Usize)
  (with_singles : Bool) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, x1) => engine.long.openings.Openings.of_loop1_loop0_loop0.body
      singles limbs g e l with_singles iter1 x1)
    (iter, x)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1_loop0.body
  (singles : ring.residues.Residues)
  (limbs : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (maps1 : ring.residues.Residues)
  (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues × (alloc.vec.Vec Std.U64)) (ring.residues.Residues ×
    (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (maps1, x))
  | some e =>
    let i ← 2#usize * engine.params.DIGITS
    let l ← e / i
    let i1 ← 2#usize * engine.params.DIGITS
    let i2 ← e % i1
    let x1 ←
      engine.long.openings.Openings.of_loop1_loop0_loop0
        { start := 0#usize, «end» := ring.N } singles limbs x g e l (i2 =
        1#usize)
    let s := alloc.vec.Vec.deref x1
    let (s1, row_mut_back) ← ring.residues.Residues.row_mut maps1 g
    let i3 ← ring.N * e
    let i4 ← e + 1#usize
    let i5 ← ring.N * i4
    let (s2, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) s1
        { start := i3, «end» := i5 }
    let s3 ← engine.long.openings.reflect g s s2
    let s4 := index_mut_back s3
    let maps2 := row_mut_back s4
    ok (cont (iter1, maps2, x1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (singles : ring.residues.Residues)
  (limbs : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (maps1 : ring.residues.Residues) (x : alloc.vec.Vec Std.U64) (g : Std.Usize)
  :
  Result (ring.residues.Residues × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, maps2, x1) =>
      engine.long.openings.Openings.of_loop1_loop0.body singles limbs g iter1
      maps2 x1)
    (iter, maps1, x)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop body 4:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1_loop1.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.I128) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («public» : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «public»)
  | some c =>
    let i ← c % engine.params.DIGITS
    let single ←
      if i = 0#usize
      then
        do
        let a ← ring.prime.PRIMES
        let p ← Array.index_usize a g
        let i1 ← c / engine.params.DIGITS
        let i2 ← 4#usize * i1
        let i3 ← i2 + g
        let i4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I128)
            v1 i3
        ring.prime.Prime.of_wide p i4
      else ok 0#u64
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let s := alloc.vec.Vec.deref v
    let i1 ← engine.long.openings.LIMBS * c
    let i2 ← engine.long.openings.unlimb g s i1 1#usize
    let i3 ← ring.prime.Prime.add p i2 single
    let (s1, row_mut_back) ← ring.residues.Residues.row_mut «public» g
    let s2 ← Slice.update s1 c i3
    let r := row_mut_back s2
    ok (cont (iter1, r))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop 4:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.I128) («public» : ring.residues.Residues)
  (g : Std.Usize) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, public1) => engine.long.openings.Openings.of_loop1_loop1.body
      v v1 g iter1 public1)
    (iter, «public»)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1.body
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.I128)
  (singles : ring.residues.Residues)
  (limbs : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (maps1 : ring.residues.Residues)
  («public» : ring.residues.Residues) (x : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues × ring.residues.Residues × (alloc.vec.Vec Std.U64))
    (ring.residues.Residues × ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (maps1, «public»))
  | some g =>
    let i ← engine.long.openings.OPENINGS
    let i1 ← i * 2#usize
    let (maps2, x1) ←
      engine.long.openings.Openings.of_loop1_loop0
        { start := 0#usize, «end» := i1 } singles limbs maps1 x g
    let i2 ← engine.long.openings.OPENINGS
    let public1 ←
      engine.long.openings.Openings.of_loop1_loop1
        { start := 0#usize, «end» := i2 } v v1 «public» g
    ok (cont (iter1, maps2, public1, x1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.of_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.I128) (singles : ring.residues.Residues)
  (limbs : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (maps1 : ring.residues.Residues) («public» : ring.residues.Residues)
  (x : alloc.vec.Vec Std.U64) :
  Result (ring.residues.Residues × ring.residues.Residues)
  := do
  loop
    (fun (iter1, maps2, public1, x1) =>
      engine.long.openings.Openings.of_loop1.body v v1 singles limbs iter1
      maps2 public1 x1)
    (iter, maps1, «public», x)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::of]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Openings.of
  (sums : engine.long.openings.Totals)
  (totals : alloc.vec.Vec moulin_core.field.Fp) :
  Result engine.long.openings.Openings
  := do
  let i ← engine.params.LANES * ring.N
  let singles ← ring.residues.Residues.zero ring.prime.Modulus.Q1 i
  let limbs ← ring.evals.Sums.words sums.maps
  let singles1 ← engine.long.openings.Openings.of_loop0 sums.singles singles
  let i1 ← engine.long.openings.OPENINGS
  let i2 ← i1 * 2#usize
  let i3 ← i2 * ring.N
  let maps1 ← ring.residues.Residues.zero ring.prime.Modulus.Q1 i3
  let i4 ← engine.long.openings.OPENINGS
  let «public» ← ring.residues.Residues.zero ring.prime.Modulus.Q1 i4
  let x ← alloc.vec.from_elem core.clone.CloneU64 0#u64 ring.N
  let (maps2, public1) ←
    engine.long.openings.Openings.of_loop1
      { start := 0#usize, «end» := 4#usize } sums.paired sums.single singles1
      limbs maps1 «public» x
  ok { maps := maps2, «public» := public1, totals }

/-- [moulin_mpc::engine::long::openings::POINTS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.POINTS : Std.Usize := 32#usize

/-- [moulin_mpc::engine::long::openings::load]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.load_loop0_loop0_loop0.body
  (t : Std.Usize) (e : Std.Usize) («from» : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (into : Slice (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    8#usize))) (Slice (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some i =>
    let i1 ← Slice.index_usize «from» i
    let i2 ← engine.long.openings.POINTS * e
    let i3 ← i2 + i
    let (a, index_mut_back) ← Slice.index_mut_usize into i3
    let a1 ← Array.update a t i1
    let s := index_mut_back a1
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::openings::load]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.load_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Slice (Array Std.U64 8#usize)) (t : Std.Usize) (e : Std.Usize)
  («from» : Slice Std.U64) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, into1) => engine.long.openings.load_loop0_loop0_loop0.body t e
      «from» iter1 into1)
    (iter, into)

/-- [moulin_mpc::engine::long::openings::load]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.load_loop0_loop0.body
  (block : Std.Usize) (t : Std.Usize) (row : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize)
  (into : Slice (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    8#usize))) (Slice (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some e =>
    let i ← ring.N * e
    let i1 ← engine.long.openings.POINTS * block
    let i2 ← i + i1
    let i3 ← ring.N * e
    let i4 ← block + 1#usize
    let i5 ← engine.long.openings.POINTS * i4
    let i6 ← i3 + i5
    let «from» ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) row { start := i2, «end» := i6 }
    let into1 ←
      engine.long.openings.load_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.long.openings.POINTS } into t e
        «from»
    ok (cont (iter1, into1))

/-- [moulin_mpc::engine::long::openings::load]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.load_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Slice (Array Std.U64 8#usize)) (block : Std.Usize) (t : Std.Usize)
  (row : Slice Std.U64) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, into1) => engine.long.openings.load_loop0_loop0.body block t
      row iter1 into1)
    (iter, into)

/-- [moulin_mpc::engine::long::openings::load]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.load_loop0.body
  (waiting : Slice ring.evals.Evals) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (into : Slice (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U64
    8#usize))) (Slice (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done into)
  | some t =>
    let e ← Slice.index_usize waiting t
    let row ← ring.evals.Evals.row e 0#usize
    let i := Slice.len into
    let i1 ← i / engine.long.openings.POINTS
    let into1 ←
      engine.long.openings.load_loop0_loop0 { start := 0#usize, «end» := i1 }
        into block t row
    ok (cont (iter1, into1))

/-- [moulin_mpc::engine::long::openings::load]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.load_loop0
  (iter : core.ops.range.Range Std.Usize)
  (into : Slice (Array Std.U64 8#usize)) (waiting : Slice ring.evals.Evals)
  (block : Std.Usize) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, into1) => engine.long.openings.load_loop0.body waiting block
      iter1 into1)
    (iter, into)

/-- [moulin_mpc::engine::long::openings::load]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.load
  (into : Slice (Array Std.U64 8#usize)) (waiting : Slice ring.evals.Evals)
  (block : Std.Usize) :
  Result (Slice (Array Std.U64 8#usize))
  := do
  let i := Slice.len waiting
  engine.long.openings.load_loop0 { start := 0#usize, «end» := i } into waiting
    block

/-- [moulin_mpc::engine::long::openings::GROUP]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.GROUP : Std.Usize := 8#usize

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop body 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0_loop0_loop0_loop0.body
  (x : Slice (Array Std.U64 8#usize)) (y : Slice (Array Std.U64 8#usize))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) («open» : Std.U128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U128) Std.U128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «open»)
  | some t =>
    let a ← Slice.index_usize x i
    let i1 ← Array.index_usize a t
    let a1 ← Slice.index_usize y i
    let i2 ← Array.index_usize a1 t
    let i3 ← ring.evals.wide i1 i2
    let open1 ← lift (core.num.U128.wrapping_add «open» i3)
    ok (cont (iter1, open1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize))
  (y : Slice (Array Std.U64 8#usize)) (i : Std.Usize) («open» : Std.U128) :
  Result Std.U128
  := do
  loop
    (fun (iter1, open1) =>
      engine.long.openings.Totals.gather_loop0_loop0_loop0_loop0.body x y i
      iter1 open1)
    (iter, «open»)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0_loop0_loop0.body
  (x : Slice (Array Std.U64 8#usize)) (y : Slice (Array Std.U64 8#usize))
  (iter : core.ops.range.Range Std.Usize) (out : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let «open» ←
      engine.long.openings.Totals.gather_loop0_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.long.openings.GROUP } x y i 0#u128
    let a ← ring.evals.AUX
    let n ← Array.index_usize a 0#usize
    let i1 ← Slice.index_usize out i
    let a1 ← ring.evals.AUX
    let n1 ← Array.index_usize a1 0#usize
    let i2 ← ring.ntt.Ntt.reduce n1 «open»
    let i3 ← ring.ntt.Ntt.add n i1 i2
    let s ← Slice.update out i i3
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (x : Slice (Array Std.U64 8#usize))
  (y : Slice (Array Std.U64 8#usize)) (out : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, out1) =>
      engine.long.openings.Totals.gather_loop0_loop0_loop0.body x y iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0_loop0.body
  (di : alloc.vec.Vec (Array Std.U64 8#usize))
  (li : alloc.vec.Vec (Array Std.U64 8#usize)) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (s : ring.evals.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × ring.evals.Sums)
    ring.evals.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some e =>
    let i ← 2#usize * engine.long.openings.LIMBS
    let c ← e / i
    let i1 ← 2#usize * engine.long.openings.LIMBS
    let m ← e % i1
    let i2 ← ring.N * e
    let i3 ← engine.long.openings.POINTS * block
    let «at» ← i2 + i3
    let i4 ← engine.long.openings.POINTS * c
    let i5 ← c + 1#usize
    let i6 ← engine.long.openings.POINTS * i5
    let x ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U64 8#usize)) di { start := i4, «end» := i6 }
    let i7 ← engine.long.openings.POINTS * m
    let i8 ← m + 1#usize
    let i9 ← engine.long.openings.POINTS * i8
    let y ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice (Array
        Std.U64 8#usize)) li { start := i7, «end» := i9 }
    let (s1, row_mut_back) ← ring.evals.Sums.row_mut s 0#usize
    let i10 ← «at» + engine.long.openings.POINTS
    let (out, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64) s1
        { start := «at», «end» := i10 }
    let out1 ←
      engine.long.openings.Totals.gather_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.long.openings.POINTS } x y out
    let s2 := index_mut_back out1
    let s3 := row_mut_back s2
    ok (cont (iter1, s3))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : ring.evals.Sums)
  (di : alloc.vec.Vec (Array Std.U64 8#usize))
  (li : alloc.vec.Vec (Array Std.U64 8#usize)) (block : Std.Usize) :
  Result ring.evals.Sums
  := do
  loop
    (fun (iter1, s1) => engine.long.openings.Totals.gather_loop0_loop0.body di
      li block iter1 s1)
    (iter, s)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0.body
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (di : alloc.vec.Vec (Array Std.U64 8#usize))
  (li : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals × (alloc.vec.Vec (Array Std.U64 8#usize)) ×
    (alloc.vec.Vec (Array Std.U64 8#usize))) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some block =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut di)
    let s1 := alloc.vec.Vec.deref self.digits
    let s2 ← engine.long.openings.load s s1 block
    let (s3, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut li)
    let s4 := alloc.vec.Vec.deref self.limbs
    let s5 ← engine.long.openings.load s3 s4 block
    let i ← engine.long.openings.OPENINGS
    let i1 ← i * 2#usize
    let i2 ← i1 * engine.long.openings.LIMBS
    let li1 := deref_mut_back1 s5
    let di1 := deref_mut_back s2
    let s6 ←
      engine.long.openings.Totals.gather_loop0_loop0
        { start := 0#usize, «end» := i2 } self.maps di1 li1 block
    ok (cont (iter1, { self with maps := s6 }, di1, li1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.gather_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (di : alloc.vec.Vec (Array Std.U64 8#usize))
  (li : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1, di1, li1) =>
      engine.long.openings.Totals.gather_loop0.body iter1 self1 di1 li1)
    (iter, self, di, li)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::gather]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Totals.gather
  (self : engine.long.openings.Totals) :
  Result engine.long.openings.Totals
  := do
  let a := Array.repeat 8#usize 0#u64
  let i ← engine.long.openings.OPENINGS
  let i1 ← i * engine.long.openings.POINTS
  let di ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64) a
      i1
  let a1 := Array.repeat 8#usize 0#u64
  let i2 ← 2#usize * engine.long.openings.LIMBS
  let i3 ← i2 * engine.long.openings.POINTS
  let li ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64) a1
      i3
  let i4 ← ring.N / engine.long.openings.POINTS
  let self1 ←
    engine.long.openings.Totals.gather_loop0 { start := 0#usize, «end» := i4 }
      self di li
  ok
    {
      self1
        with
        digits := (alloc.vec.Vec.new ring.evals.Evals),
        limbs := (alloc.vec.Vec.new ring.evals.Evals)
    }

/-- [moulin_mpc::engine::long::openings::thirds]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.thirds_loop.body
  (x : Slice Std.I128) (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize x i
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← 1#i64 <<< 40#i32
    let i4 ← i3 - 1#i64
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i
    let i5 ← lift (i2 &&& i4)
    let i6 ← Slice.index_usize x i
    let i7 ← i6 >>> 40#i32
    let i8 ← lift (IScalar.cast .I64 i7)
    let i9 ← 1#i64 <<< 40#i32
    let i10 ← i9 - 1#i64
    let v1 := index_mut_back i5
    let out1 := deref_mut_back v1
    let (v2, deref_mut_back1) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out1
    let i11 ← ring.N + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v2 i11
    let i12 ← lift (i8 &&& i10)
    let i13 ← Slice.index_usize x i
    let i14 ← i13 >>> 80#i32
    let v3 := index_mut_back1 i12
    let out2 := deref_mut_back1 v3
    let (v4, deref_mut_back2) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) out2
    let i15 ← 2#usize * ring.N
    let i16 ← i15 + i
    let (_, index_mut_back2) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v4 i16
    let i17 ← lift (IScalar.cast .I64 i14)
    let v5 := index_mut_back2 i17
    let out3 := deref_mut_back2 v5
    ok (cont (iter1, out3))

/-- [moulin_mpc::engine::long::openings::thirds]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.thirds_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.I128)
  (out : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, out1) => engine.long.openings.thirds_loop.body x iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::openings::thirds]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.thirds
  (x : Slice Std.I128) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let i ← 3#usize * ring.N
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  let out ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  engine.long.openings.thirds_loop { start := 0#usize, «end» := ring.N } x out

/-- [moulin_mpc::engine::long::openings::constants]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.constants_loop0.body
  (digits : Slice (Array Std.I8 8#usize)) (x : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let a ← Slice.index_usize digits 0#usize
    let i ← Array.index_usize a k
    let i1 ← lift (IScalar.cast .I64 i)
    let i2 ← Slice.index_usize x 0#usize
    let i3 ← lift (core.num.I64.wrapping_mul i1 i2)
    let a1 ← Array.update sums k i3
    ok (cont (iter1, a1))

/-- [moulin_mpc::engine::long::openings::constants]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.constants_loop0
  (iter : core.ops.range.Range Std.Usize)
  (digits : Slice (Array Std.I8 8#usize)) (x : Slice Std.I64)
  (sums : Array Std.I64 8#usize) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.long.openings.constants_loop0.body digits x
      iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::engine::long::openings::constants]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.constants_loop1_loop0.body
  (digit : Array Std.I8 8#usize) (value : Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let i ← Array.index_usize sums k
    let i1 ← Array.index_usize digit k
    let i2 ← lift (IScalar.cast .I64 i1)
    let i3 ← lift (core.num.I64.wrapping_mul i2 value)
    let i4 ← lift (core.num.I64.wrapping_sub i i3)
    let a ← Array.update sums k i4
    ok (cont (iter1, a))

/-- [moulin_mpc::engine::long::openings::constants]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.constants_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 8#usize)
  (digit : Array Std.I8 8#usize) (value : Std.I64) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.long.openings.constants_loop1_loop0.body
      digit value iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::engine::long::openings::constants]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.constants_loop1.body
  (digits : Slice (Array Std.I8 8#usize)) (x : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (sums : Array Std.I64 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.I64
    8#usize)) (Array Std.I64 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some i =>
    let digit ← Slice.index_usize digits i
    let i1 ← ring.N - i
    let value ← Slice.index_usize x i1
    let sums1 ←
      engine.long.openings.constants_loop1_loop0
        { start := 0#usize, «end» := engine.params.DIGITS } sums digit value
    ok (cont (iter1, sums1))

/-- [moulin_mpc::engine::long::openings::constants]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.constants_loop1
  (iter : core.ops.range.Range Std.Usize)
  (digits : Slice (Array Std.I8 8#usize)) (x : Slice Std.I64)
  (sums : Array Std.I64 8#usize) :
  Result (Array Std.I64 8#usize)
  := do
  loop
    (fun (iter1, sums1) => engine.long.openings.constants_loop1.body digits x
      iter1 sums1)
    (iter, sums)

/-- [moulin_mpc::engine::long::openings::constants]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.constants
  (digits : Slice (Array Std.I8 8#usize)) (x : Slice Std.I64) :
  Result (Array Std.I64 8#usize)
  := do
  let sums := Array.repeat 8#usize 0#i64
  let sums1 ←
    engine.long.openings.constants_loop0
      { start := 0#usize, «end» := engine.params.DIGITS } digits x sums
  engine.long.openings.constants_loop1 { start := 1#usize, «end» := ring.N }
    digits x sums1

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop0_loop0.body
  (l : Std.Usize) (m : Std.Usize) (sums : Array Std.I64 8#usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← engine.params.DIGITS * l
    let i1 ← i + k
    let i2 ← engine.long.openings.LIMBS * i1
    let «at» ← i2 + m
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.paired «at»
    let i4 ← Array.index_usize sums k
    let i5 ← lift (IScalar.hcast .U64 i4)
    let i6 ← lift (core.num.U64.wrapping_add i3 i5)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        self.paired «at»
    let v := index_mut_back i6
    ok (cont (iter1, { self with paired := v }))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (l : Std.Usize) (m : Std.Usize) (sums : Array Std.I64 8#usize) :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1) =>
      engine.long.openings.Totals.add_constants_loop0_loop0.body l m sums iter1
      self1)
    (iter, self)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop0.body
  (l : Std.Usize) (digits : Slice (Array Std.I8 8#usize))
  (hidden : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (self : engine.long.openings.Totals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some m =>
    let i ← ring.N * m
    let i1 ← m + 1#usize
    let i2 ← ring.N * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) hidden { start := i, «end» := i2 }
    let sums ← engine.long.openings.constants digits s
    let self1 ←
      engine.long.openings.Totals.add_constants_loop0_loop0
        { start := 0#usize, «end» := engine.params.DIGITS } self l m sums
    ok (cont (iter1, self1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (l : Std.Usize) (digits : Slice (Array Std.I8 8#usize))
  (hidden : Slice Std.I64) :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1) => engine.long.openings.Totals.add_constants_loop0.body
      l digits hidden iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop body 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop1_loop0.body
  (l : Std.Usize) (m : Std.Usize)
  (sums : moulin_core.secret.Secret (Array Std.I64 8#usize))
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i ← engine.params.DIGITS * l
    let «at» ← i + k
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.own
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v «at»
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize (zeroize.Zeroize.Blanket
        I64.Insts.ZeroizeDefaultIsZeroes)) sums
    let i2 ← Array.index_usize a k
    let i3 ← ring.int192.I192.from_i64 i2
    let i4 ← lift (UScalar.cast .U32 m)
    let i5 ← 40#u32 * i4
    let i6 ← ring.int192.I192.shl i3 i5
    let i7 ← ring.int192.I192.add i1 i6
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.own
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v1 «at»
    let v2 := index_mut_back i7
    let s := deref_mut_back v2
    ok (cont (iter1, { self with own := s }))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (l : Std.Usize) (m : Std.Usize)
  (sums : moulin_core.secret.Secret (Array Std.I64 8#usize)) :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1) =>
      engine.long.openings.Totals.add_constants_loop1_loop0.body l m sums iter1
      self1)
    (iter, self)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop1.body
  (l : Std.Usize) (digits : Slice (Array Std.I8 8#usize)) (own : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some m =>
    let i ← ring.N * m
    let i1 ← m + 1#usize
    let i2 ← ring.N * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) own { start := i, «end» := i2 }
    let a ← engine.long.openings.constants digits s
    let sums ←
      moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe 8#usize
        (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes)) a
    let self1 ←
      engine.long.openings.Totals.add_constants_loop1_loop0
        { start := 0#usize, «end» := engine.params.DIGITS } self l m sums
    ok (cont (iter1, self1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants_loop1
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (l : Std.Usize) (digits : Slice (Array Std.I8 8#usize)) (own : Slice Std.I64)
  :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1) => engine.long.openings.Totals.add_constants_loop1.body
      l digits own iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_constants]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Totals.add_constants
  (self : engine.long.openings.Totals) (l : Std.Usize)
  (digits : Slice (Array Std.I8 8#usize)) (hidden : Slice Std.I64)
  (own : Slice Std.I64) :
  Result engine.long.openings.Totals
  := do
  let self1 ←
    engine.long.openings.Totals.add_constants_loop0
      { start := 0#usize, «end» := engine.long.openings.LIMBS } self l digits
      hidden
  engine.long.openings.Totals.add_constants_loop1
    { start := 0#usize, «end» := 3#usize } self1 l digits own

/-- [moulin_mpc::engine::long::openings::limbs]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.limbs_loop0_loop0.body
  (centred : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  («at» : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) centred
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← 1#i64 <<< engine.long.openings.LIMB_BITS
    let i3 ← i2 - 1#i64
    let i4 ← «at» + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        out i4
    let i5 ← lift (i1 &&& i3)
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) centred
    let i6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 i
    let i7 ← i6 >>> engine.long.openings.LIMB_BITS
    let out1 := index_mut_back i5
    let i8 ← «at» + ring.N
    let i9 ← i8 + i
    let (_, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        out1 i9
    let out2 := index_mut_back1 i7
    ok (cont (iter1, out2))

/-- [moulin_mpc::engine::long::openings::limbs]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.limbs_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.I64)
  (centred : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  («at» : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => engine.long.openings.limbs_loop0_loop0.body centred
      «at» iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::openings::limbs]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.limbs_loop0.body
  (x : ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let centred ← ring.residues.Residues.centred_row x g 0#usize ring.N
    let i ← Array.index_usize engine.long.openings.FIRST_LIMB g
    let «at» ← ring.N * i
    let i1 ← g + 1#usize
    let i2 ← Array.index_usize engine.long.openings.FIRST_LIMB i1
    let i3 ← Array.index_usize engine.long.openings.FIRST_LIMB g
    let i4 ← i2 - i3
    if i4 = 1#usize
    then
      let i5 ← «at» + ring.N
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.I64) out { start := «at», «end» := i5 }
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) centred
      let s1 := alloc.vec.Vec.deref v
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI64 s s1
      let out1 := index_mut_back s2
      ok (cont (iter1, out1))
    else
      let out1 ←
        engine.long.openings.limbs_loop0_loop0
          { start := 0#usize, «end» := ring.N } out centred «at»
      ok (cont (iter1, out1))

/-- [moulin_mpc::engine::long::openings::limbs]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.limbs_loop0
  (iter : core.ops.range.Range Std.Usize) (x : ring.residues.Residues)
  (out : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, out1) => engine.long.openings.limbs_loop0.body x iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::openings::limbs]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.limbs
  (x : ring.residues.Residues) : Result (alloc.vec.Vec Std.I64) := do
  let i ← engine.long.openings.LIMBS * ring.N
  let out ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i
  engine.long.openings.limbs_loop0 { start := 0#usize, «end» := 4#usize } x out

/-- [moulin_mpc::engine::long::openings::PRODUCT_BITS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.PRODUCT_BITS : Result Std.U32 := do
  let i ← 2#u32 * 49#u32
  let i1 ← i + 14#u32
  i1 + 1#u32

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::products]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.products_loop.body
  (x : engine.long.openings.Side) (y : engine.long.openings.Side)
  (iter : core.ops.range.Range Std.Usize) (both : ring.residues.Residues)
  (crossed : ring.residues.Residues) (hidden : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues × ring.residues.Residues × ring.residues.Residues)
    (ring.residues.Residues × ring.residues.Residues × ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (both, crossed, hidden))
  | some g =>
    let i ← engine.long.openings.PRODUCT_BITS
    let sum ← ring.evals.Sums.zero ring.N i ring.N
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) x.a g
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) y.a g
    let sum1 ← ring.evals.Sums.add_product sum e e1
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let (s, row_mut_back) ← ring.residues.Residues.row_mut both g
    let s1 ← ring.evals.Sums.residues sum1 p s
    let i1 ← engine.long.openings.PRODUCT_BITS
    let sum2 ← ring.evals.Sums.zero ring.N i1 ring.N
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) x.ct g
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) y.a g
    let sum3 ← ring.evals.Sums.add_product sum2 e2 e3
    let e4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) y.ct g
    let e5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) x.a g
    let sum4 ← ring.evals.Sums.add_product sum3 e4 e5
    let a1 ← ring.prime.PRIMES
    let p1 ← Array.index_usize a1 g
    let (s2, row_mut_back1) ← ring.residues.Residues.row_mut crossed g
    let s3 ← ring.evals.Sums.residues sum4 p1 s2
    let i2 ← engine.long.openings.PRODUCT_BITS
    let sum5 ← ring.evals.Sums.zero ring.N i2 ring.N
    let e6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) x.ct g
    let e7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) y.ct g
    let sum6 ← ring.evals.Sums.add_product sum5 e6 e7
    let a2 ← ring.prime.PRIMES
    let p2 ← Array.index_usize a2 g
    let (s4, row_mut_back2) ← ring.residues.Residues.row_mut hidden g
    let s5 ← ring.evals.Sums.residues sum6 p2 s4
    let hidden1 := row_mut_back2 s5
    let crossed1 := row_mut_back1 s3
    let both1 := row_mut_back s1
    ok (cont (iter1, both1, crossed1, hidden1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::products]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.products_loop
  (iter : core.ops.range.Range Std.Usize) (x : engine.long.openings.Side)
  (y : engine.long.openings.Side) (both : ring.residues.Residues)
  (crossed : ring.residues.Residues) (hidden : ring.residues.Residues) :
  Result (ring.residues.Residues × ring.residues.Residues ×
    ring.residues.Residues)
  := do
  loop
    (fun (iter1, both1, crossed1, hidden1) =>
      engine.long.openings.Totals.products_loop.body x y iter1 both1 crossed1
      hidden1)
    (iter, both, crossed, hidden)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::products]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Totals.products
  (self : engine.long.openings.Totals) (x : Std.Usize) (y : Std.Usize) :
  Result ((alloc.vec.Vec Std.I64) × (alloc.vec.Vec Std.I64))
  := do
  let x1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.openings.Side) self.sides x
  let y1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.openings.Side) self.sides y
  let zero ← ring.residues.Residues.zero ring.prime.Modulus.Q1 ring.N
  let both ← ring.residues.Residues.Insts.CoreCloneClone.clone zero
  let crossed ← ring.residues.Residues.Insts.CoreCloneClone.clone zero
  let (both1, crossed1, hidden) ←
    engine.long.openings.Totals.products_loop
      { start := 0#usize, «end» := 4#usize } x1 y1 both crossed zero
  let mapped ← engine.long.openings.limbs both1
  let v ← engine.long.openings.limbs crossed1
  let s := alloc.vec.Vec.deref v
  let mapped1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneI64 mapped s
  let v1 ← engine.long.openings.limbs hidden
  ok (mapped1, v1)

/-- [moulin_mpc::engine::long::openings::LIMB_SUM_BITS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.LIMB_SUM_BITS : Std.U32 := 59#u32

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_pair]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_pair_loop0_loop0_loop0.body
  (l : Std.Usize) (digits : alloc.vec.Vec (Array Std.I8 8#usize))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (rows : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some k =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I8
        8#usize)) digits i
    let i1 ← Array.index_usize a k
    let i2 ← engine.params.DIGITS * l
    let i3 ← i2 + k
    let i4 ← ring.N * i3
    let i5 ← i4 + i
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        rows i5
    let i6 ← lift (IScalar.cast .I64 i1)
    let rows1 := index_mut_back i6
    ok (cont (iter1, rows1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_pair]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_pair_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.I64)
  (l : Std.Usize) (digits : alloc.vec.Vec (Array Std.I8 8#usize))
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, rows1) =>
      engine.long.openings.Totals.add_pair_loop0_loop0_loop0.body l digits i
      iter1 rows1)
    (iter, rows)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_pair]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_pair_loop0_loop0.body
  (l : Std.Usize) (digits : alloc.vec.Vec (Array Std.I8 8#usize))
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I64)) (alloc.vec.Vec Std.I64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done rows)
  | some i =>
    let rows1 ←
      engine.long.openings.Totals.add_pair_loop0_loop0_loop0
        { start := 0#usize, «end» := engine.params.DIGITS } rows l digits i
    ok (cont (iter1, rows1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_pair]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_pair_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (rows : alloc.vec.Vec Std.I64)
  (l : Std.Usize) (digits : alloc.vec.Vec (Array Std.I8 8#usize)) :
  Result (alloc.vec.Vec Std.I64)
  := do
  loop
    (fun (iter1, rows1) =>
      engine.long.openings.Totals.add_pair_loop0_loop0.body l digits iter1
      rows1)
    (iter, rows)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_pair]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_pair_loop0.body
  (lanes : Slice engine.long.openings.Lane) (p : Std.Usize)
  (hidden : alloc.vec.Vec Std.I64)
  (own : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (rows : alloc.vec.Vec Std.I64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals × (alloc.vec.Vec Std.I64))
    (engine.long.openings.Totals × (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, rows))
  | some l =>
    let l1 ← Slice.index_usize lanes l
    let digits ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I8 8#usize))) l1.digits p
    let i := alloc.vec.Vec.len digits
    if i = ring.N
    then
      let rows1 ←
        engine.long.openings.Totals.add_pair_loop0_loop0
          { start := 0#usize, «end» := ring.N } rows l digits
      let s := alloc.vec.Vec.deref digits
      let s1 := alloc.vec.Vec.deref hidden
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) own
      let s2 := alloc.vec.Vec.deref v
      let self1 ← engine.long.openings.Totals.add_constants self l s s1 s2
      ok (cont (iter1, self1, rows1))
    else ok (cont (iter1, self, rows))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_pair]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_pair_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (lanes : Slice engine.long.openings.Lane) (p : Std.Usize)
  (hidden : alloc.vec.Vec Std.I64) (rows : alloc.vec.Vec Std.I64)
  (own : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (engine.long.openings.Totals × (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, self1, rows1) =>
      engine.long.openings.Totals.add_pair_loop0.body lanes p hidden own iter1
      self1 rows1)
    (iter, self, rows)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_pair]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Totals.add_pair
  (self : engine.long.openings.Totals)
  (lanes : Slice engine.long.openings.Lane) (p : Std.Usize) (x : Std.Usize)
  (y : Std.Usize) :
  Result engine.long.openings.Totals
  := do
  let p1 ← engine.long.openings.Totals.products self x y
  let i ← engine.long.openings.OPENINGS
  let i1 ← i * ring.N
  let rows ← alloc.vec.from_elem core.clone.CloneI64 0#i64 i1
  let (mapped, hidden) := p1
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.openings.Side) self.sides x
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.openings.Side) self.sides y
  let s2 ← engine.long.multiply.own_product s.phase s1.phase
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v
  let own ← engine.long.openings.thirds s3
  let (self1, rows1) ←
    engine.long.openings.Totals.add_pair_loop0
      { start := 0#usize, «end» := engine.params.LANES } self lanes p hidden
      rows own
  let s4 := alloc.vec.Vec.deref rows1
  let e ← ring.evals.Evals.of ring.N engine.long.openings.LIMB_SUM_BITS s4
  let v1 ← alloc.vec.Vec.push self1.digits e
  let s5 := alloc.vec.Vec.deref mapped
  let e1 ← ring.evals.Evals.of ring.N engine.long.openings.LIMB_SUM_BITS s5
  let v2 ← alloc.vec.Vec.push self1.limbs e1
  let i2 := alloc.vec.Vec.len v1
  if i2 = engine.long.openings.GROUP
  then
    engine.long.openings.Totals.gather { self1 with digits := v1, limbs := v2 }
  else ok { self1 with digits := v1, limbs := v2 }

/-- [moulin_mpc::engine::long::openings::SINGLE_BITS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.SINGLE_BITS : Result Std.U32 := do
  let i ← 49#u32 + 43#u32
  let i1 ← i + 14#u32
  i1 + 10#u32

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_single]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_single_loop0_loop0.body
  (lw : Slice Std.I64) (row : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (sum : Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.I128) Std.I128)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Slice.index_usize lw i
    let i2 ← lift (IScalar.cast .I128 i1)
    let i3 ← ring.N - i
    let i4 ← Slice.index_usize row i3
    let i5 ← lift (UScalar.hcast .I128 i4)
    let i6 ← lift (core.num.I128.wrapping_mul i2 i5)
    let sum1 ← lift (core.num.I128.wrapping_sub sum i6)
    ok (cont (iter1, sum1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_single]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_single_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (lw : Slice Std.I64)
  (row : Slice Std.U64) (sum : Std.I128) :
  Result Std.I128
  := do
  loop
    (fun (iter1, sum1) =>
      engine.long.openings.Totals.add_single_loop0_loop0.body lw row iter1
      sum1)
    (iter, sum)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_single]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.add_single_loop0.body
  (l : Std.Usize) (lw : Slice Std.I64) («at» : Std.Usize)
  (ct1 : ring.residues.Residues) (weights : ring.evals.Evals)
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some g =>
    let i ← 4#usize * l
    let i1 ← i + g
    let (s, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Sums) self.singles i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.long.openings.Side) self.sides «at»
    let e ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.evals.Evals) s1.a g
    let s2 ← ring.evals.Sums.add_product s e weights
    let row ← ring.residues.Residues.row ct1 g
    let i2 ← Slice.index_usize lw 0#usize
    let i3 ← lift (IScalar.cast .I128 i2)
    let s3 ← ring.residues.Residues.row ct1 g
    let i4 ← Slice.index_usize s3 0#usize
    let i5 ← lift (UScalar.hcast .I128 i4)
    let sum ← i3 * i5
    let v := index_mut_back s2
    let sum1 ←
      engine.long.openings.Totals.add_single_loop0_loop0
        { start := 1#usize, «end» := ring.N } lw row sum
    let i6 ← 4#usize * l
    let i7 ← i6 + g
    let (i8, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I128)
        self.single i7
    let i9 ← i8 + sum1
    let v1 := index_mut_back1 i9
    ok (cont (iter1, { self with singles := v, single := v1 }))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_single]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.add_single_loop0
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (l : Std.Usize) (lw : Slice Std.I64) («at» : Std.Usize)
  (ct1 : ring.residues.Residues) (weights : ring.evals.Evals) :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1) => engine.long.openings.Totals.add_single_loop0.body l
      lw «at» ct1 weights iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::add_single]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Totals.add_single
  (self : engine.long.openings.Totals) (l : Std.Usize) (lw : Slice Std.I64)
  («at» : Std.Usize) (ct1 : ring.residues.Residues) :
  Result engine.long.openings.Totals
  := do
  let i := Slice.len lw
  if i = ring.N
  then
    let i1 ← engine.long.openings.SINGLE_BITS
    let weights ← ring.evals.Evals.of ring.N i1 lw
    engine.long.openings.Totals.add_single_loop0
      { start := 0#usize, «end» := 4#usize } self l lw «at» ct1 weights
  else ok self

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::side]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.side_loop0.body
  (crs1 : crs.Crs) (ct1 : Slice ring.residues.Residues) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec ring.evals.Evals)
  (v1 : alloc.vec.Vec ring.evals.Evals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.evals.Evals) × (alloc.vec.Vec ring.evals.Evals)) ((alloc.vec.Vec
    ring.evals.Evals) × (alloc.vec.Vec ring.evals.Evals)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some g =>
    let r ← crs.Crs.impl.a crs1 k
    let s ← ring.residues.Residues.centred_row r g 0#usize ring.N
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v2
    let i ← engine.long.openings.PRODUCT_BITS
    let e ← ring.evals.Evals.of ring.N i s1
    let v3 ← alloc.vec.Vec.push v e
    let r1 ← Slice.index_usize ct1 k
    let s2 ← ring.residues.Residues.centred_row r1 g 0#usize ring.N
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v4
    let i1 ← engine.long.openings.PRODUCT_BITS
    let e1 ← ring.evals.Evals.of ring.N i1 s3
    let v5 ← alloc.vec.Vec.push v1 e1
    ok (cont (iter1, v3, v5))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::side]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.side_loop0
  (iter : core.ops.range.Range Std.Usize) (crs1 : crs.Crs)
  (ct1 : Slice ring.residues.Residues) (k : Std.Usize)
  (v : alloc.vec.Vec ring.evals.Evals) (v1 : alloc.vec.Vec ring.evals.Evals) :
  Result ((alloc.vec.Vec ring.evals.Evals) × (alloc.vec.Vec ring.evals.Evals))
  := do
  loop
    (fun (iter1, v2, v3) => engine.long.openings.Totals.side_loop0.body crs1
      ct1 k iter1 v2 v3)
    (iter, v, v1)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::side]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.side_loop1.body
  (ct1 : Slice ring.residues.Residues)
  (lanes : Slice engine.long.openings.Lane) (k : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let l1 ← Slice.index_usize lanes l
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) l1.singles k
    let s := alloc.vec.Vec.deref v
    let r ← Slice.index_usize ct1 k
    let self1 ← engine.long.openings.Totals.add_single self l s «at» r
    ok (cont (iter1, self1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::side]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.side_loop1
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (ct1 : Slice ring.residues.Residues)
  (lanes : Slice engine.long.openings.Lane) (k : Std.Usize) («at» : Std.Usize)
  :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1) => engine.long.openings.Totals.side_loop1.body ct1
      lanes k «at» iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::side]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.side_loop2.body
  (ct1 : Slice ring.residues.Residues)
  (lanes : Slice engine.long.openings.Lane) (k : Std.Usize) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some l =>
    let l1 ← Slice.index_usize lanes l
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.I64)) l1.singles k
    let s := alloc.vec.Vec.deref v
    let r ← Slice.index_usize ct1 k
    let self1 ← engine.long.openings.Totals.add_single self l s «at» r
    ok (cont (iter1, self1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::side]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.side_loop2
  (iter : core.ops.range.Range Std.Usize) (self : engine.long.openings.Totals)
  (ct1 : Slice ring.residues.Residues)
  (lanes : Slice engine.long.openings.Lane) (k : Std.Usize) («at» : Std.Usize)
  :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, self1) => engine.long.openings.Totals.side_loop2.body ct1
      lanes k «at» iter1 self1)
    (iter, self)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::side]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Totals.side
  (self : engine.long.openings.Totals) (crs1 : crs.Crs)
  (ct1 : Slice ring.residues.Residues) (phases : Slice Std.I64)
  (lanes : Slice engine.long.openings.Lane) (k : Std.Usize) :
  Result (Std.Usize × engine.long.openings.Totals)
  := do
  let ((«at», fresh), r) ← engine.recent.Recent.position self.recent k
  if fresh
  then
    let i ← ring.N * k
    let i1 ← k + 1#usize
    let i2 ← ring.N * i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.I64) phases { start := i, «end» := i2 }
    let i3 ← engine.long.multiply.OWN_BITS
    let phase ← ring.evals.Evals.of ring.N i3 s
    let (v, v1) ←
      engine.long.openings.Totals.side_loop0
        { start := 0#usize, «end» := 4#usize } crs1 ct1 k (alloc.vec.Vec.new
        ring.evals.Evals) (alloc.vec.Vec.new ring.evals.Evals)
    let i4 := alloc.vec.Vec.len self.sides
    let v2 ←
      if «at» = i4
      then
        alloc.vec.Vec.push self.sides ({ a := v, ct := v1, phase } :
          engine.long.openings.Side)
      else
        do
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            engine.long.openings.Side) self.sides «at»
        ok (index_mut_back { a := v, ct := v1, phase })
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.added k
    if b
    then ok («at», { self with recent := r, sides := v2 })
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.added k
      let v3 := index_mut_back true
      let self1 ←
        engine.long.openings.Totals.side_loop1
          { start := 0#usize, «end» := engine.params.LANES }
          { self with recent := r, sides := v2, added := v3 } ct1 lanes k «at»
      ok («at», self1)
  else
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        self.added k
    if b
    then ok («at», { self with recent := r })
    else
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          self.added k
      let v := index_mut_back true
      let self1 ←
        engine.long.openings.Totals.side_loop2
          { start := 0#usize, «end» := engine.params.LANES }
          { self with recent := r, added := v } ct1 lanes k «at»
      ok («at», self1)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::new]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Totals.new_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (singles : alloc.vec.Vec ring.evals.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.evals.Sums)) (alloc.vec.Vec ring.evals.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done singles)
  | some _ =>
    let i ← engine.long.openings.SINGLE_BITS
    let s ← ring.evals.Sums.zero ring.N i ring.N
    let singles1 ← alloc.vec.Vec.push singles s
    ok (cont (iter1, singles1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::new]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Totals.new_loop
  (iter : core.ops.range.Range Std.Usize)
  (singles : alloc.vec.Vec ring.evals.Sums) :
  Result (alloc.vec.Vec ring.evals.Sums)
  := do
  loop
    (fun (iter1, singles1) => engine.long.openings.Totals.new_loop.body iter1
      singles1)
    (iter, singles)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Totals}::new]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Totals.new
  (ciphertexts : Std.Usize) : Result engine.long.openings.Totals := do
  let i ← 4#usize * engine.params.LANES
  let singles ←
    engine.long.openings.Totals.new_loop { start := 0#usize, «end» := i }
      (alloc.vec.Vec.new ring.evals.Sums)
  let r ← engine.recent.Recent.new
  let v ← alloc.vec.from_elem core.clone.CloneBool false ciphertexts
  let i1 ← engine.long.openings.OPENINGS
  let i2 ← i1 * 2#usize
  let i3 ← i2 * engine.long.openings.LIMBS
  let i4 ← i3 * ring.N
  let s ← ring.evals.Sums.zero ring.N engine.long.openings.LIMB_SUM_BITS i4
  let i5 ← engine.long.openings.OPENINGS
  let i6 ← i5 * engine.long.openings.LIMBS
  let v1 ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i6
  let i7 ← 4#usize * engine.params.LANES
  let v2 ← alloc.vec.from_elem core.clone.CloneI128 0#i128 i7
  let i8 ← engine.long.openings.OPENINGS
  let v3 ←
    alloc.vec.from_elem ring.int192.I192.Insts.CoreCloneClone
      ring.int192.I192.ZERO i8
  let s1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) v3
  ok
    {
      recent := r,
      sides := (alloc.vec.Vec.new engine.long.openings.Side),
      added := v,
      digits := (alloc.vec.Vec.new ring.evals.Evals),
      limbs := (alloc.vec.Vec.new ring.evals.Evals),
      maps := s,
      singles,
      paired := v1,
      single := v2,
      own := s1
    }

/-- [moulin_mpc::engine::long::openings::digits]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.digits_loop.body
  (iter : core.ops.range.Range Std.Usize) (rest : Std.U64)
  (out : Array Std.I8 8#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 × (Array
    Std.I8 8#usize)) (Array Std.I8 8#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let i ← lift (IScalar.hcast .U64 engine.params.RADIX)
    let i1 ← rest % i
    let i2 ← lift (UScalar.hcast .I8 i1)
    let i3 ← engine.params.RADIX / 2#i64
    let i4 ← lift (IScalar.cast .I8 i3)
    let i5 ← i2 - i4
    let a ← Array.update out k i5
    let i6 ← lift (IScalar.hcast .U64 engine.params.RADIX)
    let rest1 ← rest / i6
    ok (cont (iter1, rest1, a))

/-- [moulin_mpc::engine::long::openings::digits]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.digits_loop
  (iter : core.ops.range.Range Std.Usize) (rest : Std.U64)
  (out : Array Std.I8 8#usize) :
  Result (Array Std.I8 8#usize)
  := do
  loop
    (fun (iter1, rest1, out1) => engine.long.openings.digits_loop.body iter1
      rest1 out1)
    (iter, rest, out)

/-- [moulin_mpc::engine::long::openings::digits]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.digits
  (x : Std.I64) : Result (Array Std.I8 8#usize) := do
  let i ← lift (UScalar.cast .U32 engine.params.DIGITS)
  let i1 ← core.num.I64.pow engine.params.RADIX i
  let i2 ← i1 / 2#i64
  let i3 ← x + i2
  let rest ← lift (IScalar.hcast .U64 i3)
  let out := Array.repeat 8#usize 0#i8
  engine.long.openings.digits_loop
    { start := 0#usize, «end» := engine.params.DIGITS } rest out

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Lane}::new]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Lane.new_loop0_loop0.body
  (block : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (any : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some i =>
    let f ← Slice.index_usize block i
    let b ←
      core.cmp.PartialEq.ne.trait_default
        moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f
        moulin_core.field.Fp.ZERO
    ok (cont (iter1, any || b))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Lane}::new]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Lane.new_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (block : Slice moulin_core.field.Fp)
  (any : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, any1) => engine.long.openings.Lane.new_loop0_loop0.body block
      iter1 any1)
    (iter, any)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Lane}::new]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Lane.new_loop0_loop1.body
  (element : alloc.vec.Vec Std.I64) (iter : core.ops.range.Range Std.Usize)
  (cut : alloc.vec.Vec (Array Std.I8 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.I8 8#usize))) (alloc.vec.Vec (Array Std.I8 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done cut)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64)
        element i
    let a ← engine.long.openings.digits i1
    let cut1 ← alloc.vec.Vec.push cut a
    ok (cont (iter1, cut1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Lane}::new]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Lane.new_loop0_loop1
  (iter : core.ops.range.Range Std.Usize)
  (cut : alloc.vec.Vec (Array Std.I8 8#usize))
  (element : alloc.vec.Vec Std.I64) :
  Result (alloc.vec.Vec (Array Std.I8 8#usize))
  := do
  loop
    (fun (iter1, cut1) => engine.long.openings.Lane.new_loop0_loop1.body
      element iter1 cut1)
    (iter, cut)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Lane}::new]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Lane.new_loop0.body
  (ciphertexts : Std.Usize) (weights : Slice moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I8 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec (alloc.vec.Vec (Array Std.I8
    8#usize)))) ((alloc.vec.Vec (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I8 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1))
  | some v2 =>
    let i ← ring.N * v2
    let i1 ← v2 + 1#usize
    let i2 ← ring.N * i1
    let block ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) weights { start := i, «end» := i2 }
    let any ←
      engine.long.openings.Lane.new_loop0_loop0
        { start := 0#usize, «end» := ring.N } block false
    let element ←
      if any
      then
        do
        let s ← ring.slot.from_slots block
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) s
        let s1 := alloc.vec.Vec.deref v3
        alloc.slice.Slice.to_vec core.clone.CloneI64 s1
      else ok (alloc.vec.Vec.new Std.I64)
    if v2 < ciphertexts
    then let v3 ← alloc.vec.Vec.push v element
         ok (cont (iter1, v3, v1))
    else
      let i3 := alloc.vec.Vec.len element
      let cut ←
        engine.long.openings.Lane.new_loop0_loop1
          { start := 0#usize, «end» := i3 } (alloc.vec.Vec.new (Array Std.I8
          8#usize)) element
      let v3 ← alloc.vec.Vec.push v1 cut
      ok (cont (iter1, v, v3))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Lane}::new]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Lane.new_loop0
  (iter : core.ops.range.Range Std.Usize) (ciphertexts : Std.Usize)
  (weights : Slice moulin_core.field.Fp)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.I64))
  (v1 : alloc.vec.Vec (alloc.vec.Vec (Array Std.I8 8#usize))) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.I8 8#usize))))
  := do
  loop
    (fun (iter1, v2, v3) => engine.long.openings.Lane.new_loop0.body
      ciphertexts weights iter1 v2 v3)
    (iter, v, v1)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Lane}::new]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Lane.new
  (ciphertexts : Std.Usize) (weights : Slice moulin_core.field.Fp)
  (total : moulin_core.field.Fp) :
  Result engine.long.openings.Lane
  := do
  let i := Slice.len weights
  let i1 ← i / ring.N
  let (v, v1) ←
    engine.long.openings.Lane.new_loop0 { start := 0#usize, «end» := i1 }
      ciphertexts weights (alloc.vec.Vec.new (alloc.vec.Vec Std.I64))
      (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.I8 8#usize)))
  ok { singles := v, digits := v1, total }

/-- [moulin_mpc::engine::long::openings::weigh]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.weigh
  (toss1 : toss.Coin) (program1 : program.Program) (lane : Std.Usize) :
  Result ((alloc.vec.Vec moulin_core.field.Fp) × moulin_core.field.Fp)
  := do
  let i ← engine.params.LINKS
  let i1 ← i + lane
  let s ← toss.Coin.stream toss1 i1 0#usize
  program.Program.weigh program1 s

/-- [moulin_mpc::engine::long::openings::MOST_CIPHERTEXTS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.MOST_CIPHERTEXTS : Std.Usize := 656#usize

/-- [moulin_mpc::engine::long::openings::MOST_PAIRS]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.MOST_PAIRS : Std.Usize := 728#usize

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop0.body
  (toss1 : toss.Coin) (program1 : program.Program)
  (ct1 : Slice ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (lanes : alloc.vec.Vec engine.long.openings.Lane) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    engine.long.openings.Lane)) (alloc.vec.Vec engine.long.openings.Lane))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lanes)
  | some l =>
    let (weights, total) ← engine.long.openings.weigh toss1 program1 l
    let i := Slice.len ct1
    let s := alloc.vec.Vec.deref weights
    let l1 ← engine.long.openings.Lane.new i s total
    let lanes1 ← alloc.vec.Vec.push lanes l1
    ok (cont (iter1, lanes1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop0
  (iter : core.ops.range.Range Std.Usize) (toss1 : toss.Coin)
  (program1 : program.Program) (ct1 : Slice ring.residues.Residues)
  (lanes : alloc.vec.Vec engine.long.openings.Lane) :
  Result (alloc.vec.Vec engine.long.openings.Lane)
  := do
  loop
    (fun (iter1, lanes1) => engine.long.openings.Openings.new_loop0.body toss1
      program1 ct1 iter1 lanes1)
    (iter, lanes)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop1.body
  (crs1 : crs.Crs) (ct1 : Slice ring.residues.Residues)
  (phases : Slice Std.I64) (layout1 : layout.Layout)
  (lanes : alloc.vec.Vec engine.long.openings.Lane)
  (iter : core.ops.range.Range Std.Usize)
  (totals : engine.long.openings.Totals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some p =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.long.openings.Lane) lanes 0#usize
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I8 8#usize))) l.digits p
    let i := alloc.vec.Vec.len v
    let l1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.long.openings.Lane) lanes 1#usize
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I8 8#usize))) l1.digits p
    let i1 := alloc.vec.Vec.len v1
    let i2 ← i + i1
    let l2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        engine.long.openings.Lane) lanes 2#usize
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        (Array Std.I8 8#usize))) l2.digits p
    let i3 := alloc.vec.Vec.len v2
    let i4 ← i2 + i3
    if i4 > 0#usize
    then
      let s := alloc.vec.Vec.deref lanes
      let a ← layout.Layout.pair layout1 p
      let i5 ← Array.index_usize a 0#usize
      let (x, totals1) ←
        engine.long.openings.Totals.side totals crs1 ct1 phases s i5
      let s1 := alloc.vec.Vec.deref lanes
      let a1 ← layout.Layout.pair layout1 p
      let i6 ← Array.index_usize a1 1#usize
      let (y, totals2) ←
        engine.long.openings.Totals.side totals1 crs1 ct1 phases s1 i6
      let s2 := alloc.vec.Vec.deref lanes
      let totals3 ← engine.long.openings.Totals.add_pair totals2 s2 p x y
      ok (cont (iter1, totals3))
    else ok (cont (iter1, totals))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop1
  (iter : core.ops.range.Range Std.Usize) (crs1 : crs.Crs)
  (ct1 : Slice ring.residues.Residues) (phases : Slice Std.I64)
  (layout1 : layout.Layout) (lanes : alloc.vec.Vec engine.long.openings.Lane)
  (totals : engine.long.openings.Totals) :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, totals1) => engine.long.openings.Openings.new_loop1.body crs1
      ct1 phases layout1 lanes iter1 totals1)
    (iter, totals)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop body 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop2.body
  (crs1 : crs.Crs) (ct1 : Slice ring.residues.Residues)
  (phases : Slice Std.I64) (lanes : alloc.vec.Vec engine.long.openings.Lane)
  (iter : core.ops.range.Range Std.Usize)
  (totals : engine.long.openings.Totals) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Totals) engine.long.openings.Totals)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done totals)
  | some k =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool)
        totals.added k
    if b
    then ok (cont (iter1, totals))
    else
      let l ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.long.openings.Lane) lanes 0#usize
      let v ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.I64)) l.singles k
      let i := alloc.vec.Vec.len v
      let l1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.long.openings.Lane) lanes 1#usize
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.I64)) l1.singles k
      let i1 := alloc.vec.Vec.len v1
      let i2 ← i + i1
      let l2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          engine.long.openings.Lane) lanes 2#usize
      let v2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.I64)) l2.singles k
      let i3 := alloc.vec.Vec.len v2
      let i4 ← i2 + i3
      if i4 > 0#usize
      then
        let s := alloc.vec.Vec.deref lanes
        let (_, totals1) ←
          engine.long.openings.Totals.side totals crs1 ct1 phases s k
        ok (cont (iter1, totals1))
      else ok (cont (iter1, totals))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop 2:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop2
  (iter : core.ops.range.Range Std.Usize) (crs1 : crs.Crs)
  (ct1 : Slice ring.residues.Residues) (phases : Slice Std.I64)
  (lanes : alloc.vec.Vec engine.long.openings.Lane)
  (totals : engine.long.openings.Totals) :
  Result engine.long.openings.Totals
  := do
  loop
    (fun (iter1, totals1) => engine.long.openings.Openings.new_loop2.body crs1
      ct1 phases lanes iter1 totals1)
    (iter, totals)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop body 4:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop3_loop0.body
  (in_ms : ring.residues.Residues) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (openings : engine.long.openings.Openings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Openings) engine.long.openings.Openings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done openings)
  | some c =>
    let s ← ring.residues.Residues.row openings.public g
    let x ← Slice.index_usize s c
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let s1 ← ring.residues.Residues.row in_ms g
    let i ← ring.BASE * c
    let i1 ← Slice.index_usize s1 i
    let i2 ← ring.prime.Prime.sub p x i1
    let (s2, row_mut_back) ← ring.residues.Residues.row_mut openings.public g
    let s3 ← Slice.update s2 c i2
    let r := row_mut_back s3
    ok (cont (iter1, { openings with «public» := r }))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop 4:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (openings : engine.long.openings.Openings) (in_ms : ring.residues.Residues)
  (g : Std.Usize) :
  Result engine.long.openings.Openings
  := do
  loop
    (fun (iter1, openings1) =>
      engine.long.openings.Openings.new_loop3_loop0.body in_ms g iter1
      openings1)
    (iter, openings)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop body 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop3.body
  (in_ms : ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (openings : engine.long.openings.Openings) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.openings.Openings) engine.long.openings.Openings)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done openings)
  | some g =>
    let i ← engine.long.openings.OPENINGS
    let openings1 ←
      engine.long.openings.Openings.new_loop3_loop0
        { start := 0#usize, «end» := i } openings in_ms g
    ok (cont (iter1, openings1))

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]: loop 3:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.Openings.new_loop3
  (iter : core.ops.range.Range Std.Usize)
  (openings : engine.long.openings.Openings) (in_ms : ring.residues.Residues) :
  Result engine.long.openings.Openings
  := do
  loop
    (fun (iter1, openings1) => engine.long.openings.Openings.new_loop3.body
      in_ms iter1 openings1)
    (iter, openings)

/-- [moulin_mpc::engine::long::openings::{moulin_mpc::engine::long::openings::Openings}::new]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.Openings.new
  (setting : engine.Setting) (crs1 : crs.Crs) (toss1 : toss.Coin)
  (program1 : program.Program) (ct1 : Slice ring.residues.Residues)
  (ms : Slice Std.I64) (phases : Slice Std.I64) :
  Result (engine.long.openings.Openings × (moulin_core.secret.Secret
    (alloc.vec.Vec ring.int192.I192)))
  := do
  let i ← layout.Layout.impl.pairs setting.layout
  massert (i <= engine.long.openings.MOST_PAIRS)
  let i1 := Slice.len ct1
  massert (i1 <= engine.long.openings.MOST_CIPHERTEXTS)
  let lanes ←
    engine.long.openings.Openings.new_loop0
      { start := 0#usize, «end» := engine.params.LANES } toss1 program1 ct1
      (alloc.vec.Vec.new engine.long.openings.Lane)
  let i2 := Slice.len ct1
  let totals ← engine.long.openings.Totals.new i2
  let i3 ← layout.Layout.impl.pairs setting.layout
  let totals1 ←
    engine.long.openings.Openings.new_loop1 { start := 0#usize, «end» := i3 }
      crs1 ct1 phases setting.layout lanes totals
  let i4 := Slice.len ct1
  let totals2 ←
    engine.long.openings.Openings.new_loop2 { start := 0#usize, «end» := i4 }
      crs1 ct1 phases lanes totals1
  let totals3 ← engine.long.openings.Totals.gather totals2
  let own ←
    moulin_core.secret.Secret.Insts.CoreCloneClone.clone
      (core.clone.CloneallocvecVec ring.int192.I192.Insts.CoreCloneClone)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) totals3.own
  let l ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.openings.Lane) lanes 0#usize
  let l1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.openings.Lane) lanes 1#usize
  let l2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      engine.long.openings.Lane) lanes 2#usize
  let y ←
    lift (Std.Array.to_slice
      (Array.make 3#usize [ l.total, l1.total, l2.total ] : Array
      moulin_core.field.Fp 3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let openings ← engine.long.openings.Openings.of totals3 ret
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 ring.N
  let s := alloc.vec.Vec.deref v
  let in_ms ← engine.long.openings.Openings.on openings ms s
  let openings1 ←
    engine.long.openings.Openings.new_loop3
      { start := 0#usize, «end» := 4#usize } openings in_ms
  ok (openings1, own)

/-- [moulin_mpc::engine::long::openings::test_own]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.test_own_loop.body
  (iv : Slice ring.int192.I192) (own : Slice ring.int192.I192)
  (iter : core.ops.range.Range Std.Usize) (outside : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some c =>
    let i ← Slice.index_usize iv c
    let i1 ← Slice.index_usize own c
    let i2 ← ring.int192.I192.add i i1
    let i3 ← engine.long.params.OPENING_INTERVAL
    let i4 ← engine.sample.Interval.outside i3 i2
    let outside1 ← lift (outside ||| i4)
    ok (cont (iter1, outside1))

/-- [moulin_mpc::engine::long::openings::test_own]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.test_own_loop
  (iter : core.ops.range.Range Std.Usize) (iv : Slice ring.int192.I192)
  (own : Slice ring.int192.I192) (outside : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, outside1) => engine.long.openings.test_own_loop.body iv own
      iter1 outside1)
    (iter, outside)

/-- [moulin_mpc::engine::long::openings::test_own]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.test_own
  (iv : Slice ring.int192.I192) (own : Slice ring.int192.I192) :
  Result (core.result.Result Unit error.Abort)
  := do
  let i ← engine.long.openings.OPENINGS
  let outside ←
    engine.long.openings.test_own_loop { start := 0#usize, «end» := i } iv own
      0#u64
  let i1 ← core.hint.black_box outside
  let i2 ← ct.open core.marker.CopyU64 i1
  error.check error.Abort.OwnTerms (i2 = 0#u64)

/-- [moulin_mpc::engine::long::openings::masks]: loop body 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.masks_loop0.body
  (iv : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (iter : core.ops.range.Range Std.Usize)
  (lm : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lm)
  | some c =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) lm
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v c
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) iv
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v1 c
    let i2 ← ring.int192.I192.add i i1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) lm
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v2 c
    let v3 := index_mut_back i2
    let lm1 := deref_mut_back v3
    ok (cont (iter1, lm1))

/-- [moulin_mpc::engine::long::openings::masks]: loop 0:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.masks_loop0
  (iter : core.ops.range.Range Std.Usize)
  (iv : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (lm : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  := do
  loop
    (fun (iter1, lm1) => engine.long.openings.masks_loop0.body iv iter1 lm1)
    (iter, lm)

/-- [moulin_mpc::engine::long::openings::masks]: loop body 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.openings.masks_loop1.body
  (iter : core.ops.range.Range Std.Usize)
  (lm : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lm)
  | some l =>
    let «at» ← engine.params.DIGITS * l
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) lm
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v «at»
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) lm
    let i1 ← «at» + 1#usize
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        ring.int192.I192) v1 { start := «at», «end» := i1 }
    let f ← engine.long.openings.joined s
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) lm
    let i2 ← «at» + engine.params.DIGITS
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
        ring.int192.I192) v2 { start := «at», «end» := i2 }
    let f1 ← engine.long.openings.joined s1
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithSubFpFp.sub f f1
    let i3 ← engine.sample.near i f2
    let (v3, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) lm
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        ring.int192.I192) v3 «at»
    let v4 := index_mut_back i3
    let lm1 := deref_mut_back v4
    ok (cont (iter1, lm1))

/-- [moulin_mpc::engine::long::openings::masks]: loop 1:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.openings.masks_loop1
  (iter : core.ops.range.Range Std.Usize)
  (lm : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  := do
  loop
    (fun (iter1, lm1) => engine.long.openings.masks_loop1.body iter1 lm1)
    (iter, lm)

/-- [moulin_mpc::engine::long::openings::masks]:
    Source: 'moulin/mpc/src/engine/openings.rs' -/
def _root_.moulin_mpc.engine.long.openings.masks
  (draws : engine.sample.Draws) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192)))
  := do
  let i ← engine.long.params.OPENING_INTERVAL
  let i1 ← engine.long.openings.OPENINGS
  let iv ← engine.sample.interval draws (Rust.toStr "lane-interval") 0#usize i i1
  let c ← engine.long.params.OPENING_TAIL
  let i2 ← engine.long.openings.OPENINGS
  let lm ← engine.sample.big draws (Rust.toStr "lane") 0#usize c i2
  let i3 ← engine.long.openings.OPENINGS
  let lm1 ←
    engine.long.openings.masks_loop0 { start := 0#usize, «end» := i3 } iv lm
  let lm2 ←
    engine.long.openings.masks_loop1
      { start := 0#usize, «end» := engine.params.LANES } lm1
  ok (iv, lm2)

/-- [moulin_mpc::engine::long::openings::_]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings._ : Result Unit := do
  let i ← engine.params.RADIX / 2#i64
  let i1 ← engine.long.openings.MOST_PAIRS * ring.N
  let i2 ← lift (UScalar.hcast .I64 i1)
  let i3 ← i * i2
  let i4 ← i3 <<< 25#i32
  let i5 ← 11#i64 <<< 56#i32
  massert (i4 < i5)

/-- [moulin_mpc::engine::long::openings::_#1]
    Source: 'moulin/mpc/src/engine/openings.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.openings.__1 : Result Unit := do
  let i ← 49#i32 + 43#i32
  let i1 ← i + 14#i32
  let i2 ← i1 - 64#i32
  let i3 ← engine.long.openings.MOST_CIPHERTEXTS <<< i2
  let i4 ← engine.long.openings.SINGLE_BITS
  let i5 ← i4 - 64#u32
  let i6 ← 1#usize <<< i5
  massert (i3 <= i6)

end moulin_mpc
