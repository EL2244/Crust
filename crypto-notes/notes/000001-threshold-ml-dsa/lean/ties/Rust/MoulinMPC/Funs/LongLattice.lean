-- Written by code/translate.sh from the crate moulin-mpc. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMPC.Types
import Rust.MoulinCore.Models.Types
import Rust.MoulinMPC.Funs.AllocSrcVecMod
import Rust.MoulinMPC.Funs.Channel
import Rust.MoulinMPC.Funs.Crs
import Rust.MoulinMPC.Funs.EngineMod
import Rust.MoulinMPC.Funs.EngineParams
import Rust.MoulinMPC.Funs.EngineRelations
import Rust.MoulinMPC.Funs.EngineSample
import Rust.MoulinMPC.Funs.Error
import Rust.MoulinMPC.Funs.Layout
import Rust.MoulinMPC.Funs.LongMultiply
import Rust.MoulinMPC.Funs.LongOpenings
import Rust.MoulinMPC.Funs.LongParams
import Rust.MoulinMPC.Funs.LongProject
import Rust.MoulinMPC.Funs.RingInt192
import Rust.MoulinMPC.Funs.RingMod
import Rust.MoulinMPC.Funs.RingPrime
import Rust.MoulinMPC.Funs.RingResidues
import Rust.MoulinMPC.Funs.RingSlot
import Rust.MoulinMPC.Funs.Toss
import Rust.MoulinMPC.Funs.Wire
import Rust.MoulinMPC.Funs.ZeroizeSrcLib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_mpc

variable [X : moulin_core.Ext]

/-- [moulin_mpc::engine::long::lattice::LENGTHS]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.lattice.LENGTHS : Result (Array Std.Usize 4#usize) := do
  let i ← engine.params.RANK * ring.ESCROW
  let i1 ← 2#usize * ring.N
  let i2 ← engine.params.LOW
  let i3 ← i2 * ring.BASE
  ok (Array.make 4#usize [ i, i1, ring.N, i3 ])

/-- [moulin_mpc::engine::long::lattice::DEGREES]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.lattice.DEGREES : Array Std.Usize 4#usize :=
  Array.make 4#usize [ ring.ESCROW, ring.ESCROW, ring.N, ring.BASE ]

/-- [moulin_mpc::engine::long::lattice::SMALL_BITS]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.lattice.SMALL_BITS : Std.U32 := 6#u32

/-- [moulin_mpc::engine::long::lattice::MASK_BITS]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.lattice.MASK_BITS : Result Std.U32 :=
  engine.params.RESPONSE_BITS - 1#u32

/-- [moulin_mpc::engine::long::lattice::vector]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.vector
  (draws : engine.sample.Draws) («name» : Str) (masks : Bool)
  (count : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  if masks
  then
    let c ← engine.params.MASK
    engine.sample.narrow draws «name» 1#usize c count
  else engine.sample.small draws «name» 0#usize count

/-- [moulin_mpc::engine::long::lattice::draw]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.draw_loop.body
  (i : Std.Usize) (draws : engine.sample.Draws) (masks : Bool)
  (iter : core.ops.range.Range Std.Usize) (x : engine.relations.Values) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.relations.Values) engine.relations.Values)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some place =>
    if place = i
    then
      let a ← engine.long.lattice.LENGTHS
      let i1 ← Array.index_usize a 0#usize
      let s ← engine.long.lattice.vector draws (Rust.toStr "rk") masks i1
      let v ← alloc.vec.Vec.push x.rk s
      ok (cont (iter1, { x with rk := v }))
    else
      let s ←
        moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes)
      let v ← alloc.vec.Vec.push x.rk s
      ok (cont (iter1, { x with rk := v }))

/-- [moulin_mpc::engine::long::lattice::draw]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.draw_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (draws : engine.sample.Draws) (masks : Bool) (x : engine.relations.Values) :
  Result engine.relations.Values
  := do
  loop
    (fun (iter1, x1) => engine.long.lattice.draw_loop.body i draws masks iter1
      x1)
    (iter, x)

/-- [moulin_mpc::engine::long::lattice::draw]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.draw
  (setting : engine.Setting) (draws : engine.sample.Draws) (masks : Bool) :
  Result (engine.relations.Values × (Array (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I64)) 4#usize))
  := do
  let x ← engine.relations.Values.Insts.CoreDefaultDefault.default
  let i := alloc.vec.Vec.len setting.parties
  let x1 ←
    engine.long.lattice.draw_loop { start := 0#usize, «end» := i }
      setting.place draws masks x
  let s ← engine.long.lattice.vector draws (Rust.toStr "sk") masks ring.N
  let s1 ← engine.long.lattice.vector draws (Rust.toStr "uk") masks ring.N
  let s2 ← engine.long.lattice.vector draws (Rust.toStr "ck") masks ring.N
  let i1 ← engine.params.LOW
  let i2 ← i1 * ring.BASE
  let s3 ← engine.long.lattice.vector draws (Rust.toStr "cn") masks i2
  let i3 ←
    if masks
    then engine.long.lattice.MASK_BITS
    else ok engine.long.lattice.SMALL_BITS
  let a ← engine.long.lattice.LENGTHS
  let i4 ← Array.index_usize a 0#usize
  let e2 ← engine.long.lattice.vector draws (Rust.toStr "e2") masks i4
  let a1 ← engine.long.lattice.LENGTHS
  let i5 ← Array.index_usize a1 1#usize
  let e3 ← engine.long.lattice.vector draws (Rust.toStr "e3") masks i5
  let a2 ← engine.long.lattice.LENGTHS
  let i6 ← Array.index_usize a2 2#usize
  let s4 ← engine.long.lattice.vector draws (Rust.toStr "e4") masks i6
  let a3 ← engine.long.lattice.LENGTHS
  let i7 ← Array.index_usize a3 3#usize
  let s5 ← engine.long.lattice.vector draws (Rust.toStr "e5") masks i7
  ok ({ x1 with sk := s, uk := s1, ck := s2, cn := s3, bits := i3 },
    Array.make 4#usize [ e2, e3, s4, s5 ])

/-- [moulin_mpc::engine::long::lattice::committed]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.committed_loop0_loop0.body
  (ym : Slice Std.I128) (g : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a g
    let i1 ← Slice.index_usize ym i
    let i2 ← ring.prime.Prime.of_wide p i1
    let s ← Slice.update row i i2
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::lattice::committed]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.committed_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (ym : Slice Std.I128) (g : Std.Usize)
  (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => engine.long.lattice.committed_loop0_loop0.body ym g
      iter1 row1)
    (iter, row)

/-- [moulin_mpc::engine::long::lattice::committed]: loop body 2:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.committed_loop0_loop1.body
  (lm : Slice ring.int192.I192) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let i ← engine.params.LINKS
    let i1 ←
      if c < i
      then ok 0#u64
      else
        do
        let a ← ring.prime.PRIMES
        let p ← Array.index_usize a g
        let i2 ← engine.params.LINKS
        let i3 ← c - i2
        let i4 ← Slice.index_usize lm i3
        ring.prime.Prime.of_big p i4
    let i2 ← engine.params.YM
    let i3 ← i2 + c
    let i4 ← ring.BASE * i3
    let s ← Slice.update row i4 i1
    ok (cont (iter1, s))

/-- [moulin_mpc::engine::long::lattice::committed]: loop 2:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.committed_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (lm : Slice ring.int192.I192)
  (g : Std.Usize) (row : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, row1) => engine.long.lattice.committed_loop0_loop1.body lm g
      iter1 row1)
    (iter, row)

/-- [moulin_mpc::engine::long::lattice::committed]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.committed_loop0.body
  (ym : Slice Std.I128) (lm : Slice ring.int192.I192)
  (gm : ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (out : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some g =>
    let (row, row_mut_back) ← ring.residues.Residues.row_mut out g
    let i ← engine.params.YM
    let i1 ← i * ring.BASE
    let row1 ←
      engine.long.lattice.committed_loop0_loop0
        { start := 0#usize, «end» := i1 } ym g row
    let i2 ← engine.params.YM
    let i3 ← i2 * ring.BASE
    let (s, index_mut_back) ←
      core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) row1
        { start := i3 }
    let s1 ← ring.residues.Residues.row gm g
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let i4 ← engine.params.CLAIMS
    let row2 := index_mut_back s2
    let row3 ←
      engine.long.lattice.committed_loop0_loop1
        { start := 0#usize, «end» := i4 } lm g row2
    let out1 := row_mut_back row3
    ok (cont (iter1, out1))

/-- [moulin_mpc::engine::long::lattice::committed]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.committed_loop0
  (iter : core.ops.range.Range Std.Usize) (ym : Slice Std.I128)
  (lm : Slice ring.int192.I192) (out : ring.residues.Residues)
  (gm : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, out1) => engine.long.lattice.committed_loop0.body ym lm gm
      iter1 out1)
    (iter, out)

/-- [moulin_mpc::engine::long::lattice::committed]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.committed
  (draws : engine.sample.Draws) (ym : Slice Std.I128)
  (lm : Slice ring.int192.I192) :
  Result ring.residues.Residues
  := do
  let i ← engine.params.LOW
  let i1 ← i * ring.BASE
  let out ← ring.residues.Residues.zero ring.prime.Modulus.Q1 i1
  let i2 ← engine.params.CLAIMS
  let i3 ← i2 * ring.BASE
  let gm ←
    engine.sample.residues draws (Rust.toStr "gm") 0#usize ring.prime.Modulus.Q1 i3
  engine.long.lattice.committed_loop0 { start := 0#usize, «end» := 4#usize } ym
    lm out gm

/-- [moulin_mpc::engine::long::lattice::sent]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.sent
  (negated : ring.residues.Residues) (error1 : ring.residues.Residues) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let field ← ring.residues.Residues.Insts.CoreCloneClone.clone error1
  let field1 ← ring.residues.Residues.sub field negated
  ring.residues.Residues.write field1

/-- [moulin_mpc::engine::long::lattice::OVER_FIRST]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[global_simps, irreducible]
def _root_.moulin_mpc.engine.long.lattice.OVER_FIRST : ring.int192.I192 :=
  Array.make 3#usize [ 15822584702296339912#u64, 1087977913015952#u64, 0#u64 ]

/-- [moulin_mpc::engine::long::lattice::encrypt]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.encrypt_loop.body
  (sample : ring.residues.Residues) (first : ring.prime.Prime)
  (iter : core.ops.range.Range Std.Usize)
  (phase : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done phase)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) phase
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) phase
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v1 i
    let i3 ← ring.prime.Prime.of first i2
    let s ← ring.residues.Residues.row sample 0#usize
    let i4 ← Slice.index_usize s i
    let i5 ← ring.prime.Prime.add first i3 i4
    let i6 ← ring.prime.Prime.centre first i5
    let i7 ← lift (core.num.I64.wrapping_sub i1 i6)
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) phase
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v2 i
    let v3 := index_mut_back i7
    let phase1 := deref_mut_back v3
    ok (cont (iter1, phase1))

/-- [moulin_mpc::engine::long::lattice::encrypt]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.encrypt_loop
  (iter : core.ops.range.Range Std.Usize) (sample : ring.residues.Residues)
  (phase : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (first : ring.prime.Prime) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, phase1) => engine.long.lattice.encrypt_loop.body sample first
      iter1 phase1)
    (iter, phase)

/-- [moulin_mpc::engine::long::lattice::encrypt]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.encrypt
  (crs1 : crs.Crs) (draws : engine.sample.Draws) (sk : ring.residues.Factor)
  (k : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × (alloc.vec.Vec
    Std.U8))
  := do
  let r ← crs.Crs.impl.a crs1 k
  let sample ← ring.residues.Residues.times r sk
  let c ← engine.params.NOISE
  let phase ← engine.sample.narrow draws (Rust.toStr "nz") k c ring.N
  let a ← ring.prime.PRIMES
  let first ← Array.index_usize a 0#usize
  let phase1 ←
    engine.long.lattice.encrypt_loop { start := 0#usize, «end» := ring.N }
      sample phase first
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) phase1
  let s := alloc.vec.Vec.deref v
  let sample1 ← ring.residues.Residues.add_integers sample s
  let rest ←
    ring.residues.Residues.slice sample1 ring.prime.Modulus.Rest 0#usize ring.N
  let rest1 ← ring.residues.Residues.scale rest engine.long.lattice.OVER_FIRST
  let v1 ← ring.residues.Residues.write rest1
  ok (phase1, v1)

/-- [moulin_mpc::engine::long::lattice::less]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.less_loop.body
  (y : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← Slice.index_usize y i
    let i3 ← lift (core.num.I64.wrapping_sub i1 i2)
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 i
    let v2 := index_mut_back i3
    let x1 := deref_mut_back v2
    ok (cont (iter1, x1))

/-- [moulin_mpc::engine::long::lattice::less]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.less_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (y : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, x1) => engine.long.lattice.less_loop.body y iter1 x1)
    (iter, x)

/-- [moulin_mpc::engine::long::lattice::less]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.less
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (y : Slice Std.I64) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x
  let i := alloc.vec.Vec.len v
  engine.long.lattice.less_loop { start := 0#usize, «end» := i } x y

/-- [moulin_mpc::engine::long::lattice::plus_interval]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.plus_interval_loop.body
  (iv : Slice ring.int192.I192) (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) x
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← Slice.index_usize iv i
    let i3 ← ring.int192.I192.low_i64 i2
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) x
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 i
    let v2 := index_mut_back i4
    let x1 := deref_mut_back v2
    ok (cont (iter1, x1))

/-- [moulin_mpc::engine::long::lattice::plus_interval]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.plus_interval_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iv : Slice ring.int192.I192) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  loop
    (fun (iter1, x1) => engine.long.lattice.plus_interval_loop.body iv iter1
      x1)
    (iter, x)

/-- [moulin_mpc::engine::long::lattice::plus_interval]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.plus_interval
  (x : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iv : Slice ring.int192.I192) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  := do
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) x
  let i := alloc.vec.Vec.len v
  engine.long.lattice.plus_interval_loop { start := 0#usize, «end» := i } x iv

/-- [moulin_mpc::engine::long::lattice::claims_of]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.claims_of_loop.body
  (links : Slice ring.residues.Residues) (openings : ring.residues.Residues)
  (cm : ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (claims : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done claims)
  | some c =>
    let m ← engine.params.claim_modulus c
    let i ← engine.params.YM
    let i1 ← i + c
    let i2 ← ring.BASE * i1
    let claim ← ring.residues.Residues.slice cm m i2 ring.BASE
    let i3 ← engine.params.LINKS
    let claim1 ←
      if c < i3
      then
        do
        let i4 ← c / engine.params.LINKS_EACH
        let r ← Slice.index_usize links i4
        let i5 ← c % engine.params.LINKS_EACH
        let i6 ← ring.BASE * i5
        let r1 ← ring.residues.Residues.slice r claim.modulus i6 ring.BASE
        ring.residues.Residues.add claim r1
      else
        do
        let i4 ← engine.params.LINKS
        let i5 ← c - i4
        let i6 ← ring.BASE * i5
        let r ←
          ring.residues.Residues.slice openings claim.modulus i6 ring.BASE
        ring.residues.Residues.add claim r
    let claims1 ← alloc.vec.Vec.push claims claim1
    ok (cont (iter1, claims1))

/-- [moulin_mpc::engine::long::lattice::claims_of]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.claims_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (links : Slice ring.residues.Residues) (openings : ring.residues.Residues)
  (cm : ring.residues.Residues) (claims : alloc.vec.Vec ring.residues.Residues)
  :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, claims1) => engine.long.lattice.claims_of_loop.body links
      openings cm iter1 claims1)
    (iter, claims)

/-- [moulin_mpc::engine::long::lattice::claims_of]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.claims_of
  (links : Slice ring.residues.Residues) (openings : ring.residues.Residues)
  (cm : ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  let i ← engine.params.CLAIMS
  engine.long.lattice.claims_of_loop { start := 0#usize, «end» := i } links
    openings cm (alloc.vec.Vec.new ring.residues.Residues)

/-- [moulin_mpc::engine::long::lattice::pass_integers]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.pass_integers_loop.body
  (i : Std.Usize) (values : Slice Std.I64)
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Pass) engine.long.project.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some span =>
    let pass1 ← engine.long.project.Pass.next_span pass
    let a ← engine.long.project.SPANS
    let i1 ← Array.index_usize a i
    let i2 ← i1 * span
    let pass2 ← engine.long.project.Pass.add_integers pass1 0#usize values i2
    ok (cont (iter1, pass2))

/-- [moulin_mpc::engine::long::lattice::pass_integers]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.pass_integers_loop
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass)
  (i : Std.Usize) (values : Slice Std.I64) :
  Result engine.long.project.Pass
  := do
  loop
    (fun (iter1, pass1) => engine.long.lattice.pass_integers_loop.body i values
      iter1 pass1)
    (iter, pass)

/-- [moulin_mpc::engine::long::lattice::pass_integers]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.pass_integers
  (pass : engine.long.project.Pass) (i : Std.Usize) (values : Slice Std.I64) :
  Result engine.long.project.Pass
  := do
  let i1 := Slice.len values
  let a ← engine.long.project.SPANS
  let i2 ← Array.index_usize a i
  let i3 ← i1 / i2
  engine.long.lattice.pass_integers_loop { start := 0#usize, «end» := i3 } pass
    i values

/-- [moulin_mpc::engine::long::lattice::pass_residues]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.pass_residues_loop.body
  (i : Std.Usize) (m : ring.prime.Modulus) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Pass) engine.long.project.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some span =>
    let pass1 ← engine.long.project.Pass.next_span pass
    let a ← engine.long.project.SPANS
    let i2 ← Array.index_usize a i
    let i3 ← i2 * span
    let pass2 ←
      engine.long.project.Pass.add pass1 0#usize
        { modulus := m, len := i1, rows := s } i3
    ok (cont (iter1, pass2))

/-- [moulin_mpc::engine::long::lattice::pass_residues]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.pass_residues_loop
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass)
  (i : Std.Usize) (m : ring.prime.Modulus) (i1 : Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.U64)) :
  Result engine.long.project.Pass
  := do
  loop
    (fun (iter1, pass1) => engine.long.lattice.pass_residues_loop.body i m i1 s
      iter1 pass1)
    (iter, pass)

/-- [moulin_mpc::engine::long::lattice::pass_residues]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.pass_residues
  (pass : engine.long.project.Pass) (i : Std.Usize)
  (values : ring.residues.Residues) :
  Result engine.long.project.Pass
  := do
  let a ← engine.long.project.SPANS
  let i1 ← Array.index_usize a i
  let i2 ← values.len / i1
  engine.long.lattice.pass_residues_loop { start := 0#usize, «end» := i2 } pass
    i values.modulus values.len values.rows

/-- [moulin_mpc::engine::long::lattice::pass_both]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.pass_both_loop.body
  (i : Std.Usize) (own : Slice Std.I64) (masked : ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Pass) engine.long.project.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some span =>
    let pass1 ← engine.long.project.Pass.next_span pass
    let a ← engine.long.project.SPANS
    let i1 ← Array.index_usize a i
    let i2 ← i1 * span
    let pass2 ← engine.long.project.Pass.add_integers pass1 0#usize own i2
    let a1 ← engine.long.project.SPANS
    let i3 ← Array.index_usize a1 i
    let i4 ← i3 * span
    let pass3 ← engine.long.project.Pass.add pass2 1#usize masked i4
    ok (cont (iter1, pass3))

/-- [moulin_mpc::engine::long::lattice::pass_both]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.pass_both_loop
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass)
  (i : Std.Usize) (own : Slice Std.I64) (masked : ring.residues.Residues) :
  Result engine.long.project.Pass
  := do
  loop
    (fun (iter1, pass1) => engine.long.lattice.pass_both_loop.body i own masked
      iter1 pass1)
    (iter, pass)

/-- [moulin_mpc::engine::long::lattice::pass_both]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.pass_both
  (pass : engine.long.project.Pass) (i : Std.Usize) (own : Slice Std.I64)
  (masked : ring.residues.Residues) :
  Result engine.long.project.Pass
  := do
  let i1 := Slice.len own
  let a ← engine.long.project.SPANS
  let i2 ← Array.index_usize a i
  let i3 ← i1 / i2
  engine.long.lattice.pass_both_loop { start := 0#usize, «end» := i3 } pass i
    own masked

/-- [moulin_mpc::engine::long::lattice::response]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.response_loop.body
  (mask : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (z : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (outside : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Std.U64)
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, outside))
  | some i =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) z
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i2 ← Slice.index_usize mask i
    let i3 ← lift (core.num.I64.wrapping_add i1 i2)
    let (v1, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64)
        v1 i
    let v2 := index_mut_back i3
    let z1 := deref_mut_back v2
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) z1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v3 i
    let i5 ← ring.int192.I192.from_i64 i4
    let i6 ← engine.params.RESPONSE_BOUND
    let i7 ← ring.int192.I192.above i5 i6
    let outside1 ← lift (outside ||| i7)
    ok (cont (iter1, z1, outside1))

/-- [moulin_mpc::engine::long::lattice::response]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.response_loop
  (iter : core.ops.range.Range Std.Usize) (mask : Slice Std.I64)
  (z : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (outside : Std.U64) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Std.U64)
  := do
  loop
    (fun (iter1, z1, outside1) => engine.long.lattice.response_loop.body mask
      iter1 z1 outside1)
    (iter, z, outside)

/-- [moulin_mpc::engine::long::lattice::response]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.response
  (ch : engine.relations.Challenge) (secret : Slice Std.I64)
  (mask : Slice Std.I64) (degree : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Std.U64)
  := do
  let z ← engine.relations.Challenge.times ch secret degree
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) z
  let i := alloc.vec.Vec.len v
  engine.long.lattice.response_loop { start := 0#usize, «end» := i } mask z
    0#u64

/-- [moulin_mpc::engine::long::lattice::leaves]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.leaves_loop.body
  (iv : Slice ring.int192.I192)
  (shift : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (iter : core.ops.range.Range Std.Usize) (outside : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let i1 ← Slice.index_usize iv i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) shift
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.I64) v i
    let i3 ← ring.int192.I192.from_i64 i2
    let i4 ← ring.int192.I192.sub i1 i3
    let i5 ← engine.params.KEY_INTERVAL
    let i6 ← engine.sample.Interval.outside i5 i4
    let outside1 ← lift (outside ||| i6)
    ok (cont (iter1, outside1))

/-- [moulin_mpc::engine::long::lattice::leaves]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (iv : Slice ring.int192.I192)
  (shift : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (outside : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, outside1) => engine.long.lattice.leaves_loop.body iv shift
      iter1 outside1)
    (iter, outside)

/-- [moulin_mpc::engine::long::lattice::leaves]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.leaves
  (ch : engine.relations.Challenge) (iv : Slice ring.int192.I192)
  (v : Slice Std.I64) :
  Result Std.U64
  := do
  let shift ← engine.relations.Challenge.times ch v ring.N
  engine.long.lattice.leaves_loop { start := 0#usize, «end» := ring.N } iv
    shift 0#u64

/-- [moulin_mpc::engine::long::lattice::write_response]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.write_response_loop.body
  (z : Slice Std.I64) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let i1 ← Slice.index_usize z i
    let i2 ← engine.long.lattice.MASK_BITS
    let i3 ← 1#i64 <<< i2
    let i4 ← lift (core.num.I64.wrapping_add i1 i3)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        values i
    let i5 ← lift (IScalar.hcast .U64 i4)
    let values1 := index_mut_back i5
    ok (cont (iter1, values1))

/-- [moulin_mpc::engine::long::lattice::write_response]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.write_response_loop
  (iter : core.ops.range.Range Std.Usize) (z : Slice Std.I64)
  (values : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, values1) => engine.long.lattice.write_response_loop.body z
      iter1 values1)
    (iter, values)

/-- [moulin_mpc::engine::long::lattice::write_response]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.write_response
  (z : Slice Std.I64) : Result (alloc.vec.Vec Std.U8) := do
  let i := Slice.len z
  let values ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len z
  let values1 ←
    engine.long.lattice.write_response_loop { start := 0#usize, «end» := i1 } z
      values
  let s := alloc.vec.Vec.deref values1
  ct.open_slice core.marker.CopyU64 s
  let i2 := Slice.len z
  let v ← moulin_core.pack.Vector.integers i2 engine.params.RESPONSE_BITS
  let s1 := alloc.vec.Vec.deref values1
  moulin_core.pack.Vector.write_words v (alloc.vec.Vec.new Std.U8) s1

/-- [moulin_mpc::engine::long::lattice::read_response]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.read_response_loop.body
  (parties1 : Std.Usize) (words : alloc.vec.Vec Std.U64)
  (bound : ring.int192.I192) (iter : core.ops.range.Range Std.Usize)
  (z : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Bool)
    ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, holds))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) words
        i
    let i2 ← lift (UScalar.hcast .I64 i1)
    let i3 ← lift (UScalar.hcast .I64 parties1)
    let i4 ← engine.long.lattice.MASK_BITS
    let i5 ← i3 <<< i4
    let value ← i2 - i5
    let (v, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) z
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.I64) v
        i
    let i6 ← ring.int192.I192.from_i64 value
    let i7 ← ring.int192.I192.above i6 bound
    let v1 := index_mut_back value
    let z1 := deref_mut_back v1
    ok (cont (iter1, z1, holds && (i7 = 0#u64)))

/-- [moulin_mpc::engine::long::lattice::read_response]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.read_response_loop
  (iter : core.ops.range.Range Std.Usize) (parties1 : Std.Usize)
  (words : alloc.vec.Vec Std.U64) (bound : ring.int192.I192)
  (z : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (holds : Bool) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Bool)
  := do
  loop
    (fun (iter1, z1, holds1) => engine.long.lattice.read_response_loop.body
      parties1 words bound iter1 z1 holds1)
    (iter, z, holds)

/-- [moulin_mpc::engine::long::lattice::read_response]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.read_response
  (form : moulin_core.pack.Vector) (bytes : Slice Std.U8)
  (parties1 : Std.Usize) :
  Result ((moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) × Bool)
  := do
  let words ← moulin_core.pack.Vector.read_words form bytes
  let i ← lift (UScalar.cast .U64 parties1)
  let i1 ← engine.params.RESPONSE_BOUND
  let bound ← ring.int192.I192.mul_u64 i1 i
  let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 form.count
  let z ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v
  engine.long.lattice.read_response_loop
    { start := 0#usize, «end» := form.count } parties1 words bound z true

/-- [moulin_mpc::engine::long::lattice::relation]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.relation
  (first : ring.residues.Residues) (beyond : ring.residues.Residues)
  (gap : ring.int192.I192) (bound : ring.int192.I192)
  (error1 : ring.int192.I192) :
  Result ((alloc.vec.Vec Std.I64) × Bool)
  := do
  let sum ← ring.residues.Residues.Insts.CoreCloneClone.clone first
  let sum1 ← ring.residues.Residues.add sum beyond
  engine.relations.split sum1 gap bound error1

/-- [moulin_mpc::engine::long::lattice::key_bound]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.key_bound
  (parties1 : Std.Usize) : Result ring.int192.I192 := do
  let i ← lift (UScalar.cast .U64 parties1)
  let i1 ← engine.params.KEY_STEP_BOUND
  ring.int192.I192.mul_u64 i1 i

/-- [moulin_mpc::engine::long::lattice::summed]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.summed
  (modulus : ring.prime.Modulus) (count : Std.Usize) : Result wire.Field := do
  let v ← ring.prime.Modulus.vectors modulus count
  let s := alloc.vec.Vec.deref v
  wire.Field.new wire.Route.Summed s

/-- [moulin_mpc::engine::long::lattice::push_claims]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.push_claims_loop.body
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wire.Field)) (alloc.vec.Vec wire.Field))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fields)
  | some c =>
    let m ← engine.params.claim_modulus c
    let f ← engine.long.lattice.summed m ring.BASE
    let fields1 ← alloc.vec.Vec.push fields f
    ok (cont (iter1, fields1))

/-- [moulin_mpc::engine::long::lattice::push_claims]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.push_claims_loop
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (alloc.vec.Vec wire.Field)
  := do
  loop
    (fun (iter1, fields1) => engine.long.lattice.push_claims_loop.body iter1
      fields1)
    (iter, fields)

/-- [moulin_mpc::engine::long::lattice::push_claims]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.push_claims
  (fields : alloc.vec.Vec wire.Field) : Result (alloc.vec.Vec wire.Field) := do
  let i ← engine.params.CLAIMS
  engine.long.lattice.push_claims_loop { start := 0#usize, «end» := i } fields

/-- [moulin_mpc::engine::long::lattice::read_claims]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.read_claims_loop.body
  (landed : channel.Landed) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (claims : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done claims)
  | some c =>
    let m ← engine.params.claim_modulus c
    let i ← «at» + c
    let s ← channel.Landed.impl.common landed i
    let r ← ring.residues.Residues.read m ring.BASE s
    let claims1 ← alloc.vec.Vec.push claims r
    ok (cont (iter1, claims1))

/-- [moulin_mpc::engine::long::lattice::read_claims]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.read_claims_loop
  (iter : core.ops.range.Range Std.Usize) (landed : channel.Landed)
  («at» : Std.Usize) (claims : alloc.vec.Vec ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, claims1) => engine.long.lattice.read_claims_loop.body landed
      «at» iter1 claims1)
    (iter, claims)

/-- [moulin_mpc::engine::long::lattice::read_claims]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.read_claims
  (landed : channel.Landed) («at» : Std.Usize) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  let i ← engine.params.CLAIMS
  engine.long.lattice.read_claims_loop { start := 0#usize, «end» := i } landed
    «at» (alloc.vec.Vec.new ring.residues.Residues)

/-- [moulin_mpc::engine::long::lattice::read_listed]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.read_listed_loop.body
  (landed : channel.Landed) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (listed : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done listed)
  | some place =>
    let a ← engine.long.lattice.LENGTHS
    let i ← Array.index_usize a 0#usize
    let s ← channel.Landed.entry landed «at» place
    let r ← ring.residues.Residues.read ring.prime.Modulus.Q3 i s
    let listed1 ← alloc.vec.Vec.push listed r
    ok (cont (iter1, listed1))

/-- [moulin_mpc::engine::long::lattice::read_listed]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.read_listed_loop
  (iter : core.ops.range.Range Std.Usize) (landed : channel.Landed)
  («at» : Std.Usize) (listed : alloc.vec.Vec ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, listed1) => engine.long.lattice.read_listed_loop.body landed
      «at» iter1 listed1)
    (iter, listed)

/-- [moulin_mpc::engine::long::lattice::read_listed]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.read_listed
  (landed : channel.Landed) («at» : Std.Usize) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  let i ← channel.Landed.senders landed «at»
  engine.long.lattice.read_listed_loop { start := 0#usize, «end» := i } landed
    «at» (alloc.vec.Vec.new ring.residues.Residues)

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::projections]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.projections
  (self : engine.long.lattice.Lattice) (toss1 : toss.Coin) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  let out ←
    moulin_core.secret.Secret.Insts.CoreCloneClone.clone
      (core.clone.CloneallocvecVec core.clone.CloneI128)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) self.ym
  let projector ← engine.long.project.Projector.new toss1 0#usize
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.phases
  let s := alloc.vec.Vec.deref v
  let projector1 ← engine.long.project.Projector.add projector s
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) out
  let (s1, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
      Std.I128) v1 { «end» := engine.params.ROWS }
  let s2 ← engine.long.project.Projector.finish projector1 s1
  let projector2 ← engine.long.project.Projector.new toss1 1#usize
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.own.sk
  let s3 := alloc.vec.Vec.deref v2
  let projector3 ← engine.long.project.Projector.add projector2 s3
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.own.uk
  let s4 := alloc.vec.Vec.deref v3
  let projector4 ← engine.long.project.Projector.add projector3 s4
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.e0
  let s5 := alloc.vec.Vec.deref v4
  let projector5 ← engine.long.project.Projector.add projector4 s5
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.e1
  let s6 := alloc.vec.Vec.deref v5
  let projector6 ← engine.long.project.Projector.add projector5 s6
  let v6 := index_mut_back s2
  let out1 := deref_mut_back v6
  let (v7, deref_mut_back1) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) out1
  let i ← 2#usize * engine.params.ROWS
  let (s7, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
      Std.I128) v7 { start := engine.params.ROWS, «end» := i }
  let s8 ← engine.long.project.Projector.finish projector6 s7
  let projector7 ← engine.long.project.Projector.new toss1 2#usize
  let a ← engine.long.lattice.LENGTHS
  let i1 ← Array.index_usize a 0#usize
  let i2 ← 2#usize * i1
  let i3 ← i2 * self.setting.place
  let projector8 ← engine.long.project.Projector.skip projector7 i3
  let s9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) self.own.rk
      self.setting.place
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s9
  let s10 := alloc.vec.Vec.deref v8
  let projector9 ← engine.long.project.Projector.add projector8 s10
  let s11 ← Array.index_usize self.errors 0#usize
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s11
  let s12 := alloc.vec.Vec.deref v9
  let projector10 ← engine.long.project.Projector.add projector9 s12
  let a1 ← engine.long.lattice.LENGTHS
  let i4 ← Array.index_usize a1 0#usize
  let i5 ← 2#usize * i4
  let i6 := alloc.vec.Vec.len self.setting.parties
  let i7 ← i6 - 1#usize
  let i8 ← i7 - self.setting.place
  let i9 ← i5 * i8
  let projector11 ← engine.long.project.Projector.skip projector10 i9
  let s13 ← Array.index_usize self.errors 1#usize
  let v10 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s13
  let s14 := alloc.vec.Vec.deref v10
  let projector12 ← engine.long.project.Projector.add projector11 s14
  let v11 := index_mut_back1 s8
  let out2 := deref_mut_back1 v11
  let (v12, deref_mut_back2) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) out2
  let i10 ← 2#usize * engine.params.ROWS
  let (s15, index_mut_back2) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
      Std.I128) v12 { start := i10 }
  let s16 ← engine.long.project.Projector.finish projector12 s15
  let v13 := index_mut_back2 s16
  ok (deref_mut_back2 v13)

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_own]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_own_loop.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (crs1 : crs.Crs)
  (minus_sk : ring.residues.Factor) (iter : core.ops.range.Range Std.Usize)
  (pass : engine.long.project.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Pass) engine.long.project.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some k =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let i ← ring.N * k
    let i1 ← k + 1#usize
    let i2 ← ring.N * i1
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.I64)
        v { start := i, «end» := i2 }
    let r ← crs.Crs.impl.a crs1 k
    let r1 ← ring.residues.Residues.times r minus_sk
    let pass1 ← engine.long.lattice.pass_both pass 0#usize s1 r1
    ok (cont (iter1, pass1))

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_own]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_own_loop
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (crs1 : crs.Crs)
  (pass : engine.long.project.Pass) (minus_sk : ring.residues.Factor) :
  Result engine.long.project.Pass
  := do
  loop
    (fun (iter1, pass1) => engine.long.lattice.Lattice.link_own_loop.body s
      crs1 minus_sk iter1 pass1)
    (iter, pass)

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_own]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_own
  (self : engine.long.lattice.Lattice) (crs1 : crs.Crs)
  (links : engine.long.project.Links) (negated : engine.relations.Fields)
  (i : Std.Usize) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  let pass ← engine.long.project.Links.pass links i 2#usize
  let modulus ← Array.index_usize engine.params.LINK_MODULI i
  let i1 ← engine.params.ROWS * i
  let pass1 ← engine.long.project.Pass.add pass 0#usize self.committed i1
  let i2 ← engine.params.ROWS * i
  let pass2 ← engine.long.project.Pass.add pass1 1#usize negated.cm i2
  if i = 0#usize
  then
    let v ← alloc.vec.from_elem core.clone.CloneI64 0#i64 ring.N
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) self.masks.sk
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← engine.long.lattice.less s s1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v2
    let i3 ← engine.long.lattice.MASK_BITS
    let minus_sk ← ring.residues.Factor.new ring.N s3 i3
    let i4 := alloc.vec.Vec.len self.ct
    let pass3 ←
      engine.long.lattice.Lattice.link_own_loop
        { start := 0#usize, «end» := i4 } self.phases crs1 pass2 minus_sk
    engine.long.project.Pass.finish pass3
  else
    let pass3 ←
      if i = 1#usize
      then
        do
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) self.own.sk
        let s := alloc.vec.Vec.deref v
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) self.masks.sk
        let s1 := alloc.vec.Vec.deref v1
        let r ← ring.residues.Residues.of modulus s1
        let pass4 ← engine.long.lattice.pass_both pass2 1#usize s r
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) self.own.uk
        let s2 := alloc.vec.Vec.deref v2
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) self.masks.uk
        let s3 := alloc.vec.Vec.deref v3
        let r1 ← ring.residues.Residues.of modulus s3
        let pass5 ← engine.long.lattice.pass_both pass4 1#usize s2 r1
        let v4 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) self.e0
        let s4 := alloc.vec.Vec.deref v4
        let pass6 ← engine.long.lattice.pass_both pass5 1#usize s4 negated.ka
        let v5 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) self.e1
        let s5 := alloc.vec.Vec.deref v5
        engine.long.lattice.pass_both pass6 1#usize s5 negated.kb
      else
        do
        let a ← engine.long.lattice.LENGTHS
        let i3 ← Array.index_usize a 0#usize
        let i4 ← 2#usize * i3
        let i5 ← i4 * self.setting.place
        let pass4 ← engine.long.project.Pass.skip pass2 i5
        let s ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) self.own.rk
            self.setting.place
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) s
        let s1 := alloc.vec.Vec.deref v
        let s2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) self.masks.rk
            self.setting.place
        let v1 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) s2
        let s3 := alloc.vec.Vec.deref v1
        let r ← ring.residues.Residues.of modulus s3
        let pass5 ← engine.long.lattice.pass_both pass4 2#usize s1 r
        let s4 ← Array.index_usize self.errors 0#usize
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) s4
        let s5 := alloc.vec.Vec.deref v2
        let r1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            ring.residues.Residues) negated.ua self.setting.place
        let pass6 ← engine.long.lattice.pass_both pass5 2#usize s5 r1
        let a1 ← engine.long.lattice.LENGTHS
        let i6 ← Array.index_usize a1 0#usize
        let i7 ← 2#usize * i6
        let i8 := alloc.vec.Vec.len self.setting.parties
        let i9 ← i8 - 1#usize
        let i10 ← i9 - self.setting.place
        let i11 ← i7 * i10
        let pass7 ← engine.long.project.Pass.skip pass6 i11
        let s6 ← Array.index_usize self.errors 1#usize
        let v3 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) s6
        let s7 := alloc.vec.Vec.deref v3
        engine.long.lattice.pass_both pass7 2#usize s7 negated.ub
    engine.long.project.Pass.finish pass3

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_responses]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_responses_loop0.body
  (v : alloc.vec.Vec ring.residues.Residues) (crs1 : crs.Crs)
  (ch : engine.relations.Challenge) (sk : ring.residues.Factor)
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Pass) engine.long.project.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some k =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v k
    let phase ← engine.relations.Challenge.times_residues ch r ring.N
    let r1 ← crs.Crs.impl.a crs1 k
    let r2 ← ring.residues.Residues.times r1 sk
    let phase1 ← ring.residues.Residues.sub phase r2
    let pass1 ← engine.long.lattice.pass_residues pass 0#usize phase1
    ok (cont (iter1, pass1))

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_responses]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_responses_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) (crs1 : crs.Crs)
  (ch : engine.relations.Challenge) (pass : engine.long.project.Pass)
  (sk : ring.residues.Factor) :
  Result engine.long.project.Pass
  := do
  loop
    (fun (iter1, pass1) =>
      engine.long.lattice.Lattice.link_responses_loop0.body v crs1 ch sk iter1
      pass1)
    (iter, pass)

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_responses]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_responses_loop1.body
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (v1 : alloc.vec.Vec ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize) (pass : engine.long.project.Pass) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.long.project.Pass) engine.long.project.Pass)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pass)
  | some place =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) v place
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v2
    let pass1 ← engine.long.lattice.pass_integers pass 2#usize s1
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v1 place
    let pass2 ← engine.long.lattice.pass_residues pass1 2#usize r
    ok (cont (iter1, pass2))

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_responses]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_responses_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (v1 : alloc.vec.Vec ring.residues.Residues) (pass : engine.long.project.Pass)
  :
  Result engine.long.project.Pass
  := do
  loop
    (fun (iter1, pass1) =>
      engine.long.lattice.Lattice.link_responses_loop1.body v v1 iter1 pass1)
    (iter, pass)

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::link_responses]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.link_responses
  (self : engine.long.lattice.Lattice) (crs1 : crs.Crs)
  (links : engine.long.project.Links) (ch : engine.relations.Challenge)
  (z : engine.relations.Values) (beyond : engine.relations.Fields)
  (i : Std.Usize) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  let pass ← engine.long.project.Links.pass links i 1#usize
  let i1 ← engine.params.ROWS * i
  let pass1 ← engine.long.project.Pass.add pass 0#usize beyond.cm i1
  if i = 0#usize
  then
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) z.sk
    let s := alloc.vec.Vec.deref v
    let sk ← ring.residues.Factor.new ring.N s z.bits
    let i2 := alloc.vec.Vec.len self.ct
    let pass2 ←
      engine.long.lattice.Lattice.link_responses_loop0
        { start := 0#usize, «end» := i2 } self.ct crs1 ch pass1 sk
    engine.long.project.Pass.finish pass2
  else
    if i = 1#usize
    then
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) z.sk
      let s := alloc.vec.Vec.deref v
      let pass2 ← engine.long.lattice.pass_integers pass1 1#usize s
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) z.uk
      let s1 := alloc.vec.Vec.deref v1
      let pass3 ← engine.long.lattice.pass_integers pass2 1#usize s1
      let pass4 ← engine.long.lattice.pass_residues pass3 1#usize beyond.ka
      let pass5 ← engine.long.lattice.pass_residues pass4 1#usize beyond.kb
      engine.long.project.Pass.finish pass5
    else
      let i2 := alloc.vec.Vec.len z.rk
      let pass2 ←
        engine.long.lattice.Lattice.link_responses_loop1
          { start := 0#usize, «end» := i2 } z.rk beyond.ua pass1
      let pass3 ← engine.long.lattice.pass_residues pass2 2#usize beyond.ub
      engine.long.project.Pass.finish pass3

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::relations]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.relations_loop0.body
  (landed : channel.Landed) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (z : engine.relations.Values)
  (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    engine.relations.Values × Bool) (engine.relations.Values × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (z, holds))
  | some place =>
    let a ← engine.long.lattice.LENGTHS
    let i ← Array.index_usize a 0#usize
    let listed ← moulin_core.pack.Vector.integers i engine.params.RESPONSE_BITS
    let s ← channel.Landed.entry landed «at» place
    let (rk, short) ← engine.long.lattice.read_response listed s 1#usize
    let v ← alloc.vec.Vec.push z.rk rk
    ok (cont (iter1, { z with rk := v }, holds && short))

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::relations]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.relations_loop0
  (iter : core.ops.range.Range Std.Usize) (landed : channel.Landed)
  («at» : Std.Usize) (z : engine.relations.Values) (holds : Bool) :
  Result (engine.relations.Values × Bool)
  := do
  loop
    (fun (iter1, z1, holds1) =>
      engine.long.lattice.Lattice.relations_loop0.body landed «at» iter1 z1
      holds1)
    (iter, z, holds)

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::relations]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.relations_loop1.body
  (v : alloc.vec.Vec ring.residues.Residues) (beyond : engine.relations.Fields)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (Bool ×
    engine.relations.Fields))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (holds, beyond))
  | some place =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v place
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) beyond.ua place
    let i ← engine.params.THETA
    let i1 ← engine.params.RESPONSE_BOUND
    let (_, b) ← engine.long.lattice.relation r r1 i ring.int192.I192.ZERO i1
    ok (cont (iter1, holds && b))

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::relations]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.relations_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) (holds : Bool)
  (beyond : engine.relations.Fields) :
  Result (Bool × engine.relations.Fields)
  := do
  loop
    (fun (iter1, holds1) => engine.long.lattice.Lattice.relations_loop1.body v
      beyond iter1 holds1)
    (iter, holds)

/-- [moulin_mpc::engine::long::lattice::{moulin_mpc::engine::long::lattice::Lattice}::relations]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.relations
  (self : engine.long.lattice.Lattice) (crs1 : crs.Crs)
  (ch : engine.relations.Challenge) (landed : channel.Landed)
  («at» : Std.Usize) :
  Result (core.result.Result (engine.relations.Values ×
    engine.relations.Fields) error.Abort)
  := do
  let parties1 := alloc.vec.Vec.len self.setting.parties
  let i ← «at» + 1#usize
  let v ← channel.Landed.forms landed i
  let form ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.pack.Vector) v 0#usize
  let z ← engine.relations.Values.Insts.CoreDefaultDefault.default
  let i1 ← «at» + 1#usize
  let s ← channel.Landed.impl.common landed i1
  let (ck, holds) ← engine.long.lattice.read_response form s parties1
  let (z1, holds1) ←
    engine.long.lattice.Lattice.relations_loop0
      { start := 0#usize, «end» := parties1 } landed «at» z holds
  let r ← error.check error.Abort.Response holds1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 ← form.bits - 1#u32
    let beyond ← engine.relations.Fields.times self.sums ch
    let i3 ← lift (UScalar.cast .U64 parties1)
    let i4 ← engine.params.RESPONSE_BOUND
    let bound ← ring.int192.I192.mul_u64 i4 i3
    let beyond1 ←
      engine.relations.Fields.sub_open_terms beyond self.setting crs1
        { z1 with ck, bits := i2 }
    let (holds2, beyond2) ←
      engine.long.lattice.Lattice.relations_loop1
        { start := 0#usize, «end» := parties1 } self.moves holds1 beyond1
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) self.moves parties1
    let i5 ← engine.params.THETA
    let (pack, ub) ← engine.long.lattice.relation r1 beyond2.ub i5 bound bound
    let i6 ← parties1 + 1#usize
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) self.moves i6
    let i7 ← engine.params.THETA
    let (_, ca) ←
      engine.long.lattice.relation r2 beyond2.ca i7 ring.int192.I192.ZERO bound
    let i8 ← parties1 + 2#usize
    let r3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) self.moves i8
    let i9 ← engine.params.THETA
    let (cn, cb) ← engine.long.lattice.relation r3 beyond2.cb i9 bound bound
    let cb1 : Bool ←
      if holds2
      then if ub
           then if ca
                then ok cb
                else ok false
           else ok false
      else ok false
    let r4 ← error.check error.Abort.Response cb1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 := alloc.vec.Vec.deref pack
      let p ← engine.relations.unpack s1
      let s2 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) cn
      let (s3, s4) := p
      let ko ← engine.relations.Challenge.times_residues ch self.ko ring.N
      let i10 ← lift (UScalar.cast .U64 parties1)
      let i11 ← engine.params.KEY_RESPONSE_BOUND
      let key ← ring.int192.I192.mul_u64 i11 i10
      let r5 ←
        engine.relations.key_terms self.sums.ka self.sums.kb
          { z1 with sk := s3, uk := s4, ck, cn := s2, bits := i2 }
      let ko1 ← ring.residues.Residues.sub ko r5
      let i12 ← parties1 + 3#usize
      let r6 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ring.residues.Residues) self.moves i12
      let i13 ← engine.params.UPSILON
      let (lk, holds3) ← engine.long.lattice.relation r6 ko1 i13 key key
      let r7 ← error.check error.Abort.Response holds3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r7
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s5 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            I64.Insts.ZeroizeDefaultIsZeroes) lk
        let beyond3 ←
          engine.relations.Fields.sub_gap_terms beyond2 crs1
            { z1 with sk := s3, uk := s4, ck, cn := s2, lk := s5, bits := i2 }
        ok (core.result.Result.Ok
          ({ z1 with sk := s3, uk := s4, ck, cn := s2, lk := s5, bits := i2 },
          beyond3))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (engine.relations.Values × engine.relations.Fields)
          (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (engine.relations.Values × engine.relations.Fields)
        (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (engine.relations.Values × engine.relations.Fields)
      (core.convert.FromSame error.Abort) residual

/-- Trait implementation: [moulin_mpc::engine::long::{impl moulin_mpc::engine::sealed::Sealed for moulin_mpc::engine::long::lattice::Lattice}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineSealedSealed :
  engine.sealed.Sealed engine.long.lattice.Lattice := {
}

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::check]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop0.body
  (s : engine.Setting) (v : engine.relations.Values)
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (r : ring.residues.Residues)
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (v1 : engine.relations.Values)
  (a1 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (f : engine.relations.Fields) (v2 : alloc.vec.Vec ring.residues.Residues)
  (r1 : ring.residues.Residues) (v3 : alloc.vec.Vec Std.I64)
  (o : Option toss.Coin) (o1 : Option engine.long.project.Links)
  (o2 : Option engine.long.openings.Openings)
  (o3 : Option engine.relations.Challenge)
  (v4 : alloc.vec.Vec ring.residues.Residues)
  (v5 : alloc.vec.Vec ring.residues.Residues)
  (v6 : alloc.vec.Vec ring.residues.Residues) (crs1 : crs.Crs)
  (links : engine.long.project.Links) (ch : engine.relations.Challenge)
  (z : engine.relations.Values) (beyond : engine.relations.Fields)
  (iter : core.ops.range.Range Std.Usize)
  (linked : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o4, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o4 with
  | none => ok (done linked)
  | some i =>
    let v7 ←
      engine.long.lattice.Lattice.link_responses
        {
          setting := s,
          own := v,
          errors := a,
          e0 := s1,
          e1 := s2,
          phases := s3,
          ym := s4,
          committed := r,
          iv := s5,
          os := s6,
          on := s7,
          iv_lk := s8,
          iv_fk := s9,
          masks := v1,
          error_masks := a1,
          sums := f,
          ct := v2,
          ko := r1,
          ms := v3,
          toss := o,
          links := o1,
          openings := o2,
          challenge := o3,
          claims := v4,
          moves := v5,
          claim_moves := v6
        } crs1 links ch z beyond i
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v7 0#usize
    let r3 ← ring.residues.Residues.Insts.CoreCloneClone.clone r2
    let linked1 ← alloc.vec.Vec.push linked r3
    ok (cont (iter1, linked1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::check]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop0
  (iter : core.ops.range.Range Std.Usize) (s : engine.Setting)
  (v : engine.relations.Values)
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (r : ring.residues.Residues)
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (v1 : engine.relations.Values)
  (a1 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (f : engine.relations.Fields) (v2 : alloc.vec.Vec ring.residues.Residues)
  (r1 : ring.residues.Residues) (v3 : alloc.vec.Vec Std.I64)
  (o : Option toss.Coin) (o1 : Option engine.long.project.Links)
  (o2 : Option engine.long.openings.Openings)
  (o3 : Option engine.relations.Challenge)
  (v4 : alloc.vec.Vec ring.residues.Residues)
  (v5 : alloc.vec.Vec ring.residues.Residues)
  (v6 : alloc.vec.Vec ring.residues.Residues) (crs1 : crs.Crs)
  (links : engine.long.project.Links) (ch : engine.relations.Challenge)
  (z : engine.relations.Values) (beyond : engine.relations.Fields)
  (linked : alloc.vec.Vec ring.residues.Residues) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, linked1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop0.body
      s v a s1 s2 s3 s4 r s5 s6 s7 s8 s9 v1 a1 f v2 r1 v3 o o1 o2 o3 v4 v5 v6
      crs1 links ch z beyond iter1 linked1)
    (iter, linked)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::check]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop1.body
  (v : alloc.vec.Vec ring.residues.Residues)
  (v1 : alloc.vec.Vec ring.residues.Residues) (ch : engine.relations.Challenge)
  (maps1 : alloc.vec.Vec ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize) (holds : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done holds)
  | some c =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v c
    let left ← engine.relations.Challenge.times_residues ch r ring.BASE
    let r1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) v1 c
    let left1 ← ring.residues.Residues.add left r1
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) maps1 c
    let b ← ring.residues.Residues.same left1 r2
    ok (cont (iter1, holds && b))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::check]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues)
  (v1 : alloc.vec.Vec ring.residues.Residues) (ch : engine.relations.Challenge)
  (holds : Bool) (maps1 : alloc.vec.Vec ring.residues.Residues) :
  Result Bool
  := do
  loop
    (fun (iter1, holds1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop1.body
      v v1 ch maps1 iter1 holds1)
    (iter, holds)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::check]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check
  (self : engine.long.lattice.Lattice) (crs1 : crs.Crs)
  (landed : channel.Landed) («at» : Std.Usize) :
  Result (core.result.Result Unit error.Abort)
  := do
  let (o, o1) := core.option.Option.take self.links
  let r ← error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o2, o3) := core.option.Option.take self.openings
    let r1 ← error.due o2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (o4, o5) := core.option.Option.take self.challenge
      let r2 ← error.due o4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ←
          engine.long.lattice.Lattice.relations
            { self with links := o1, openings := o3, challenge := o5 } crs1
            val2 landed «at»
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let (z, beyond) := val3
          let linked ←
            engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop0
              { start := 0#usize, «end» := 3#usize } self.setting self.own
              self.errors self.e0 self.e1 self.phases self.ym self.committed
              self.iv self.os self.on self.iv_lk self.iv_fk self.masks
              self.error_masks self.sums self.ct self.ko self.ms self.toss o1
              o3 o5 self.claims self.moves self.claim_moves crs1 val val2 z
              beyond (alloc.vec.Vec.new ring.residues.Residues)
          let s := alloc.vec.Vec.deref linked
          let v ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I64.Insts.ZeroizeDefaultIsZeroes) z.lk
          let s1 := alloc.vec.Vec.deref v
          let v1 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              I64.Insts.ZeroizeDefaultIsZeroes) z.sk
          let s2 := alloc.vec.Vec.deref v1
          let r4 ← engine.long.openings.Openings.on val1 s1 s2
          let maps1 ← engine.long.lattice.claims_of s r4 beyond.cm
          let i ← engine.params.CLAIMS
          let holds ←
            engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check_loop1
              { start := 0#usize, «end» := i } self.claims self.claim_moves
              val2 true maps1
          let r5 ← error.check error.Abort.Claim holds
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s3 := alloc.vec.Vec.deref self.claims
            let r6 ← engine.long.project.Links.test val s3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i1 ← engine.params.LINKS
              let s4 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice
                  ring.residues.Residues) self.claims { start := i1 }
              let i2 := alloc.vec.Vec.len self.setting.parties
              engine.long.openings.Openings.test val1 s4 i2
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame error.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame error.Abort) residual

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::respond]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop0.body
  (landed : channel.Landed) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let a ← engine.long.lattice.LENGTHS
    let i1 ← Array.index_usize a i
    let i2 ← engine.params.CLAIMS
    let i3 ← «at» + i2
    let i4 ← i3 + i
    let s ← channel.Landed.impl.common landed i4
    let r ← ring.residues.Residues.read ring.prime.Modulus.Q3 i1 s
    let v1 ← alloc.vec.Vec.push v r
    ok (cont (iter1, v1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::respond]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) (landed : channel.Landed)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, v1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop0.body
      landed «at» iter1 v1)
    (iter, v)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::respond]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop1.body
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (a1 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (ch : engine.relations.Challenge) (iter : core.ops.range.Range Std.Usize)
  (outside : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done outside)
  | some i =>
    let s ← Array.index_usize a i
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let s2 ← Array.index_usize a1 i
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v1
    let i1 ← Array.index_usize engine.long.lattice.DEGREES i
    let (_, i2) ← engine.long.lattice.response ch s1 s3 i1
    let outside1 ← lift (outside ||| i2)
    ok (cont (iter1, outside1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::respond]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop1
  (iter : core.ops.range.Range Std.Usize)
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (a1 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (ch : engine.relations.Challenge) (outside : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, outside1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop1.body
      a a1 ch iter1 outside1)
    (iter, outside)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::respond]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond
  (self : engine.long.lattice.Lattice) (landed : channel.Landed)
  («at» : Std.Usize) (toss1 : toss.Coin) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × engine.long.lattice.Lattice)
  := do
  let ch ← engine.relations.Challenge.new toss1
  let v ← engine.long.lattice.read_claims landed «at»
  let i ← engine.params.CLAIMS
  let i1 ← «at» + i
  let v1 ← engine.long.lattice.read_listed landed i1
  let v2 ←
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop0
      { start := 1#usize, «end» := 4#usize } v1 landed «at»
  let i2 ← engine.params.CLAIMS
  let i3 ← «at» + i2
  let i4 ← i3 + 4#usize
  let v3 ← channel.Landed.forms landed i4
  let v4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.pack.Vector) v3 0#usize
  let i5 ← engine.params.CLAIMS
  let i6 ← «at» + i5
  let i7 ← i6 + 4#usize
  let s ← channel.Landed.impl.common landed i7
  let r ← engine.relations.uncut engine.params.KEY_MASK_CUT v4 s
  let v5 ← alloc.vec.Vec.push v2 r
  let i8 ← engine.params.CLAIMS
  let i9 ← «at» + i8
  let i10 ← i9 + 5#usize
  let v6 ← engine.long.lattice.read_claims landed i10
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) self.own.rk
      self.setting.place
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s1
  let s2 := alloc.vec.Vec.deref v7
  let s3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      (moulin_core.secret.Secret (alloc.vec.Vec Std.I64))) self.masks.rk
      self.setting.place
  let v8 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s3
  let s4 := alloc.vec.Vec.deref v8
  let (rk, rk_outside) ← engine.long.lattice.response ch s2 s4 ring.ESCROW
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.own.ck
  let s5 := alloc.vec.Vec.deref v9
  let v10 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.masks.ck
  let s6 := alloc.vec.Vec.deref v10
  let (ck, ck_outside) ← engine.long.lattice.response ch s5 s6 ring.N
  let v11 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.iv_lk
  let s7 := alloc.vec.Vec.deref v11
  let v12 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.os
  let s8 := alloc.vec.Vec.deref v12
  let i11 ← engine.long.lattice.leaves ch s7 s8
  let v13 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.iv_fk
  let s9 := alloc.vec.Vec.deref v13
  let v14 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.on
  let s10 := alloc.vec.Vec.deref v14
  let i12 ← engine.long.lattice.leaves ch s9 s10
  let outside ← lift (i11 ||| i12)
  let i13 ← lift (rk_outside ||| ck_outside)
  let v15 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.own.cn
  let s11 := alloc.vec.Vec.deref v15
  let v16 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.masks.cn
  let s12 := alloc.vec.Vec.deref v16
  let (_, i14) ← engine.long.lattice.response ch s11 s12 ring.BASE
  let i15 ← lift (i13 ||| i14)
  let outside1 ← lift (outside ||| i15)
  let v17 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.own.sk
  let s13 := alloc.vec.Vec.deref v17
  let v18 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.masks.sk
  let s14 := alloc.vec.Vec.deref v18
  let (_, i16) ← engine.long.lattice.response ch s13 s14 ring.N
  let v19 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.own.uk
  let s15 := alloc.vec.Vec.deref v19
  let v20 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.masks.uk
  let s16 := alloc.vec.Vec.deref v20
  let (_, i17) ← engine.long.lattice.response ch s15 s16 ring.N
  let i18 ← lift (i16 ||| i17)
  let outside2 ← lift (outside1 ||| i18)
  let outside3 ←
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond_loop1
      { start := 0#usize, «end» := 4#usize } self.errors self.error_masks ch
      outside2
  let i19 ← core.hint.black_box outside3
  let i20 ← ct.open core.marker.CopyU64 i19
  let r1 ← error.check error.Abort.OwnResponse (i20 = 0#u64)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v21 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) rk
    let s17 := alloc.vec.Vec.deref v21
    let v22 ← engine.long.lattice.write_response s17
    let v23 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) ck
    let s18 := alloc.vec.Vec.deref v23
    let v24 ← engine.long.lattice.write_response s18
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ v22, v24 ] : Array
        (alloc.vec.Vec Std.U8) 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    ok (core.result.Result.Ok ret,
      {
        self
          with
          challenge := (some ch), claims := v, moves := v5, claim_moves := v6
      })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r2, { self with claims := v, moves := v5, claim_moves := v6 })

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::commit]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop0.body
  (o : Option (Array Std.U8 64#usize)) (l : layout.Layout)
  (v : alloc.vec.Vec Std.U8) (place : Std.Usize) (v1 : engine.relations.Values)
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (r : ring.residues.Residues)
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s10 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s12 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s13 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (i : Std.U32)
  (a1 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (f : engine.relations.Fields) (v3 : alloc.vec.Vec ring.residues.Residues)
  (r1 : ring.residues.Residues) (v4 : alloc.vec.Vec Std.I64)
  (o1 : Option toss.Coin) (o2 : Option engine.long.project.Links)
  (o3 : Option engine.long.openings.Openings)
  (o4 : Option engine.relations.Challenge)
  (v5 : alloc.vec.Vec ring.residues.Residues)
  (v6 : alloc.vec.Vec ring.residues.Residues)
  (v7 : alloc.vec.Vec ring.residues.Residues) (crs1 : crs.Crs)
  (links : engine.long.project.Links) (negated : engine.relations.Fields)
  (iter : core.ops.range.Range Std.Usize)
  (own : alloc.vec.Vec ring.residues.Residues)
  (masked : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues) × (alloc.vec.Vec ring.residues.Residues))
    ((alloc.vec.Vec ring.residues.Residues) × (alloc.vec.Vec
    ring.residues.Residues)))
  := do
  let (o5, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o5 with
  | none => ok (done (own, masked))
  | some i1 =>
    let both ←
      engine.long.lattice.Lattice.link_own
        {
          setting := { seed := o, layout := l, parties := v, place },
          own := v1,
          errors := a,
          e0 := s,
          e1 := s1,
          phases := s2,
          ym := s3,
          committed := r,
          iv := s4,
          os := s5,
          on := s6,
          iv_lk := s7,
          iv_fk := s8,
          masks :=
            {
              sk := s9,
              uk := s10,
              rk := v2,
              ck := s11,
              cn := s12,
              lk := s13,
              bits := i
            },
          error_masks := a1,
          sums := f,
          ct := v3,
          ko := r1,
          ms := v4,
          toss := o1,
          links := o2,
          openings := o3,
          challenge := o4,
          claims := v5,
          moves := v6,
          claim_moves := v7
        } crs1 links negated i1
    let r2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) both 0#usize
    let r3 ← ring.residues.Residues.Insts.CoreCloneClone.clone r2
    let own1 ← alloc.vec.Vec.push own r3
    let r4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) both 1#usize
    let r5 ← ring.residues.Residues.Insts.CoreCloneClone.clone r4
    let masked1 ← alloc.vec.Vec.push masked r5
    ok (cont (iter1, own1, masked1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::commit]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop0
  (iter : core.ops.range.Range Std.Usize) (o : Option (Array Std.U8 64#usize))
  (l : layout.Layout) (v : alloc.vec.Vec Std.U8) (place : Std.Usize)
  (v1 : engine.relations.Values)
  (a : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s1 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s2 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s3 : moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  (r : ring.residues.Residues)
  (s4 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s5 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s6 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s7 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s8 : moulin_core.secret.Secret (alloc.vec.Vec ring.int192.I192))
  (s9 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s10 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (v2 : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)))
  (s11 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s12 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (s13 : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) (i : Std.U32)
  (a1 : Array (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) 4#usize)
  (f : engine.relations.Fields) (v3 : alloc.vec.Vec ring.residues.Residues)
  (r1 : ring.residues.Residues) (v4 : alloc.vec.Vec Std.I64)
  (o1 : Option toss.Coin) (o2 : Option engine.long.project.Links)
  (o3 : Option engine.long.openings.Openings)
  (o4 : Option engine.relations.Challenge)
  (v5 : alloc.vec.Vec ring.residues.Residues)
  (v6 : alloc.vec.Vec ring.residues.Residues)
  (v7 : alloc.vec.Vec ring.residues.Residues) (crs1 : crs.Crs)
  (links : engine.long.project.Links) (negated : engine.relations.Fields)
  (own : alloc.vec.Vec ring.residues.Residues)
  (masked : alloc.vec.Vec ring.residues.Residues) :
  Result ((alloc.vec.Vec ring.residues.Residues) × (alloc.vec.Vec
    ring.residues.Residues))
  := do
  loop
    (fun (iter1, own1, masked1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop0.body
      o l v place v1 a s s1 s2 s3 r s4 s5 s6 s7 s8 s9 s10 v2 s11 s12 s13 i a1 f
      v3 r1 v4 o1 o2 o3 o4 v5 v6 v7 crs1 links negated iter1 own1 masked1)
    (iter, own, masked)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::commit]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop1.body
  (claims : alloc.vec.Vec ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some c =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) claims c
    let v ← ring.residues.Residues.write r
    let data1 ← alloc.vec.Vec.push data v
    ok (cont (iter1, data1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::commit]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop1
  (iter : core.ops.range.Range Std.Usize)
  (claims : alloc.vec.Vec ring.residues.Residues)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, data1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop1.body
      claims iter1 data1)
    (iter, data)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::commit]: loop body 2:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop2.body
  (moves : alloc.vec.Vec ring.residues.Residues)
  (iter : core.ops.range.Range Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some c =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        ring.residues.Residues) moves c
    let v ← ring.residues.Residues.write r
    let data1 ← alloc.vec.Vec.push data v
    ok (cont (iter1, data1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::commit]: loop 2:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop2
  (iter : core.ops.range.Range Std.Usize)
  (moves : alloc.vec.Vec ring.residues.Residues)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, data1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop2.body
      moves iter1 data1)
    (iter, data)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::commit]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit
  (self : engine.long.lattice.Lattice) (crs1 : crs.Crs) (toss1 : toss.Coin)
  (program1 : program.Program) (draws : engine.sample.Draws) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    error.Abort) × engine.long.lattice.Lattice)
  := do
  let (o, o1) := core.option.Option.take self.links
  let r ← error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let val1 ← engine.long.project.Links.weigh val toss1
    let s := alloc.vec.Vec.deref self.ct
    let s1 := alloc.vec.Vec.deref self.ms
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) self.phases
    let s2 := alloc.vec.Vec.deref v
    let (openings, od) ←
      engine.long.openings.Openings.new self.setting crs1 toss1 program1 s s1
        s2
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.iv
    let s3 := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) od
    let s4 := alloc.vec.Vec.deref v2
    let r1 ← engine.long.openings.test_own s3 s4
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (v3, a) ← engine.long.lattice.draw self.setting draws true
      let i ← engine.params.KEY_INTERVAL
      let s5 ← engine.sample.interval draws (Rust.toStr "lk") 1#usize i ring.N
      let i1 ← engine.params.KEY_INTERVAL
      let s6 ← engine.sample.interval draws (Rust.toStr "fk") 1#usize i1 ring.N
      let c ← engine.params.KEY_MASK
      let s7 ← engine.sample.narrow draws (Rust.toStr "lk") 2#usize c ring.N
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s5
      let s8 := alloc.vec.Vec.deref v4
      let s9 ← engine.long.lattice.plus_interval s7 s8
      let c1 ← engine.params.KEY_MASK
      let s10 ← engine.sample.narrow draws (Rust.toStr "fk") 2#usize c1 ring.N
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) s6
      let s11 := alloc.vec.Vec.deref v5
      let fk ← engine.long.lattice.plus_interval s10 s11
      let negated ←
        engine.relations.Fields.negated_maps self.setting crs1
          { v3 with lk := s9 }
      let (own, masked) ←
        engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop0
          { start := 0#usize, «end» := 3#usize } self.setting.seed
          self.setting.layout self.setting.parties self.setting.place 
          self.own self.errors self.e0 self.e1 self.phases self.ym
          self.committed self.iv self.os self.on s5 s6 v3.sk v3.uk v3.rk 
          v3.ck v3.cn s9 v3.bits a self.sums self.ct self.ko self.ms 
          self.toss o1 self.openings self.challenge self.claims self.moves
          self.claim_moves crs1 val1 negated (alloc.vec.Vec.new
          ring.residues.Residues) (alloc.vec.Vec.new ring.residues.Residues)
      let s12 := alloc.vec.Vec.deref own
      let v6 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) self.own.lk
      let s13 := alloc.vec.Vec.deref v6
      let v7 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) self.own.sk
      let s14 := alloc.vec.Vec.deref v7
      let r2 ← engine.long.openings.Openings.on openings s13 s14
      let claims ← engine.long.lattice.claims_of s12 r2 self.committed
      let s15 := alloc.vec.Vec.deref masked
      let v8 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) s9
      let s16 := alloc.vec.Vec.deref v8
      let v9 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) v3.sk
      let s17 := alloc.vec.Vec.deref v9
      let r3 ← engine.long.openings.Openings.on openings s16 s17
      let moves ← engine.long.lattice.claims_of s15 r3 negated.cm
      let i2 ← engine.params.CLAIMS
      let data ←
        engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop1
          { start := 0#usize, «end» := i2 } claims (alloc.vec.Vec.new
          (alloc.vec.Vec Std.U8))
      let r4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          ring.residues.Residues) negated.ua self.setting.place
      let s18 ← Array.index_usize a 0#usize
      let v10 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) s18
      let s19 := alloc.vec.Vec.deref v10
      let r5 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s19
      let v11 ← engine.long.lattice.sent r4 r5
      let data1 ← alloc.vec.Vec.push data v11
      let s20 ← Array.index_usize a 1#usize
      let v12 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) s20
      let s21 := alloc.vec.Vec.deref v12
      let r6 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s21
      let v13 ← engine.long.lattice.sent negated.ub r6
      let data2 ← alloc.vec.Vec.push data1 v13
      let s22 ← Array.index_usize a 2#usize
      let v14 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) s22
      let s23 := alloc.vec.Vec.deref v14
      let r7 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s23
      let v15 ← engine.long.lattice.sent negated.ca r7
      let data3 ← alloc.vec.Vec.push data2 v15
      let s24 ← Array.index_usize a 3#usize
      let v16 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) s24
      let s25 := alloc.vec.Vec.deref v16
      let r8 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s25
      let v17 ← engine.long.lattice.sent negated.cb r8
      let data4 ← alloc.vec.Vec.push data3 v17
      let v18 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) fk
      let s26 := alloc.vec.Vec.deref v18
      let r9 ← engine.relations.key_step self.sums { v3 with lk := s9 } s26
      let v19 ← engine.relations.cut r9 engine.params.KEY_MASK_CUT
      let data5 ← alloc.vec.Vec.push data4 v19
      let i3 ← engine.params.CLAIMS
      let data6 ←
        engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit_loop2
          { start := 0#usize, «end» := i3 } moves data5
      let s27 ←
        moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes)
      ok (core.result.Result.Ok data6,
        {
          self
            with
            phases := s27,
            iv_lk := s5,
            iv_fk := s6,
            masks := { v3 with lk := s9 },
            error_masks := a,
            links := (some val1),
            openings := (some openings)
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
      ok (r2, { self with links := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
    ok (r1, { self with links := o1 })

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::projected]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.projected_loop.body
  (landed : channel.Landed) («at» : Std.Usize) (parties1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (projections : alloc.vec.Vec Std.I128) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.I128)) (alloc.vec.Vec Std.I128))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done projections)
  | some i =>
    let i1 ← «at» + 1#usize
    let i2 ← i1 + i
    let v ← channel.Landed.forms landed i2
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.pack.Vector) v 0#usize
    let i3 ← «at» + 1#usize
    let i4 ← i3 + i
    let s ← channel.Landed.impl.common landed i4
    let projections1 ← engine.long.project.read i v1 s parties1 projections
    ok (cont (iter1, projections1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::projected]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.projected_loop
  (iter : core.ops.range.Range Std.Usize) (landed : channel.Landed)
  («at» : Std.Usize) (parties1 : Std.Usize)
  (projections : alloc.vec.Vec Std.I128) :
  Result (alloc.vec.Vec Std.I128)
  := do
  loop
    (fun (iter1, projections1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.projected_loop.body
      landed «at» parties1 iter1 projections1)
    (iter, projections)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::projected]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.projected
  (self : engine.long.lattice.Lattice) (landed : channel.Landed)
  («at» : Std.Usize) :
  Result ((core.result.Result Unit error.Abort) × engine.long.lattice.Lattice)
  := do
  let parties1 := alloc.vec.Vec.len self.setting.parties
  let projections ←
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.projected_loop
      { start := 0#usize, «end» := 3#usize } landed «at» parties1
      (alloc.vec.Vec.new Std.I128)
  let (o, o1) := core.option.Option.take self.toss
  let r ← error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← engine.long.project.Links.new val projections parties1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      ok (core.result.Result.Ok (),
        { self with toss := o1, links := (some val1) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r2, { self with toss := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, { self with toss := o1 })

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::slots]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.slots
  (parties1 : Std.Usize) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  engine.long.multiply.decode parties1 sums

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::multiply]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.multiply_loop.body
  (projections : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done data)
  | some i =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) projections i
    let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU8 v
    let data1 ← alloc.vec.Vec.push data v1
    ok (cont (iter1, data1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::multiply]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.multiply_loop
  (iter : core.ops.range.Range Std.Usize)
  (projections : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, data1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.multiply_loop.body
      projections iter1 data1)
    (iter, data)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::multiply]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.multiply
  (self : engine.long.lattice.Lattice) (crs1 : crs.Crs)
  (landed : channel.Landed) («at» : Std.Usize) (toss1 : toss.Coin)
  (draws : engine.sample.Draws) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    error.Abort) × engine.long.lattice.Lattice)
  := do
  let v ← channel.Landed.forms landed «at»
  let v1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_core.pack.Vector) v 0#usize
  let s ← channel.Landed.impl.common landed «at»
  let r ← engine.relations.uncut engine.params.KEY_CUT v1 s
  let i := alloc.vec.Vec.len self.setting.parties
  let bound ← engine.long.lattice.key_bound i
  let i1 ← engine.params.UPSILON
  let (ms, holds) ← engine.relations.split r i1 bound bound
  let r1 ← error.check error.Abort.JointKey holds
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 ←
      engine.long.lattice.Lattice.projections { self with ko := r } toss1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v2
    let r2 ← engine.long.project.write s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let added ←
        if self.setting.place = 0#usize
        then alloc.vec.CloneVec.clone core.clone.CloneI64 ms
        else alloc.vec.from_elem core.clone.CloneI64 0#i64 ring.N
      let v3 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) self.own.sk
      let s3 := alloc.vec.Vec.deref v3
      let s4 ←
        moulin_core.secret.Secret.new
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) added
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) self.own.lk
      let s5 := alloc.vec.Vec.deref v4
      let s6 ← engine.long.lattice.less s4 s5
      let v5 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) s6
      let s7 := alloc.vec.Vec.deref v5
      let pairs ← engine.long.multiply.Pairs.new self.setting.place s3 s7
      let s8 := alloc.vec.Vec.deref self.ct
      let v6 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I64.Insts.ZeroizeDefaultIsZeroes) self.phases
      let s9 := alloc.vec.Vec.deref v6
      let (products, shares) ←
        engine.long.multiply.send self.setting crs1 draws s8 s9 pairs
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ products ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let data ←
        engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.multiply_loop
          { start := 0#usize, «end» := 3#usize } val ret
      let c ← toss.Coin.Insts.CoreCloneClone.clone toss1
      let s10 ←
        moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
          (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I128)
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          I128.Insts.ZeroizeDefaultIsZeroes)
      ok (core.result.Result.Ok (data, shares),
        { self with ym := s10, ko := r, ms, toss := (some c) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret
          (alloc.vec.Vec moulin_core.field.Fp))) (core.convert.FromSame
          error.Abort) residual
      ok (r3, { self with ko := r })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret
        (alloc.vec.Vec moulin_core.field.Fp))) (core.convert.FromSame
        error.Abort) residual
    ok (r2, { self with ko := r })

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::joint_key]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0_loop0.body
  (over_first : ring.residues.Residues) (iter : core.ops.range.Range Std.Usize)
  (ct1 : ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    ring.residues.Residues) ring.residues.Residues)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ct1)
  | some g =>
    let (s, row_mut_back) ← ring.residues.Residues.row_mut ct1 g
    let s1 ← ring.residues.Residues.row over_first g
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s s1
    let ct2 := row_mut_back s2
    ok (cont (iter1, ct2))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::joint_key]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (ct1 : ring.residues.Residues)
  (over_first : ring.residues.Residues) :
  Result ring.residues.Residues
  := do
  loop
    (fun (iter1, ct2) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0_loop0.body
      over_first iter1 ct2)
    (iter, ct1)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::joint_key]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0.body
  (landed : channel.Landed) («at» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    ring.residues.Residues)) (alloc.vec.Vec ring.residues.Residues))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let i ← «at» + 1#usize
    let i1 ← i + k
    let rest ← channel.Landed.impl.common landed i1
    let ct1 ← ring.residues.Residues.zero ring.prime.Modulus.Q1 ring.N
    let over_first ←
      ring.residues.Residues.read ring.prime.Modulus.Rest ring.N rest
    let ct2 ←
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0_loop0
        { start := 1#usize, «end» := 4#usize } ct1 over_first
    let a ← ring.prime.PRIMES
    let p ← Array.index_usize a 0#usize
    let i2 ← lift (UScalar.hcast .I64 p.value)
    let i3 ← ring.int192.I192.from_i64 i2
    let ct3 ← ring.residues.Residues.scale ct2 i3
    let v1 ← alloc.vec.Vec.push v ct3
    ok (cont (iter1, v1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::joint_key]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ring.residues.Residues) (landed : channel.Landed)
  («at» : Std.Usize) :
  Result (alloc.vec.Vec ring.residues.Residues)
  := do
  loop
    (fun (iter1, v1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0.body
      landed «at» iter1 v1)
    (iter, v)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::joint_key]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key
  (self : engine.long.lattice.Lattice) (landed : channel.Landed)
  («at» : Std.Usize) (draws : engine.sample.Draws) (pad : engine.KeyPad) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × engine.long.lattice.Lattice)
  := do
  let count ← layout.Layout.impl.ciphertexts self.setting.layout
  let v ←
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key_loop0
      { start := 0#usize, «end» := count } self.ct landed «at»
  let v1 ← engine.long.lattice.read_listed landed «at»
  let i ← «at» + count
  let i1 ← i + 1#usize
  let s ← channel.Landed.impl.common landed i1
  let r ← ring.residues.Residues.read ring.prime.Modulus.Q2 ring.N s
  let i2 ← «at» + count
  let i3 ← i2 + 2#usize
  let s1 ← channel.Landed.impl.common landed i3
  let r1 ← ring.residues.Residues.read ring.prime.Modulus.Q2 ring.N s1
  let a ← engine.long.lattice.LENGTHS
  let i4 ← Array.index_usize a 1#usize
  let i5 ← «at» + count
  let i6 ← i5 + 3#usize
  let s2 ← channel.Landed.impl.common landed i6
  let r2 ← ring.residues.Residues.read ring.prime.Modulus.Q3 i4 s2
  let a1 ← engine.long.lattice.LENGTHS
  let i7 ← Array.index_usize a1 2#usize
  let i8 ← «at» + count
  let i9 ← i8 + 4#usize
  let s3 ← channel.Landed.impl.common landed i9
  let r3 ← ring.residues.Residues.read ring.prime.Modulus.Q3 i7 s3
  let a2 ← engine.long.lattice.LENGTHS
  let i10 ← Array.index_usize a2 3#usize
  let i11 ← «at» + count
  let i12 ← i11 + 5#usize
  let s4 ← channel.Landed.impl.common landed i12
  let r4 ← ring.residues.Residues.read ring.prime.Modulus.Q3 i10 s4
  let i13 ← engine.params.LOW
  let i14 ← i13 * ring.BASE
  let i15 ← «at» + count
  let i16 ← i15 + 6#usize
  let s5 ← channel.Landed.impl.common landed i16
  let r5 ← ring.residues.Residues.read ring.prime.Modulus.Q1 i14 s5
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.e0
  let s6 := alloc.vec.Vec.deref v2
  let v3 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) self.e1
  let s7 := alloc.vec.Vec.deref v3
  let (s8, s9) ← engine.relations.own_terms self.own s6 s7
  let c ← engine.params.KEY
  let s10 ← engine.sample.narrow draws (Rust.toStr "lk") 0#usize c ring.N
  let v4 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s8
  let s11 := alloc.vec.Vec.deref v4
  let s12 ← engine.long.lattice.less s10 s11
  let c1 ← engine.params.KEY
  let s13 ← engine.sample.narrow draws (Rust.toStr "fk") 0#usize c1 ring.N
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s9
  let s14 := alloc.vec.Vec.deref v5
  let s15 ← engine.long.lattice.less s13 s14
  let v6 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s15
  let s16 := alloc.vec.Vec.deref v6
  let ko ←
    engine.relations.key_step
      { ua := v1, ka := r, kb := r1, ub := r2, ca := r3, cb := r4, cm := r5 }
      { self.own with lk := s12 } s16
  let ko1 ← ring.residues.Residues.add ko pad
  let v7 ← engine.relations.cut ko1 engine.params.KEY_CUT
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v7 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  ok (ret,
    {
      self
        with
        own := { self.own with lk := s12 },
        os := s8,
        on := s9,
        sums :=
          { ua := v1, ka := r, kb := r1, ub := r2, ca := r3, cb := r4, cm := r5
          },
        ct := v
    })

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::upload]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop0.body
  (draws : engine.sample.Draws) (iter : core.ops.range.Range Std.Usize)
  (ym : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I128)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ym)
  | some i =>
    let a ← engine.long.params.PROJECTION_MASKS
    let c ← Array.index_usize a i
    let s ← engine.sample.wide draws (Rust.toStr "ym") i c engine.params.ROWS
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I128.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let ym1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        I128.Insts.ZeroizeDefaultIsZeroes ym s1
    ok (cont (iter1, ym1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::upload]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop0
  (iter : core.ops.range.Range Std.Usize) (draws : engine.sample.Draws)
  (ym : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.I128))
  := do
  loop
    (fun (iter1, ym1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop0.body
      draws iter1 ym1)
    (iter, ym)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::upload]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop1.body
  (crs1 : crs.Crs) (draws : engine.sample.Draws) (sk : ring.residues.Factor)
  (iter : core.ops.range.Range Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (phases : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret (alloc.vec.Vec
    Std.I64)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.I64)) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (data, phases, shares))
  | some k =>
    let (phase, bytes) ← engine.long.lattice.encrypt crs1 draws sk k
    let data1 ← alloc.vec.Vec.push data bytes
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) phase
    let s := alloc.vec.Vec.deref v
    let s1 ← ring.slot.slots s
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s1
    let s2 := alloc.vec.Vec.deref v1
    let shares1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares s2
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I64.Insts.ZeroizeDefaultIsZeroes) phase
    let s3 := alloc.vec.Vec.deref v2
    let phases1 ←
      moulin_core.secret.SecretVec.extend_from_slice
        I64.Insts.ZeroizeDefaultIsZeroes phases s3
    ok (cont (iter1, data1, phases1, shares1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::upload]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop1
  (iter : core.ops.range.Range Std.Usize) (crs1 : crs.Crs)
  (draws : engine.sample.Draws) (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (phases : moulin_core.secret.Secret (alloc.vec.Vec Std.I64))
  (sk : ring.residues.Factor)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (moulin_core.secret.Secret
    (alloc.vec.Vec Std.I64)) × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, data1, phases1, shares1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop1.body
      crs1 draws sk iter1 data1 phases1 shares1)
    (iter, data, phases, shares)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::upload]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload
  (crs1 : crs.Crs) (setting : engine.Setting) (draws : engine.sample.Draws) :
  Result (engine.long.lattice.Lattice × (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let p ← engine.long.lattice.draw setting draws false
  let count ← layout.Layout.impl.ciphertexts setting.layout
  let (own, errors) := p
  let e0 ← engine.sample.small draws (Rust.toStr "e0") 0#usize ring.N
  let e1 ← engine.sample.small draws (Rust.toStr "e1") 0#usize ring.N
  let ym ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I128)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes)
  let ym1 ←
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop0
      { start := 0#usize, «end» := 3#usize } draws ym
  let (iv, lm) ← engine.long.openings.masks draws
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I128.Insts.ZeroizeDefaultIsZeroes) ym1
  let s := alloc.vec.Vec.deref v
  let v1 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) lm
  let s1 := alloc.vec.Vec.deref v1
  let committed ← engine.long.lattice.committed draws s s1
  let negated ← engine.relations.Fields.negated_maps setting crs1 own
  let r ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      ring.residues.Residues) negated.ua setting.place
  let s2 ← Array.index_usize errors 0#usize
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s2
  let s3 := alloc.vec.Vec.deref v2
  let r1 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s3
  let v3 ← engine.long.lattice.sent r r1
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ v3 ] : Array (alloc.vec.Vec
      Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let i ← ring.N * count
  let v4 := alloc.vec.Vec.with_capacity Std.I64 i
  let phases ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) v4
  let v5 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) own.sk
  let s4 := alloc.vec.Vec.deref v5
  let sk ← ring.residues.Factor.new ring.N s4 own.bits
  let i1 ← ring.N * count
  let v6 := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v6
  let (data, phases1, shares1) ←
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload_loop1
      { start := 0#usize, «end» := count } crs1 draws ret phases sk shares
  let v7 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) e0
  let s5 := alloc.vec.Vec.deref v7
  let r2 ← ring.residues.Residues.of ring.prime.Modulus.Q2 s5
  let v8 ← engine.long.lattice.sent negated.ka r2
  let data1 ← alloc.vec.Vec.push data v8
  let v9 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) e1
  let s6 := alloc.vec.Vec.deref v9
  let r3 ← ring.residues.Residues.of ring.prime.Modulus.Q2 s6
  let v10 ← engine.long.lattice.sent negated.kb r3
  let data2 ← alloc.vec.Vec.push data1 v10
  let s7 ← Array.index_usize errors 1#usize
  let v11 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s7
  let s8 := alloc.vec.Vec.deref v11
  let r4 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s8
  let v12 ← engine.long.lattice.sent negated.ub r4
  let data3 ← alloc.vec.Vec.push data2 v12
  let s9 ← Array.index_usize errors 2#usize
  let v13 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s9
  let s10 := alloc.vec.Vec.deref v13
  let r5 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s10
  let v14 ← engine.long.lattice.sent negated.ca r5
  let data4 ← alloc.vec.Vec.push data3 v14
  let s11 ← Array.index_usize errors 3#usize
  let v15 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes) s11
  let s12 := alloc.vec.Vec.deref v15
  let r6 ← ring.residues.Residues.of ring.prime.Modulus.Q3 s12
  let v16 ← engine.long.lattice.sent negated.cb r6
  let data5 ← alloc.vec.Vec.push data4 v16
  let v17 ← engine.long.lattice.sent negated.cm committed
  let data6 ← alloc.vec.Vec.push data5 v17
  let s13 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s14 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s15 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault ring.int192.I192)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
  let s16 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault ring.int192.I192)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
  let v18 ← engine.relations.Values.Insts.CoreDefaultDefault.default
  let s17 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s18 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s19 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let s20 ←
    moulin_core.secret.Secret.Insts.CoreDefaultDefault.default
      (alloc.vec.Vec.Insts.CoreDefaultDefault Std.I64)
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I64.Insts.ZeroizeDefaultIsZeroes)
  let f ← engine.relations.Fields.empty
  let r7 ← ring.residues.Residues.empty
  ok
    ({
       setting,
       own,
       errors,
       e0,
       e1,
       phases := phases1,
       ym := ym1,
       committed,
       iv,
       os := s13,
       on := s14,
       iv_lk := s15,
       iv_fk := s16,
       masks := v18,
       error_masks := (Array.make 4#usize [ s17, s18, s19, s20 ]),
       sums := f,
       ct := (alloc.vec.Vec.new ring.residues.Residues),
       ko := r7,
       ms := (alloc.vec.Vec.new Std.I64),
       toss := none,
       links := none,
       openings := none,
       challenge := none,
       claims := (alloc.vec.Vec.new ring.residues.Residues),
       moves := (alloc.vec.Vec.new ring.residues.Residues),
       claim_moves := (alloc.vec.Vec.new ring.residues.Residues)
     }, data6, shares1)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop body 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop0.body
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wire.Field)) (alloc.vec.Vec wire.Field))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fields)
  | some _ =>
    let f ← engine.long.lattice.summed ring.prime.Modulus.Rest ring.N
    let fields1 ← alloc.vec.Vec.push fields f
    ok (cont (iter1, fields1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop 0:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop0
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (alloc.vec.Vec wire.Field)
  := do
  loop
    (fun (iter1, fields1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop0.body
      iter1 fields1)
    (iter, fields)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop body 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop1.body
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wire.Field)) (alloc.vec.Vec wire.Field))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fields)
  | some i =>
    let a ← engine.long.lattice.LENGTHS
    let i1 ← Array.index_usize a i
    let f ← engine.long.lattice.summed ring.prime.Modulus.Q3 i1
    let fields1 ← alloc.vec.Vec.push fields f
    ok (cont (iter1, fields1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop 1:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop1
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (alloc.vec.Vec wire.Field)
  := do
  loop
    (fun (iter1, fields1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop1.body
      iter1 fields1)
    (iter, fields)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop body 2:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop2.body
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wire.Field)) (alloc.vec.Vec wire.Field))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fields)
  | some i =>
    let v ← engine.long.project.form i
    let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
    let f ← wire.Field.new wire.Route.Summed s
    let fields1 ← alloc.vec.Vec.push fields f
    ok (cont (iter1, fields1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop 2:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop2
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (alloc.vec.Vec wire.Field)
  := do
  loop
    (fun (iter1, fields1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop2.body
      iter1 fields1)
    (iter, fields)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop body 3:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop_body]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop3.body
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    wire.Field)) (alloc.vec.Vec wire.Field))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fields)
  | some i =>
    let a ← engine.long.lattice.LENGTHS
    let i1 ← Array.index_usize a i
    let f ← engine.long.lattice.summed ring.prime.Modulus.Q3 i1
    let fields1 ← alloc.vec.Vec.push fields f
    ok (cont (iter1, fields1))

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]: loop 3:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[rust_loop]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop3
  (iter : core.ops.range.Range Std.Usize) (fields : alloc.vec.Vec wire.Field) :
  Result (alloc.vec.Vec wire.Field)
  := do
  loop
    (fun (iter1, fields1) =>
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop3.body
      iter1 fields1)
    (iter, fields)

/-- [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}::fields]:
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields
  (step : engine.Step) (layout1 : layout.Layout) (parties1 : Std.Usize) :
  Result (alloc.vec.Vec wire.Field)
  := do
  let a ← engine.long.lattice.LENGTHS
  let i ← Array.index_usize a 0#usize
  let v ← ring.prime.Modulus.vectors ring.prime.Modulus.Q3 i
  let s := alloc.vec.Vec.deref v
  let listed ← wire.Field.new wire.Route.Listed s
  match step with
  | engine.Step.Upload =>
    let fields ← alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) listed
    let i1 ← layout.Layout.impl.ciphertexts layout1
    let fields1 ←
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop0
        { start := 0#usize, «end» := i1 } fields
    let f ← engine.long.lattice.summed ring.prime.Modulus.Q2 ring.N
    let fields2 ← alloc.vec.Vec.push fields1 f
    let f1 ← engine.long.lattice.summed ring.prime.Modulus.Q2 ring.N
    let fields3 ← alloc.vec.Vec.push fields2 f1
    let fields4 ←
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop1
        { start := 1#usize, «end» := 4#usize } fields3
    let i2 ← engine.params.LOW
    let i3 ← i2 * ring.BASE
    let f2 ← engine.long.lattice.summed ring.prime.Modulus.Q1 i3
    alloc.vec.Vec.push fields4 f2
  | engine.Step.JointKey =>
    let v1 ← engine.relations.cut_form engine.params.KEY_CUT
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
    let f ← wire.Field.new wire.Route.Summed s1
    alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) f
  | engine.Step.Multiply =>
    let v1 ← engine.long.multiply.form parties1
    let f ← engine.products_field layout1 parties1 v1
    let fields ← alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) f
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop2
      { start := 0#usize, «end» := 3#usize } fields
  | engine.Step.Commit =>
    let fields ← engine.long.lattice.push_claims (alloc.vec.Vec.new wire.Field)
    let fields1 ← alloc.vec.Vec.push fields listed
    let fields2 ←
      engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields_loop3
        { start := 1#usize, «end» := 4#usize } fields1
    let v1 ← engine.relations.cut_form engine.params.KEY_MASK_CUT
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
    let f ← wire.Field.new wire.Route.Summed s1
    let fields3 ← alloc.vec.Vec.push fields2 f
    engine.long.lattice.push_claims fields3
  | engine.Step.Respond =>
    let a1 ← engine.long.lattice.LENGTHS
    let i1 ← Array.index_usize a1 0#usize
    let v1 ← moulin_core.pack.Vector.integers i1 engine.params.RESPONSE_BITS
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
    let f ← wire.Field.new wire.Route.Listed s1
    let fields ← alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) f
    let v2 ←
      moulin_core.pack.Vector.integers ring.N engine.params.RESPONSE_BITS
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ v2 ]))
    let f1 ← wire.Field.new wire.Route.Summed s2
    alloc.vec.Vec.push fields f1

/-- Trait implementation: [moulin_mpc::engine::long::lattice::{impl moulin_mpc::engine::Engine for moulin_mpc::engine::long::lattice::Lattice}]
    Source: 'moulin/mpc/src/engine/lattice.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine : engine.Engine
  engine.long.lattice.Lattice := {
  sealedSealedInst :=
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineSealedSealed
  fields := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.fields
  upload := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.upload
  joint_key :=
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.joint_key
  multiply := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.multiply
  slots := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.slots
  projected :=
    engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.projected
  commit := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.commit
  respond := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.respond
  check := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine.check
}

/-- Trait implementation: [moulin_mpc::engine::long::{impl moulin_mpc::engine::long::Serves for moulin_mpc::engine::long::lattice::Lattice}]
    Source: 'moulin/mpc/src/engine/mod.rs' -/
@[reducible]
def _root_.moulin_mpc.engine.long.lattice.Lattice.Insts.Moulin_mpcEngineLongServes :
  engine.long.Serves engine.long.lattice.Lattice := {
  EngineInst := engine.long.lattice.Lattice.Insts.Moulin_mpcEngineEngine
}

end moulin_mpc
