-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
import Rust.SeedEngineFirm.Funs.FirmSweep
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::tally::JOIN]
    Source: 'seed-engine/src/firm/tally.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.firm.tally.JOIN : Std.Usize := 65535#usize

/-- [seed_engine::firm::tally::{impl core::clone::Clone for seed_engine::firm::tally::Birth}::clone]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Birth.Insts.CoreCloneClone.clone
  (self : firm.tally.Birth) : Result firm.tally.Birth := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let i ← lift (core.clone.impls.CloneU32.clone self.preparers)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.body
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.held
  let a3 ← core.array.CloneArray.clone core.clone.CloneU8 self.salts
  ok
    { kid := a, setup := a1, preparers := i, body := v, held := a2, salts := a3
    }

/-- Trait implementation: [seed_engine::firm::tally::{impl core::clone::Clone for seed_engine::firm::tally::Birth}]
    Source: 'seed-engine/src/firm/tally.rs' -/
@[reducible]
def _root_.seed_engine.firm.tally.Birth.Insts.CoreCloneClone : core.clone.Clone firm.tally.Birth
  := {
  clone := firm.tally.Birth.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::firm::tally::{impl core::marker::StructuralPartialEq for seed_engine::firm::tally::Birth}]
    Source: 'seed-engine/src/firm/tally.rs' -/
@[reducible]
def _root_.seed_engine.firm.tally.Birth.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq firm.tally.Birth := {
}

/-- [seed_engine::firm::tally::{impl core::cmp::PartialEq<seed_engine::firm::tally::Birth> for seed_engine::firm::tally::Birth}::eq]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Birth.Insts.CoreCmpPartialEqBirth.eq
  (self : firm.tally.Birth) (other : firm.tally.Birth) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kid
      other.kid
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.setup
        other.setup
    if b1
    then
      if self.preparers = other.preparers
      then
        let b2 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.body
            other.body
        if b2
        then
          let b3 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              self.held other.held
          if b3
          then
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              self.salts other.salts
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::firm::tally::{impl core::cmp::PartialEq<seed_engine::firm::tally::Birth> for seed_engine::firm::tally::Birth}]
    Source: 'seed-engine/src/firm/tally.rs' -/
@[reducible]
impl_def firm.tally.Birth.Insts.CoreCmpPartialEqBirth : core.cmp.PartialEq
  firm.tally.Birth firm.tally.Birth := {
  eq := firm.tally.Birth.Insts.CoreCmpPartialEqBirth.eq
  ne := core.cmp.PartialEq.ne.trait_default
    firm.tally.Birth.Insts.CoreCmpPartialEqBirth
}

/-- [seed_engine::firm::tally::{impl core::cmp::Eq for seed_engine::firm::tally::Birth}::assert_fields_are_eq]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Birth.Insts.CoreCmpEq.assert_fields_are_eq
  (self : firm.tally.Birth) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::firm::tally::{impl core::cmp::Eq for seed_engine::firm::tally::Birth}]
    Source: 'seed-engine/src/firm/tally.rs' -/
@[reducible]
def _root_.seed_engine.firm.tally.Birth.Insts.CoreCmpEq : core.cmp.Eq firm.tally.Birth := {
  partialEqInst := firm.tally.Birth.Insts.CoreCmpPartialEqBirth
  assert_fields_are_eq := firm.tally.Birth.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Birth}::of]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Birth.of
  (request : name.Request) (held : Slice Std.U8) :
  Result firm.tally.Birth
  := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 request.body
  let s ← lift (Array.to_slice (Array.make 1#usize [ held ]))
  let a ← hash.digest (Rust.toStr "seed-engine/firm-held") s
  let s1 := alloc.vec.Vec.deref request.salts
  let s2 ← core.slice.SliceArray.as_flattened s1
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ s2 ]))
  let a1 ← hash.digest (Rust.toStr "seed-engine/firm-salts") s3
  ok
    {
      kid := request.kid,
      setup := request.setup,
      preparers := request.preparers,
      body := v,
      held := a,
      salts := a1
    }

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Birth}::encode]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Birth.encode
  (self : firm.tally.Birth) : Result (alloc.vec.Vec Std.U8) := do
  let a ← lift (core.num.U32.to_le_bytes self.preparers)
  let s ← lift (Array.to_slice a)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.held)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ← lift (Array.to_slice self.salts)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let s3 := alloc.vec.Vec.deref self.body
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Birth}::rid]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Birth.rid
  (self : firm.tally.Birth) : Result (Array Std.U8 64#usize) := do
  let s ← lift (Array.to_slice self.kid)
  let s1 ← lift (Array.to_slice self.setup)
  let v ← firm.tally.Birth.encode self
  let s2 := alloc.vec.Vec.deref v
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.digest (Rust.toStr "seed-engine/firm-name") s3

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Birth}::decode]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Birth.decode
  (kid : Array Std.U8 64#usize) (setup1 : Array Std.U8 64#usize)
  (b : Slice Std.U8) :
  Result (core.result.Result firm.tally.Birth Abort)
  := do
  let i := Slice.len b
  if i < 132#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let held := Array.repeat 64#usize 0#u8
    let salts := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut held)
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := 4#usize, «end» := 68#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut salts)
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := 68#usize, «end» := 132#usize }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let i1 ← Slice.index_usize b 0#usize
    let i2 ← Slice.index_usize b 1#usize
    let i3 ← Slice.index_usize b 2#usize
    let i4 ← Slice.index_usize b 3#usize
    let preparers ←
      lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i1, i2, i3, i4 ]))
    let s6 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := 132#usize }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s6
    let held1 := to_slice_mut_back s2
    let salts1 := to_slice_mut_back1 s5
    ok (core.result.Result.Ok
      {
        kid,
        setup := setup1,
        preparers,
        body := v,
        held := held1,
        salts := salts1
      })

/-- [seed_engine::firm::tally::coins]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.coins
  (view : Array Std.U8 64#usize) (check1 : Std.Usize) (ring : program.Ring) :
  Result mldsa.keccak.Stream
  := do
  let c ← program.firm.class ring
  let i := read_discriminant c
  let i1 ← lift (IScalar.hcast .U8 i)
  let s ← lift (Array.to_slice view)
  let i2 ← lift (UScalar.cast .U16 check1)
  let a ← lift (core.num.U16.to_le_bytes i2)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.oracle (Rust.toStr "seed-engine/firm-coins") s3

/-- [seed_engine::firm::tally::name]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.name
  (run1 : Array Std.U8 64#usize) (attempt : Std.Usize) (check1 : Std.Usize) :
  Result (Array Std.U8 64#usize)
  := do
  let i ← lift (UScalar.cast .U16 attempt)
  let attempt1 ← lift (core.num.U16.to_le_bytes i)
  let i1 ← lift (UScalar.cast .U16 check1)
  let check2 ← lift (core.num.U16.to_le_bytes i1)
  let s ← lift (Array.to_slice run1)
  let s1 ← lift (Array.to_slice attempt1)
  let s2 ← lift (Array.to_slice check2)
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.digest (Rust.toStr "seed-engine/firm-tally") s3

/-- [seed_engine::firm::tally::commit]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.commit
  (name1 : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  (j : Std.Usize) (entry : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice name1)
  let s1 ← lift (Array.to_slice view)
  let i ← lift (UScalar.cast .U8 j)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, entry ]))
  hash.digest (Rust.toStr "seed-engine/firm-commit") s3

/-- [seed_engine::firm::tally::root]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.root
  (name1 : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  (commits : Slice (Array Std.U8 64#usize)) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice name1)
  let s1 ← lift (Array.to_slice view)
  let s2 ← core.slice.SliceArray.as_flattened commits
  let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
  hash.digest (Rust.toStr "seed-engine/firm-root") s3

/-- [seed_engine::firm::tally::lock]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.lock
  (rid : Array Std.U8 64#usize) (j : Std.Usize) (preimage : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice rid)
  let i ← lift (UScalar.cast .U8 j)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i ]))
  let s2 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, preimage ]))
  hash.digest (Rust.toStr "seed-engine/firm-lock") s2

/-- [seed_engine::firm::tally::each]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.each_loop.body
  (rings : Slice program.Ring) (b : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec store.Data)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    store.Data) × Std.Usize) (core.result.Result (alloc.vec.Vec store.Data)
    Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some i =>
    let r ← Slice.index_usize rings i
    let r1 ← Slice.index_usize rings i
    let i1 ← program.Ring.bytes r1 1#usize
    let i2 ← «at» + i1
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := «at», «end» := i2 }
    let r2 ← store.Data.decode r 1#usize s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      let r3 ← Slice.index_usize rings i
      let i3 ← program.Ring.bytes r3 1#usize
      let at1 ← «at» + i3
      ok (cont (iter1, out1, at1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r3 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec store.Data) (core.convert.FromSame Abort) residual
      ok (done r3)

/-- [seed_engine::firm::tally::each]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.each_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (b : Slice Std.U8) (out : alloc.vec.Vec store.Data) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  loop
    (fun (iter1, out1, at1) => firm.tally.each_loop.body rings b iter1 out1
      at1)
    (iter, out, «at»)

/-- [seed_engine::firm::tally::each]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.each
  (rings : Slice program.Ring) (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  let i := Slice.len rings
  let out := alloc.vec.Vec.with_capacity store.Data i
  let i1 := Slice.len rings
  firm.tally.each_loop { start := 0#usize, «end» := i1 } rings b out 0#usize

/-- [seed_engine::firm::tally::elements]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.elements
  (rings : Slice program.Ring) (entry : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec store.Data) Abort)
  := do
  let i := Slice.len entry
  let i1 ← program.Ring.elements rings
  let i2 ← i1 + 32#usize
  if i != i2
  then ok (core.result.Result.Err Abort.Malformed)
  else firm.tally.each rings entry

/-- [seed_engine::firm::tally::width]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.width_loop.body
  (rings : Slice program.Ring) (iter : core.ops.range.Range Std.Usize)
  (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bits)
  | some i =>
    let ring ← Slice.index_usize rings i
    match ring with
    | program.Ring.Bit => ok (cont (iter1, bits))
    | program.Ring.Residue => ok (cont (iter1, bits))
    | program.Ring.K => ok (cont (iter1, bits))
    | program.Ring.F => ok (cont (iter1, bits))
    | program.Ring.Z _ => ok (cont (iter1, bits))
    | program.Ring.L n => ok (cont (iter1, n))
    | program.Ring.P => ok (cont (iter1, bits))
    | program.Ring.Six => ok (cont (iter1, bits))
    | program.Ring.Short => ok (cont (iter1, bits))
    | program.Ring.P26 => ok (cont (iter1, bits))
    | program.Ring.Large => ok (cont (iter1, bits))
    | program.Ring.Large6 => ok (cont (iter1, bits))

/-- [seed_engine::firm::tally::width]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.width_loop
  (iter : core.ops.range.Range Std.Usize) (rings : Slice program.Ring)
  (bits : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, bits1) => firm.tally.width_loop.body rings iter1 bits1)
    (iter, bits)

/-- [seed_engine::firm::tally::width]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.width (rings : Slice program.Ring) : Result Std.Usize := do
  let i := Slice.len rings
  firm.tally.width_loop { start := 0#usize, «end» := i } rings 1#usize

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Sums}::add]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Sums.add
  (self : firm.tally.Sums) (x : store.Data) (bits : Std.Usize) :
  Result firm.tally.Sums
  := do
  match x with
  | store.Data.None =>
    let s ← store.Data.p store.Data.None
    let p ← Slice.index_usize s 0#usize
    let p1 ← fp.P.plus self.p p
    ok { self with p := p1 }
  | store.Data.Words _ =>
    let s ← store.Data.p x
    let p ← Slice.index_usize s 0#usize
    let p1 ← fp.P.plus self.p p
    ok { self with p := p1 }
  | store.Data.Residues _ =>
    let s ← store.Data.p x
    let p ← Slice.index_usize s 0#usize
    let p1 ← fp.P.plus self.p p
    ok { self with p := p1 }
  | store.Data.K x1 =>
    let k1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice k.K) x1
        0#usize
    let k2 ← k.K.plus self.k k1
    ok { self with k := k2 }
  | store.Data.F x1 =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) x1
        0#usize
    let f1 ← fq.F.plus self.f f
    ok { self with f := f1 }
  | store.Data.Wide _ =>
    let s ← store.Data.p x
    let p ← Slice.index_usize s 0#usize
    let p1 ← fp.P.plus self.p p
    ok { self with p := p1 }
  | store.Data.L x1 =>
    let l ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lam.Lam) x1
        0#usize
    let l1 ← lam.Lam.plus self.l l bits
    ok { self with l := l1 }
  | store.Data.Six _ =>
    let s ← store.Data.p x
    let p ← Slice.index_usize s 0#usize
    let p1 ← fp.P.plus self.p p
    ok { self with p := p1 }
  | store.Data.P _ =>
    let s ← store.Data.p x
    let p ← Slice.index_usize s 0#usize
    let p1 ← fp.P.plus self.p p
    ok { self with p := p1 }
  | store.Data.Large _ =>
    let s ← store.Data.p x
    let p ← Slice.index_usize s 0#usize
    let p1 ← fp.P.plus self.p p
    ok { self with p := p1 }

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Sums}::entry]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.Sums.entry_loop.body
  (bits : Std.Usize) (each : alloc.vec.Vec store.Data)
  (iter : core.ops.range.Range Std.Usize) (self : firm.tally.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.tally.Sums)
    firm.tally.Sums)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i =>
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data)
        each i
    let self1 ← firm.tally.Sums.add self d bits
    ok (cont (iter1, self1))

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Sums}::entry]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.Sums.entry_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.tally.Sums)
  (bits : Std.Usize) (each : alloc.vec.Vec store.Data) :
  Result firm.tally.Sums
  := do
  loop
    (fun (iter1, self1) => firm.tally.Sums.entry_loop.body bits each iter1
      self1)
    (iter, self)

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Sums}::entry]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Sums.entry
  (self : firm.tally.Sums) (rings : Slice program.Ring) (entry : Slice Std.U8)
  (bits : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.tally.Sums)
  := do
  let r ← firm.tally.elements rings entry
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i := alloc.vec.Vec.len val
    let self1 ←
      firm.tally.Sums.entry_loop { start := 0#usize, «end» := i } self bits val
    ok (core.result.Result.Ok (), self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Abort) residual
    ok (r1, self)

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Sums}::entries]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.Sums.entries_loop.body
  (rings : Slice program.Ring) (entries : Slice (alloc.vec.Vec Std.U8))
  (bits : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (self : firm.tally.Sums) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × firm.tally.Sums)
    ((core.result.Result Unit Abort) × firm.tally.Sums))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), self))
  | some j =>
    let v ← Slice.index_usize entries j
    let s := alloc.vec.Vec.deref v
    let (r, self1) ← firm.tally.Sums.entry self rings s bits
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (cont (iter1, self1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Abort) residual
      ok (done (r1, self1))

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Sums}::entries]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.Sums.entries_loop
  (iter : core.ops.range.Range Std.Usize) (self : firm.tally.Sums)
  (rings : Slice program.Ring) (entries : Slice (alloc.vec.Vec Std.U8))
  (bits : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.tally.Sums)
  := do
  loop
    (fun (iter1, self1) => firm.tally.Sums.entries_loop.body rings entries bits
      iter1 self1)
    (iter, self)

/-- [seed_engine::firm::tally::{seed_engine::firm::tally::Sums}::entries]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.Sums.entries
  (self : firm.tally.Sums) (rings : Slice program.Ring)
  (entries : Slice (alloc.vec.Vec Std.U8)) (bits : Std.Usize) :
  Result ((core.result.Result Unit Abort) × firm.tally.Sums)
  := do
  let i := Slice.len entries
  firm.tally.Sums.entries_loop { start := 0#usize, «end» := i } self rings
    entries bits

/-- [seed_engine::firm::tally::cancels]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.cancels
  (rings : Slice program.Ring) (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result Bool Abort)
  := do
  let i ← firm.tally.width rings
  let (r, sums) ←
    firm.tally.Sums.entries
      { k := k.K.ZERO, f := fq.F.ZERO, p := fp.P.ZERO, l := lam.Lam.ZERO }
      rings entries i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← k.K.Insts.CoreCmpPartialEqK.eq sums.k k.K.ZERO
    if b
    then
      let b1 ← fq.F.Insts.CoreCmpPartialEqF.eq sums.f fq.F.ZERO
      if b1
      then
        let b2 ← fp.P.Insts.CoreCmpPartialEqP.eq sums.p fp.P.ZERO
        if b2
        then
          let a := Array.repeat 256#usize 0#u64
          let a1 := sums.l
          let b3 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a1 a
          ok (core.result.Result.Ok b3)
        else ok (core.result.Result.Ok false)
      else ok (core.result.Result.Ok false)
    else ok (core.result.Result.Ok false)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Bool (core.convert.FromSame Abort) residual

/-- [seed_engine::firm::tally::root_of]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.root_of_loop.body
  (name1 : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  (entries : Slice (alloc.vec.Vec Std.U8)) (list : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (commits : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done commits)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i
    let v ← Slice.index_usize entries i
    let s := alloc.vec.Vec.deref v
    let a ← firm.tally.commit name1 view i1 s
    let commits1 ← alloc.vec.Vec.push commits a
    ok (cont (iter1, commits1))

/-- [seed_engine::firm::tally::root_of]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.root_of_loop
  (iter : core.ops.range.Range Std.Usize) (name1 : Array Std.U8 64#usize)
  (view : Array Std.U8 64#usize) (entries : Slice (alloc.vec.Vec Std.U8))
  (list : alloc.vec.Vec Std.Usize)
  (commits : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, commits1) => firm.tally.root_of_loop.body name1 view entries
      list iter1 commits1)
    (iter, commits)

/-- [seed_engine::firm::tally::root_of]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.root_of
  (name1 : Array Std.U8 64#usize) (view : Array Std.U8 64#usize)
  (senders : Std.U32) (entries : Slice (alloc.vec.Vec Std.U8)) :
  Result (Array Std.U8 64#usize)
  := do
  let list ← program.members senders
  let i := Slice.len entries
  let commits := alloc.vec.Vec.with_capacity (Array Std.U8 64#usize) i
  let i1 := Slice.len entries
  let commits1 ←
    firm.tally.root_of_loop { start := 0#usize, «end» := i1 } name1 view
      entries list commits
  let s := alloc.vec.Vec.deref commits1
  firm.tally.root name1 view s

/-- [seed_engine::firm::tally::add_masked]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.add_masked_loop.body
  (mask : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U64 4#usize) (x : k.K) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize) × k.K) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize x i
    let i2 ← lift (i1 &&& mask)
    let i3 ← Array.index_usize sum i
    let i4 ← lift (i3 ^^^ i2)
    let a ← Array.update sum i i4
    ok (cont (iter1, a, x))

/-- [seed_engine::firm::tally::add_masked]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.add_masked_loop
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U64 4#usize)
  (x : k.K) (mask : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, sum1, x1) => firm.tally.add_masked_loop.body mask iter1 sum1
      x1)
    (iter, sum, x)

/-- [seed_engine::firm::tally::add_masked]:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[reducible]
def _root_.seed_engine.firm.tally.add_masked
  (sum : Array Std.U64 4#usize) (x : k.K) (mask : Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  firm.tally.add_masked_loop { start := 0#usize, «end» := 4#usize } sum x mask

/-- [seed_engine::firm::tally::lift]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.lift_loop.body
  (z : Array k.K 8#usize) (planes : Slice Std.U64) (lane : Std.Usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    4#usize)) (Array Std.U64 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let i ← c * w
    let i1 ← lane / 64#usize
    let i2 ← i + i1
    let i3 ← Slice.index_usize planes i2
    let i4 ← lane % 64#usize
    let i5 ← i3 >>> i4
    let i6 ← lift (i5 &&& 1#u64)
    let i7 ← core.num.U64.wrapping_neg i6
    let mask ← core.hint.black_box i7
    let k1 ← Array.index_usize z c
    let out1 ← firm.tally.add_masked out k1 mask
    ok (cont (iter1, out1))

/-- [seed_engine::firm::tally::lift]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.lift_loop
  (iter : core.ops.range.Range Std.Usize) (z : Array k.K 8#usize)
  (planes : Slice Std.U64) (lane : Std.Usize) (w : Std.Usize)
  (out : Array Std.U64 4#usize) :
  Result (Array Std.U64 4#usize)
  := do
  loop
    (fun (iter1, out1) => firm.tally.lift_loop.body z planes lane w iter1 out1)
    (iter, out)

/-- [seed_engine::firm::tally::lift]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.lift
  (z : Array k.K 8#usize) (m : Std.Usize) (planes : Slice Std.U64)
  (lane : Std.Usize) :
  Result k.K
  := do
  let i := Slice.len planes
  let w ← i / m
  let out := Array.repeat 4#usize 0#u64
  let out1 ←
    firm.tally.lift_loop { start := 0#usize, «end» := m } z planes lane w out
  ok out1

/-- [seed_engine::firm::tally::gather]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.gather_loop.body
  (words : Slice Std.U64) (w : Std.Usize) (i : Std.Usize) (each : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    32#usize)) (Array Std.U64 32#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done planes)
  | some c =>
    let i1 ← 4#usize * c
    let i2 ← 4#usize * c
    let i3 ← i2 + 4#usize
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)) planes
        { start := i1, «end» := i3 }
    let i4 ← c * w
    let i5 ← c + 1#usize
    let i6 ← i5 * w
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) words { start := i4, «end» := i6 }
    let i7 ← each * i
    let s2 ← wire.copy_bits s 0#usize s1 i7 each
    let planes1 := index_mut_back s2
    ok (cont (iter1, planes1))

/-- [seed_engine::firm::tally::gather]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.gather_loop
  (iter : core.ops.range.Range Std.Usize) (planes : Array Std.U64 32#usize)
  (words : Slice Std.U64) (w : Std.Usize) (i : Std.Usize) (each : Std.Usize) :
  Result (Array Std.U64 32#usize)
  := do
  loop
    (fun (iter1, planes1) => firm.tally.gather_loop.body words w i each iter1
      planes1)
    (iter, planes)

/-- [seed_engine::firm::tally::gather]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.gather
  (planes : Array Std.U64 32#usize) (words : Slice Std.U64) (m : Std.Usize)
  (w : Std.Usize) (i : Std.Usize) :
  Result (Array Std.U64 32#usize)
  := do
  let each ← 256#usize / m
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut planes)
  let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
  let planes1 := to_slice_mut_back s1
  firm.tally.gather_loop { start := 0#usize, «end» := m } planes1 words w i
    each

/-- [seed_engine::firm::tally::whole_k]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.whole_k_loop.body
  (i : Std.Usize) (words : Slice Std.U64) (z : Array k.K 8#usize)
  (w : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec k.K) (planes : Array Std.U64 32#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec k.K) ×
    (Array Std.U64 32#usize)) ((alloc.vec.Vec k.K) × (Array Std.U64 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, planes))
  | some i1 =>
    let planes1 ← firm.tally.gather planes words i w i1
    let s ← lift (Array.to_slice planes1)
    let k1 ← k.pack z i s 4#usize 0#usize
    let out1 ← alloc.vec.Vec.push out k1
    ok (cont (iter1, out1, planes1))

/-- [seed_engine::firm::tally::whole_k]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.whole_k_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (words : Slice Std.U64) (out : alloc.vec.Vec k.K)
  (planes : Array Std.U64 32#usize) (z : Array k.K 8#usize) (w : Std.Usize) :
  Result ((alloc.vec.Vec k.K) × (Array Std.U64 32#usize))
  := do
  loop
    (fun (iter1, out1, planes1) => firm.tally.whole_k_loop.body i words z w
      iter1 out1 planes1)
    (iter, out, planes)

/-- [seed_engine::firm::tally::whole_k]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.whole_k
  (e : small.Small) (count : Std.Usize) (words : Slice Std.U64) :
  Result (alloc.vec.Vec k.K)
  := do
  let out := alloc.vec.Vec.with_capacity k.K count
  let planes := Array.repeat 32#usize 0#u64
  let z ← k.K.powers e
  let i := Slice.len words
  let w ← i / e.m
  let (out1, planes1) ←
    firm.tally.whole_k_loop { start := 0#usize, «end» := count } e.m words out
      planes z w
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U64.Insts.ZeroizeDefaultIsZeroes) planes1
  ok out1

/-- [seed_engine::firm::tally::whole_f]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.whole_f_loop.body
  (residues : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec fq.F))
    (alloc.vec.Vec fq.F))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (f, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice fq.F) out
        i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut f)
    let i1 ← 11#usize * i
    let i2 ← i + 1#usize
    let i3 ← 11#usize * i2
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U32) residues { start := i1, «end» := i3 }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
    let a := to_slice_mut_back s2
    let out1 := index_mut_back a
    ok (cont (iter1, out1))

/-- [seed_engine::firm::tally::whole_f]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.whole_f_loop
  (iter : core.ops.range.Range Std.Usize) (residues : Slice Std.U32)
  (out : alloc.vec.Vec fq.F) :
  Result (alloc.vec.Vec fq.F)
  := do
  loop
    (fun (iter1, out1) => firm.tally.whole_f_loop.body residues iter1 out1)
    (iter, out)

/-- [seed_engine::firm::tally::whole_f]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.whole_f
  (count : Std.Usize) (residues : Slice Std.U32) :
  Result (alloc.vec.Vec fq.F)
  := do
  let out ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone fq.F.ZERO count
  firm.tally.whole_f_loop { start := 0#usize, «end» := count } residues out

/-- [seed_engine::firm::tally::whole]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.whole
  (terms1 : keys.Terms) (ring : program.Ring) (count : Std.Usize)
  (words : store.Data) :
  Result store.Data
  := do
  let b ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.K
  if b
  then
    let s ← keys.Terms.small terms1
    let s1 ← store.Data.words words
    let v ← firm.tally.whole_k s count s1
    ok (store.Data.K v)
  else
    let b1 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.F
    if b1
    then
      let s ← store.Data.residues words
      let v ← firm.tally.whole_f count s
      ok (store.Data.F v)
    else
      let b2 ← program.Ring.Insts.CoreCmpPartialEqRing.eq ring program.Ring.P26
      if b2
      then
        let s ← store.Data.residues words
        let v ← fp.elements s
        ok (store.Data.P v)
      else
        match ring with
        | program.Ring.Bit => ok words
        | program.Ring.Residue => ok words
        | program.Ring.K => ok words
        | program.Ring.F => ok words
        | program.Ring.Z _ => ok words
        | program.Ring.L _ =>
          let s ← keys.Terms.small terms1
          let s1 ← store.Data.wide words
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
          firm.sweep.packed s count v
        | program.Ring.P => ok words
        | program.Ring.Six => ok words
        | program.Ring.Short => ok words
        | program.Ring.P26 => ok words
        | program.Ring.Large => ok words
        | program.Ring.Large6 => ok words

/-- [seed_engine::firm::tally::put_k]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.put_k_loop.body
  (x : Slice k.K) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let k1 ← Slice.index_usize x i
    let out1 ← k.K.encode k1 out
    ok (cont (iter1, out1))

/-- [seed_engine::firm::tally::put_k]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.put_k_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice k.K) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.tally.put_k_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::tally::put_k]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.put_k
  (out : alloc.vec.Vec Std.U8) (x : Slice k.K) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  firm.tally.put_k_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::tally::put_f]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.put_f_loop.body
  (x : Slice fq.F) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let f ← Slice.index_usize x i
    let out1 ← wire.put_f out f
    ok (cont (iter1, out1))

/-- [seed_engine::firm::tally::put_f]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.put_f_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice fq.F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.tally.put_f_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::tally::put_f]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.put_f
  (out : alloc.vec.Vec Std.U8) (x : Slice fq.F) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  firm.tally.put_f_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::tally::put_p]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.put_p_loop.body
  (x : Slice fp.P) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let p ← Slice.index_usize x i
    let s ← lift (Array.to_slice p)
    let out1 ← wire.put_values out s 10#usize
    ok (cont (iter1, out1))

/-- [seed_engine::firm::tally::put_p]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.put_p_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice fp.P) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.tally.put_p_loop.body x iter1 out1)
    (iter, out)

/-- [seed_engine::firm::tally::put_p]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.put_p
  (out : alloc.vec.Vec Std.U8) (x : Slice fp.P) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  firm.tally.put_p_loop { start := 0#usize, «end» := i } out x

/-- [seed_engine::firm::tally::put_l]: loop body 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop_body]
def _root_.seed_engine.firm.tally.put_l_loop.body
  (x : Slice lam.Lam) (bits : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let l ← Slice.index_usize x i
    let s ← lift (Array.to_slice l)
    let out1 ← wire.put_wide out s bits
    ok (cont (iter1, out1))

/-- [seed_engine::firm::tally::put_l]: loop 0:
    Source: 'seed-engine/src/firm/tally.rs' -/
@[rust_loop]
def _root_.seed_engine.firm.tally.put_l_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : Slice lam.Lam) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => firm.tally.put_l_loop.body x bits iter1 out1)
    (iter, out)

/-- [seed_engine::firm::tally::put_l]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.put_l
  (out : alloc.vec.Vec Std.U8) (x : Slice lam.Lam) (bits : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  firm.tally.put_l_loop { start := 0#usize, «end» := i } out x bits

/-- [seed_engine::firm::tally::put]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.put
  (out : alloc.vec.Vec Std.U8) (x : store.Data) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let s ← store.Data.k x
  let out1 ← firm.tally.put_k out s
  let s1 ← store.Data.f x
  let out2 ← firm.tally.put_f out1 s1
  let s2 ← store.Data.p x
  firm.tally.put_p out2 s2

/-- [seed_engine::firm::tally::put_in]:
    Source: 'seed-engine/src/firm/tally.rs' -/
def _root_.seed_engine.firm.tally.put_in
  (out : alloc.vec.Vec Std.U8) (ring : program.Ring) (x : store.Data) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let out1 ← firm.tally.put out x
  match ring with
  | program.Ring.Bit => ok out1
  | program.Ring.Residue => ok out1
  | program.Ring.K => ok out1
  | program.Ring.F => ok out1
  | program.Ring.Z _ => ok out1
  | program.Ring.L _ =>
    let s ← store.Data.l x
    let i ← program.Ring.bytes ring 1#usize
    let i1 ← i / 32#usize
    firm.tally.put_l out1 s i1
  | program.Ring.P => ok out1
  | program.Ring.Six => ok out1
  | program.Ring.Short => ok out1
  | program.Ring.P26 => ok out1
  | program.Ring.Large => ok out1
  | program.Ring.Large6 => ok out1

end seed_engine
