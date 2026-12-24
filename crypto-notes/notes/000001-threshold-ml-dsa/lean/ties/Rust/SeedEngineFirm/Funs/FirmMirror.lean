-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngineFirm.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : seed_engine.Ext]

/-- [seed_engine::firm::mirror::zeros]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.zeros
  (ring : program.Ring) (count : Std.Usize) (m : Std.Usize) :
  Result store.Data
  := do
  match ring with
  | program.Ring.Bit =>
    let i ← core.num.Usize.div_ceil count 64#usize
    let i1 ← m * i
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
    ok (store.Data.Words v)
  | program.Ring.Residue =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    ok (store.Data.Residues v)
  | program.Ring.K =>
    let k1 ← k.K.Insts.CoreDefaultDefault.default
    let v ← alloc.vec.from_elem k.K.Insts.CoreCloneClone k1 count
    ok (store.Data.K v)
  | program.Ring.F =>
    let f ← fq.F.Insts.CoreDefaultDefault.default
    let v ← alloc.vec.from_elem fq.F.Insts.CoreCloneClone f count
    ok (store.Data.F v)
  | program.Ring.Z _ =>
    let i ← m * count
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    ok (store.Data.Wide v)
  | program.Ring.L _ =>
    let l ← lam.Lam.Insts.CoreDefaultDefault.default
    let v ← alloc.vec.from_elem lam.Lam.Insts.CoreCloneClone l count
    ok (store.Data.L v)
  | program.Ring.P =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    ok (store.Data.Residues v)
  | program.Ring.Six =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    ok (store.Data.Residues v)
  | program.Ring.Short =>
    let v ← alloc.vec.from_elem core.clone.CloneU32 0#u32 count
    ok (store.Data.Residues v)
  | program.Ring.P26 =>
    let p ← fp.P.Insts.CoreDefaultDefault.default
    let v ← alloc.vec.from_elem fp.P.Insts.CoreCloneClone p count
    ok (store.Data.P v)
  | program.Ring.Large =>
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 count
    ok (store.Data.Wide v)
  | program.Ring.Large6 =>
    let s ← large.Six.Insts.CoreDefaultDefault.default
    let v ← alloc.vec.from_elem large.Six.Insts.CoreCloneClone s count
    ok (store.Data.Large v)

/-- [seed_engine::firm::mirror::copy]:
    Source: 'seed-engine/src/firm/mirror.rs' -/
def _root_.seed_engine.firm.mirror.copy (x : store.Data) : Result store.Data := do
  match x with
  | store.Data.None => ok store.Data.None
  | store.Data.Words x1 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 x1
    ok (store.Data.Words v)
  | store.Data.Residues x1 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 x1
    ok (store.Data.Residues v)
  | store.Data.K x1 =>
    let v ← alloc.vec.CloneVec.clone k.K.Insts.CoreCloneClone x1
    ok (store.Data.K v)
  | store.Data.F x1 =>
    let v ← alloc.vec.CloneVec.clone fq.F.Insts.CoreCloneClone x1
    ok (store.Data.F v)
  | store.Data.Wide x1 =>
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU64 x1
    ok (store.Data.Wide v)
  | store.Data.L x1 =>
    let v ← alloc.vec.CloneVec.clone lam.Lam.Insts.CoreCloneClone x1
    ok (store.Data.L v)
  | store.Data.Six _ => ok store.Data.None
  | store.Data.P x1 =>
    let v ← alloc.vec.CloneVec.clone fp.P.Insts.CoreCloneClone x1
    ok (store.Data.P v)
  | store.Data.Large x1 =>
    let v ← alloc.vec.CloneVec.clone large.Six.Insts.CoreCloneClone x1
    ok (store.Data.Large v)

end seed_engine
