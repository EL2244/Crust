-- Written by code/translate.sh from the crate seed-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.SeedEngine.Types
import Rust.SeedEngine.Models
import Rust.SeedEngine.Ext
import Rust.SeedEngine.Funs.CoreSrcTuple
import Rust.SeedEngine.Funs.Hash
import Rust.SeedEngine.Funs.Program
import Rust.SeedEngine.Funs.SealedForm
import Rust.SeedEngine.Funs.Small
import Rust.SeedEngine.Funs.ZeroizeSrcLib
import Rust.Std.Extra.CountOnes
import Rust.Std.Extra.Dedup
import Rust.Std.Extra.FlattenedMut
import Rust.Std.Extra.SortUnstable
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace seed_engine

variable [X : Ext]

/-- [seed_engine::family::MOST]
    Source: 'seed-engine/src/family.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.family.MOST : Std.Usize := 26#usize

/-- [seed_engine::family::{impl core::clone::Clone for seed_engine::family::Family}::clone]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.Insts.CoreCloneClone.clone
  (self : family.Family) : Result family.Family := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.n)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.f)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.size)
  let i3 ← lift (core.clone.impls.CloneU32.clone self.signers)
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.sets
  let v1 ← alloc.vec.CloneVec.clone core.clone.CloneU32 self.signed
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.digest
  ok
    {
      n := i,
      f := i1,
      size := i2,
      signers := i3,
      sets := v,
      signed := v1,
      digest := a
    }

/-- Trait implementation: [seed_engine::family::{impl core::clone::Clone for seed_engine::family::Family}]
    Source: 'seed-engine/src/family.rs' -/
@[reducible]
def _root_.seed_engine.family.Family.Insts.CoreCloneClone : core.clone.Clone family.Family := {
  clone := family.Family.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::family::{impl core::marker::StructuralPartialEq for seed_engine::family::Family}]
    Source: 'seed-engine/src/family.rs' -/
@[reducible]
def _root_.seed_engine.family.Family.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq family.Family := {
}

/-- [seed_engine::family::{impl core::cmp::PartialEq<seed_engine::family::Family> for seed_engine::family::Family}::eq]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.Insts.CoreCmpPartialEqFamily.eq
  (self : family.Family) (other : family.Family) : Result Bool := do
  if self.n = other.n
  then
    if self.f = other.f
    then
      if self.size = other.size
      then
        if self.signers = other.signers
        then
          let b ←
            alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32
              self.sets other.sets
          if b
          then
            let b1 ←
              alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU32
                self.signed other.signed
            if b1
            then
              core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                self.digest other.digest
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::family::{impl core::cmp::PartialEq<seed_engine::family::Family> for seed_engine::family::Family}]
    Source: 'seed-engine/src/family.rs' -/
@[reducible]
impl_def family.Family.Insts.CoreCmpPartialEqFamily : core.cmp.PartialEq
  family.Family family.Family := {
  eq := family.Family.Insts.CoreCmpPartialEqFamily.eq
  ne := core.cmp.PartialEq.ne.trait_default
    family.Family.Insts.CoreCmpPartialEqFamily
}

/-- [seed_engine::family::{impl core::cmp::Eq for seed_engine::family::Family}::assert_fields_are_eq]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.Insts.CoreCmpEq.assert_fields_are_eq
  (self : family.Family) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::family::{impl core::cmp::Eq for seed_engine::family::Family}]
    Source: 'seed-engine/src/family.rs' -/
@[reducible]
def _root_.seed_engine.family.Family.Insts.CoreCmpEq : core.cmp.Eq family.Family := {
  partialEqInst := family.Family.Insts.CoreCmpPartialEqFamily
  assert_fields_are_eq := family.Family.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::family::double]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.double_loop.body
  (len : Std.Usize) (holder : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (part : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done part)
  | some a =>
    let i ← Array.index_usize part a
    let i1 ← 1#u32 <<< holder
    let i2 ← len + a
    let i3 ← lift (i ||| i1)
    let a1 ← Array.update part i2 i3
    ok (cont (iter1, a1))

/-- [seed_engine::family::double]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.double_loop
  (iter : core.ops.range.Range Std.Usize) (part : Array Std.U32 256#usize)
  (len : Std.Usize) (holder : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, part1) => family.double_loop.body len holder iter1 part1)
    (iter, part)

/-- [seed_engine::family::double]:
    Source: 'seed-engine/src/family.rs' -/
@[reducible]
def _root_.seed_engine.family.double
  (part : Array Std.U32 256#usize) (len : Std.Usize) (holder : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  family.double_loop { start := 0#usize, «end» := len } part len holder

/-- [seed_engine::family::by_places]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.by_places_loop.body
  (list : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Array (Array Std.U32 256#usize) 4#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 4#usize)) (Array (Array Std.U32 256#usize) 4#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← i / 8#usize
    let (a, index_mut_back) ← Array.index_mut_usize out i1
    let i2 ← i % 8#usize
    let i3 ← 1#usize <<< i2
    let i4 ← Slice.index_usize list i
    let a1 ← family.double a i3 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [seed_engine::family::by_places]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.by_places_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice Std.Usize)
  (out : Array (Array Std.U32 256#usize) 4#usize) :
  Result (Array (Array Std.U32 256#usize) 4#usize)
  := do
  loop
    (fun (iter1, out1) => family.by_places_loop.body list iter1 out1)
    (iter, out)

/-- [seed_engine::family::by_places]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.by_places
  (list : Slice Std.Usize) :
  Result (Array (Array Std.U32 256#usize) 4#usize)
  := do
  let a := Array.repeat 256#usize 0#u32
  let out := Array.repeat 4#usize a
  let i := Slice.len list
  family.by_places_loop { start := 0#usize, «end» := i } list out

/-- [seed_engine::family::{seed_engine::family::Covered}::new]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Covered.new
  (n : Std.Usize) (f : Std.Usize) : Result family.Covered := do
  let i ← 1#usize <<< n
  let i1 ← core.num.Usize.div_ceil i 64#usize
  let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i1
  let i2 ← n + 1#usize
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU32)
      (alloc.vec.Vec.new Std.U32) i2
  ok { f, bits := v, picks := v1, count := 0#usize }

/-- [seed_engine::family::{seed_engine::family::Covered}::has]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Covered.has
  (self : family.Covered) (set : Std.U32) : Result Bool := do
  let i ← lift (UScalar.cast .Usize set)
  let i1 ← i / 64#usize
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64)
      self.bits i1
  let i3 ← set % 64#u32
  let i4 ← i2 >>> i3
  let i5 ← lift (i4 &&& 1#u64)
  ok (i5 = 1#u64)

/-- [seed_engine::keys::sets]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.sets_loop.body
  (n : Std.Usize) (without : Std.U32) (out : alloc.vec.Vec Std.U32)
  (u : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec Std.U32) × Std.U64) (alloc.vec.Vec
    Std.U32))
  := do
  let i ← u >>> n
  if i = 0#u64
  then
    let i1 ← lift (UScalar.cast .U32 u)
    let i2 ← lift (i1 &&& without)
    let out1 ←
      if i2 = 0#u32
      then do
           let i3 ← lift (UScalar.cast .U32 u)
           alloc.vec.Vec.push out i3
      else ok out
    let i3 ← core.num.U64.wrapping_neg u
    let low ← lift (u &&& i3)
    let next ← u + low
    let i4 ← lift (u ^^^ next)
    let i5 ← i4 >>> 2#i32
    let i6 ← core.num.U64.trailing_zeros low
    let i7 ← i5 >>> i6
    let u1 ← lift (next ||| i7)
    ok (cont (out1, u1))
  else ok (done out)

/-- [seed_engine::keys::sets]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.sets_loop
  (n : Std.Usize) (without : Std.U32) (out : alloc.vec.Vec Std.U32)
  (u : Std.U64) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (out1, u1) => keys.sets_loop.body n without out1 u1)
    (out, u)

/-- [seed_engine::keys::sets]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.sets
  (n : Std.Usize) (f : Std.Usize) (without : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  let i ← 1#u64 <<< f
  let u ← i - 1#u64
  keys.sets_loop n without (alloc.vec.Vec.new Std.U32) u

/-- [seed_engine::family::{seed_engine::family::Covered}::add]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.Covered.add_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (list : alloc.vec.Vec Std.Usize)
  (table : Array (Array Std.U32 256#usize) 4#usize)
  (iter : core.ops.range.Range Std.Usize) (v1 : alloc.vec.Vec Std.U64)
  (i1 : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64) × Std.Usize) ((alloc.vec.Vec Std.U64) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v1, i1))
  | some i2 =>
    let i3 := alloc.vec.Vec.len list
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U32)) v i3
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v2 i2
    let p ← lift (UScalar.cast .Usize i4)
    let i5 ← lift (p &&& 255#usize)
    let a ← Array.index_usize table 0#usize
    let i6 ← Array.index_usize a i5
    let i7 ← p >>> 8#i32
    let i8 ← lift (i7 &&& 255#usize)
    let a1 ← Array.index_usize table 1#usize
    let i9 ← Array.index_usize a1 i8
    let i10 ← lift (i6 ||| i9)
    let i11 ← p >>> 16#i32
    let i12 ← lift (i11 &&& 255#usize)
    let a2 ← Array.index_usize table 2#usize
    let i13 ← Array.index_usize a2 i12
    let i14 ← lift (i10 ||| i13)
    let i15 ← p >>> 24#i32
    let a3 ← Array.index_usize table 3#usize
    let i16 ← Array.index_usize a3 i15
    let set ← lift (i14 ||| i16)
    let b ←
      family.Covered.has { f := i, bits := v1, picks := v, count := i1 } set
    let i17 ← lift (UScalar.cast_fromBool .Usize (¬ b))
    let i18 ← i1 + i17
    let i19 ← set % 64#u32
    let i20 ← 1#u64 <<< i19
    let i21 ← lift (UScalar.cast .Usize set)
    let i22 ← i21 / 64#usize
    let (i23, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64)
        v1 i22
    let i24 ← lift (i23 ||| i20)
    let v3 := index_mut_back i24
    ok (cont (iter1, v3, i18))

/-- [seed_engine::family::{seed_engine::family::Covered}::add]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.Covered.add_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec (alloc.vec.Vec Std.U32))
  (i1 : Std.Usize) (list : alloc.vec.Vec Std.Usize)
  (table : Array (Array Std.U32 256#usize) 4#usize) :
  Result ((alloc.vec.Vec Std.U64) × Std.Usize)
  := do
  loop
    (fun (iter1, v2, i2) => family.Covered.add_loop.body i v1 list table iter1
      v2 i2)
    (iter, v, i1)

/-- [seed_engine::family::{seed_engine::family::Covered}::add]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Covered.add
  (self : family.Covered) (member : Std.U32) : Result family.Covered := do
  let list ← program.members member
  let i := alloc.vec.Vec.len list
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) self.picks i
  let b ← alloc.vec.Vec.is_empty Global v
  let v1 ←
    if b
    then
      let i1 := alloc.vec.Vec.len list
      if i1 >= self.f
      then
        do
        let i2 := alloc.vec.Vec.len list
        let v2 ← keys.sets i2 self.f 0#u32
        let i3 := alloc.vec.Vec.len list
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (alloc.vec.Vec Std.U32)) self.picks i3
        ok (index_mut_back v2)
      else ok self.picks
    else ok self.picks
  let s := alloc.vec.Vec.deref list
  let table ← family.by_places s
  let i1 := alloc.vec.Vec.len list
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U32)) v1 i1
  let i2 := alloc.vec.Vec.len v2
  let (v3, i3) ←
    family.Covered.add_loop { start := 0#usize, «end» := i2 } self.f 
      self.bits v1 self.count list table
  ok { self with bits := v3, picks := v1, count := i3 }

/-- [seed_engine::family::choose]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.choose_loop.body
  (n : Std.Usize) (iter : core.ops.range.Range Std.U64) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← lift (UScalar.cast .U64 n)
    let i2 ← i1 - i
    let i3 ← out * i2
    let i4 ← i + 1#u64
    let out1 ← i3 / i4
    ok (cont (iter1, out1))

/-- [seed_engine::family::choose]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.choose_loop
  (iter : core.ops.range.Range Std.U64) (n : Std.Usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => family.choose_loop.body n iter1 out1)
    (iter, out)

/-- [seed_engine::family::choose]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.choose (n : Std.Usize) (f : Std.Usize) : Result Std.Usize := do
  let i ← lift (UScalar.cast .U64 f)
  let out ← family.choose_loop { start := 0#u64, «end» := i } n 1#u64
  ok (UScalar.cast .Usize out)

/-- [seed_engine::family::lowest]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.lowest_loop.body
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32 × Std.U32)
    Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let i ← core.num.U32.wrapping_neg set
    let i1 ← lift (set &&& i)
    let out1 ← lift (out ||| i1)
    let i2 ← lift (core.num.U32.wrapping_sub set 1#u32)
    let set1 ← lift (set &&& i2)
    ok (cont (iter1, set1, out1))

/-- [seed_engine::family::lowest]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.lowest_loop
  (iter : core.ops.range.Range Std.Usize) (set : Std.U32) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, set1, out1) => family.lowest_loop.body iter1 set1 out1)
    (iter, set, out)

/-- [seed_engine::family::lowest]:
    Source: 'seed-engine/src/family.rs' -/
@[reducible]
def _root_.seed_engine.family.lowest (set : Std.U32) (count : Std.Usize) : Result Std.U32 := do
  family.lowest_loop { start := 0#usize, «end» := count } set 0#u32

/-- [seed_engine::family::image]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.image_loop.body
  (map : Slice Std.Usize) (list : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        list i
    let i2 ← Slice.index_usize map i1
    let i3 ← 1#u32 <<< i2
    let out1 ← lift (out ||| i3)
    ok (cont (iter1, out1))

/-- [seed_engine::family::image]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.image_loop
  (iter : core.ops.range.Range Std.Usize) (map : Slice Std.Usize)
  (list : alloc.vec.Vec Std.Usize) (out : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, out1) => family.image_loop.body map list iter1 out1)
    (iter, out)

/-- [seed_engine::family::image]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.image (set : Std.U32) (map : Slice Std.Usize) : Result Std.U32 := do
  let list ← program.members set
  let i := alloc.vec.Vec.len list
  family.image_loop { start := 0#usize, «end» := i } map list 0#u32

/-- [seed_engine::family::wide]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.wide (n : Std.Usize) (d : Std.Usize) : Result Std.Usize := do
  let i ← n - 1#usize
  let i1 ← i - d
  let i2 ← 2#usize * d
  if i1 < i2
  then let i3 ← n - 1#usize
       i3 - d
  else 2#usize * d

/-- [seed_engine::family::rising]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.rising_loop.body
  (n : Std.Usize) (d : Std.Usize) (sets : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some i =>
    let i1 ← Slice.index_usize sets i
    let i2 ← i1 >>> n
    let b : Bool ←
      if i2 = 0#u32
      then
        do
        let i3 ← Slice.index_usize sets i
        let i4 ← core.num.U32.count_ones i3
        let i5 ← lift (UScalar.cast .Usize i4)
        ok (i5 = d)
      else ok false
    let b1 : Bool ←
      if i = 0#usize
      then ok true
      else
        do
        let i3 ← i - 1#usize
        let i4 ← Slice.index_usize sets i3
        let i5 ← Slice.index_usize sets i
        ok (i4 < i5)
    ok (cont (iter1, (good && b) && b1))

/-- [seed_engine::family::rising]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.rising_loop
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (d : Std.Usize)
  (sets : Slice Std.U32) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => family.rising_loop.body n d sets iter1 good1)
    (iter, good)

/-- [seed_engine::family::rising]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.rising
  (n : Std.Usize) (d : Std.Usize) (sets : Slice Std.U32) : Result Bool := do
  let i := Slice.len sets
  family.rising_loop { start := 0#usize, «end» := i } n d sets true

/-- [seed_engine::family::picked]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.picked_loop.body
  (t : Std.Usize) (helpers : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (covered : family.Covered)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × family.Covered ×
    (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) × family.Covered))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, covered))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out i
    let i2 ← lift (UScalar.cast .U64 i1)
    let i3 ← i2 + 1#u64
    let mix ← lift (core.num.U64.wrapping_mul i3 11400714819323198485#u64)
    let i4 ← mix >>> 32#i32
    let i5 ← lift (mix ^^^ i4)
    let mix1 ← lift (core.num.U64.wrapping_mul i5 15485907386658061715#u64)
    let i6 ← mix1 >>> 32#i32
    let i7 := alloc.vec.Vec.len helpers
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← i6 % i8
    let i10 ← lift (UScalar.cast .Usize i9)
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        helpers i10
    let i12 ← i11 <<< t
    let (i13, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32)
        out i
    let i14 ← lift (i13 ||| i12)
    let out1 := index_mut_back i14
    let i15 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) out1
        i
    let covered1 ← family.Covered.add covered i15
    ok (cont (iter1, covered1, out1))

/-- [seed_engine::family::picked]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.picked_loop
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (covered : family.Covered) (helpers : alloc.vec.Vec Std.U32)
  (out : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × family.Covered)
  := do
  loop
    (fun (iter1, covered1, out1) => family.picked_loop.body t helpers iter1
      covered1 out1)
    (iter, covered, out)

/-- [seed_engine::family::picked]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.picked
  (t : (Std.Usize × Std.Usize × Std.Usize)) (covered : family.Covered) :
  Result ((alloc.vec.Vec Std.U32) × family.Covered)
  := do
  let (n, t1, size) := t
  let i ← size - covered.f
  let i1 ← n - t1
  let beside ← if i < i1
               then size - covered.f
               else n - t1
  let i2 ← n - t1
  let helpers ← keys.sets i2 beside 0#u32
  let out ← keys.sets t1 covered.f 0#u32
  let i3 := alloc.vec.Vec.len out
  family.picked_loop { start := 0#usize, «end» := i3 } t1 covered helpers out

/-- [seed_engine::family::fill]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.fill_loop.body
  (size : Std.Usize) (low : Std.U32) (high : Std.U32) (f : Std.Usize)
  (every : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (covered : family.Covered) (all : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × family.Covered ×
    (alloc.vec.Vec Std.U32)) (family.Covered × (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (covered, all))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) every
        i
    let b ← family.Covered.has covered i1
    if b
    then ok (cont (iter1, covered, all))
    else
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          every i
      let i3 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
          every i
      let i4 ← lift (~~~ i3)
      let i5 ← lift (high &&& i4)
      let i6 ← size - f
      let i7 ← family.lowest i5 i6
      let set ← lift (i2 ||| i7)
      let i8 ← core.num.U32.count_ones set
      let i9 ← lift (UScalar.cast .Usize i8)
      let room ← size - i9
      let i10 ← lift (set &&& low)
      let i11 ← core.num.U32.count_ones i10
      let i12 ← lift (UScalar.cast .Usize i11)
      let more ← f - i12
      let i13 ← lift (~~~ set)
      let i14 ← lift (low &&& i13)
      if room < more
      then
        let i15 ← family.lowest i14 room
        let i16 ← lift (set ||| i15)
        let all1 ← alloc.vec.Vec.push all i16
        let i17 := alloc.vec.Vec.len all1
        let i18 ← i17 - 1#usize
        let i19 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            all1 i18
        let covered1 ← family.Covered.add covered i19
        ok (cont (iter1, covered1, all1))
      else
        let i15 ← family.lowest i14 more
        let i16 ← lift (set ||| i15)
        let all1 ← alloc.vec.Vec.push all i16
        let i17 := alloc.vec.Vec.len all1
        let i18 ← i17 - 1#usize
        let i19 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            all1 i18
        let covered1 ← family.Covered.add covered i19
        ok (cont (iter1, covered1, all1))

/-- [seed_engine::family::fill]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.fill_loop
  (iter : core.ops.range.Range Std.Usize) (size : Std.Usize)
  (covered : family.Covered) (all : alloc.vec.Vec Std.U32) (low : Std.U32)
  (high : Std.U32) (f : Std.Usize) (every : alloc.vec.Vec Std.U32) :
  Result (family.Covered × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, covered1, all1) => family.fill_loop.body size low high f every
      iter1 covered1 all1)
    (iter, covered, all)

/-- [seed_engine::family::fill]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.fill
  (t : (Std.Usize × Std.Usize × Std.Usize)) (covered : family.Covered)
  (all : alloc.vec.Vec Std.U32) :
  Result (family.Covered × (alloc.vec.Vec Std.U32))
  := do
  let (n, t1, size) := t
  let i ← 1#u32 <<< t1
  let low ← i - 1#u32
  let i1 ← 1#u32 <<< n
  let i2 ← i1 - 1#u32
  let i3 ← 1#u32 <<< t1
  let i4 ← i3 - 1#u32
  let high ← lift (i2 ^^^ i4)
  let every ← keys.sets n covered.f 0#u32
  let i5 := alloc.vec.Vec.len every
  family.fill_loop { start := 0#usize, «end» := i5 } size covered all low high
    covered.f every

/-- [seed_engine::family::{seed_engine::family::Family}::named]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.Family.named_loop.body
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let i1 := alloc.vec.Vec.len v
    let set ←
      if i < i1
      then
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i
      else
        do
        let i2 := alloc.vec.Vec.len v
        let i3 ← i - i2
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v1
          i3
    let a ← lift (core.num.U32.to_le_bytes set)
    let s ← lift (Array.to_slice a)
    let all1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 all s
    ok (cont (iter1, all1))

/-- [seed_engine::family::{seed_engine::family::Family}::named]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.Family.named_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.U32)
  (v1 : alloc.vec.Vec Std.U32) (all : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, all1) => family.Family.named_loop.body v v1 iter1 all1)
    (iter, all)

/-- [seed_engine::family::{seed_engine::family::Family}::named]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.named (self : family.Family) : Result family.Family := do
  let i ← lift (UScalar.cast .U8 self.n)
  let i1 ← lift (UScalar.cast .U8 self.f)
  let i2 ← lift (UScalar.cast .U8 self.size)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i, i1, i2 ] : Array Std.U8
      3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let a ← lift (core.num.U32.to_le_bytes self.signers)
  let s ← lift (Array.to_slice a)
  let ret1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s
  let i3 := alloc.vec.Vec.len self.sets
  let i4 ← lift (UScalar.cast .U32 i3)
  let a1 ← lift (core.num.U32.to_le_bytes i4)
  let s1 ← lift (Array.to_slice a1)
  let ret2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret1 s1
  let i5 := alloc.vec.Vec.len self.sets
  let i6 := alloc.vec.Vec.len self.signed
  let i7 ← i5 + i6
  let all ←
    family.Family.named_loop { start := 0#usize, «end» := i7 } self.sets
      self.signed ret2
  let s2 := alloc.vec.Vec.deref all
  let s3 ← lift (Array.to_slice (Array.make 1#usize [ s2 ]))
  let a2 ← hash.digest (Rust.toStr "seed-engine/family") s3
  ok { self with digest := a2 }

/-- [seed_engine::keys::MOST_SEEDS]
    Source: 'seed-engine/src/keys.rs' -/
@[global_simps, irreducible]
def _root_.seed_engine.keys.MOST_SEEDS : Result Std.Usize := 1#usize <<< 22#i32

/-- [seed_engine::family::{seed_engine::family::Family}::covering]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.Family.covering_loop.body
  (sets : Slice Std.U32) (iter : core.ops.range.Range Std.Usize)
  (covered : family.Covered) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × family.Covered)
    family.Covered)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done covered)
  | some i =>
    let i1 ← Slice.index_usize sets i
    let covered1 ← family.Covered.add covered i1
    ok (cont (iter1, covered1))

/-- [seed_engine::family::{seed_engine::family::Family}::covering]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.Family.covering_loop
  (iter : core.ops.range.Range Std.Usize) (sets : Slice Std.U32)
  (covered : family.Covered) :
  Result family.Covered
  := do
  loop
    (fun (iter1, covered1) => family.Family.covering_loop.body sets iter1
      covered1)
    (iter, covered)

/-- [seed_engine::family::{seed_engine::family::Family}::covering]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.covering
  (n : Std.Usize) (f : Std.Usize) (d : Std.Usize) (sets : Slice Std.U32) :
  Result (Option family.Family)
  := do
  let sizes : Bool ←
    if n <= family.MOST
    then
      if 1#usize <= f
      then
        if f <= d
        then if d < n
             then do
                  let i ← 2#usize * d
                  ok (i < n)
             else ok false
        else ok false
      else ok false
    else ok false
  if sizes
  then
    let i := Slice.len sets
    let i1 ← keys.MOST_SEEDS
    if i > i1
    then ok none
    else
      let b ← family.rising n d sets
      if b
      then
        let covered ← family.Covered.new n f
        let i2 := Slice.len sets
        let covered1 ←
          family.Family.covering_loop { start := 0#usize, «end» := i2 } sets
            covered
        let sets1 ← alloc.slice.Slice.to_vec core.clone.CloneU32 sets
        let digest := Array.repeat 64#usize 0#u8
        let i3 ← family.choose n f
        if covered1.count = i3
        then
          let f1 ←
            family.Family.named
              {
                n,
                f,
                size := d,
                signers := 0#u32,
                sets := sets1,
                signed := (alloc.vec.Vec.new Std.U32),
                digest
              }
          ok (some f1)
        else ok none
      else ok none
  else ok none

/-- [seed_engine::family::{seed_engine::family::Family}::for_signers]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.Family.for_signers_loop0.body
  (f : Std.Usize) (low : Std.U32) (all : alloc.vec.Vec Std.U32)
  (map : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Std.U32 × Std.U32))) (alloc.vec.Vec (Std.U32 × Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all i
    let i2 ← lift (~~~ i1)
    let i3 ← lift (low &&& i2)
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all i
    let i5 ← lift (i4 &&& low)
    let i6 ← core.num.U32.count_ones i5
    let i7 ← lift (UScalar.cast .Usize i6)
    let i8 ← f - i7
    let fill ← family.lowest i3 i8
    let i9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all i
    let s := alloc.vec.Vec.deref map
    let i10 ← family.image i9 s
    let i11 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) all i
    let i12 ← lift (i11 &&& low)
    let i13 ← lift (i12 ||| fill)
    let s1 := alloc.vec.Vec.deref map
    let i14 ← family.image i13 s1
    let pairs1 ← alloc.vec.Vec.push pairs (i10, i14)
    ok (cont (iter1, pairs1))

/-- [seed_engine::family::{seed_engine::family::Family}::for_signers]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.Family.for_signers_loop0
  (iter : core.ops.range.Range Std.Usize) (f : Std.Usize) (low : Std.U32)
  (all : alloc.vec.Vec Std.U32) (map : alloc.vec.Vec Std.Usize)
  (pairs : alloc.vec.Vec (Std.U32 × Std.U32)) :
  Result (alloc.vec.Vec (Std.U32 × Std.U32))
  := do
  loop
    (fun (iter1, pairs1) => family.Family.for_signers_loop0.body f low all map
      iter1 pairs1)
    (iter, pairs)

/-- [seed_engine::family::{seed_engine::family::Family}::for_signers]: loop body 1:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.Family.for_signers_loop1.body
  (pairs : alloc.vec.Vec (Std.U32 × Std.U32))
  (iter : core.ops.range.Range Std.Usize) (sets : alloc.vec.Vec Std.U32)
  (signed : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sets, signed))
  | some i =>
    let (i1, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) pairs i
    let sets1 ← alloc.vec.Vec.push sets i1
    let (_, i2) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Std.U32 ×
        Std.U32)) pairs i
    let signed1 ← alloc.vec.Vec.push signed i2
    ok (cont (iter1, sets1, signed1))

/-- [seed_engine::family::{seed_engine::family::Family}::for_signers]: loop 1:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.Family.for_signers_loop1
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Std.U32 × Std.U32)) (sets : alloc.vec.Vec Std.U32)
  (signed : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, sets1, signed1) => family.Family.for_signers_loop1.body pairs
      iter1 sets1 signed1)
    (iter, sets, signed)

/-- [seed_engine::family::{seed_engine::family::Family}::for_signers]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.for_signers
  (n : Std.Usize) (f : Std.Usize) (d : Std.Usize) (signers : Std.U32) :
  Result (Option family.Family)
  := do
  let i ← core.num.U32.count_ones signers
  let t ← lift (UScalar.cast .Usize i)
  let sizes : Bool ←
    if n <= family.MOST
    then
      if 1#usize <= f
      then if f < d
           then ok (d < n)
           else ok false
      else ok false
    else ok false
  if sizes
  then
    let i1 ← 2#usize * d
    if i1 >= n
    then ok none
    else
      let i2 ← signers >>> n
      if i2 != 0#u32
      then ok none
      else
        let i3 ← 2#usize * f
        if t <= i3
        then ok none
        else
          let i4 ← 2#usize * d
          if t > i4
          then ok none
          else
            let size ← family.wide n d
            let i5 ← 1#u32 <<< t
            let low ← i5 - 1#u32
            let covered ← family.Covered.new n f
            let (all, covered1) ← family.picked (n, t, size) covered
            let (_, all1) ← family.fill (n, t, size) covered1 all
            let map ← program.members signers
            let i6 ← 1#u32 <<< n
            let i7 ← i6 - 1#u32
            let i8 ← lift (~~~ signers)
            let i9 ← lift (i7 &&& i8)
            let v ← program.members i9
            let s := alloc.vec.Vec.deref v
            let map1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneUsize map s
            let i10 := alloc.vec.Vec.len all1
            let pairs := alloc.vec.Vec.with_capacity (Std.U32 × Std.U32) i10
            let i11 := alloc.vec.Vec.len all1
            let pairs1 ←
              family.Family.for_signers_loop0
                { start := 0#usize, «end» := i11 } f low all1 map1 pairs
            let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut pairs1)
            let s2 ←
              core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd
                core.cmp.OrdU32 core.cmp.OrdU32) s1
            let pairs2 := deref_mut_back s2
            let i12 := alloc.vec.Vec.len pairs2
            let sets := alloc.vec.Vec.with_capacity Std.U32 i12
            let i13 := alloc.vec.Vec.len pairs2
            let signed := alloc.vec.Vec.with_capacity Std.U32 i13
            let i14 := alloc.vec.Vec.len pairs2
            let (sets1, signed1) ←
              family.Family.for_signers_loop1
                { start := 0#usize, «end» := i14 } pairs2 sets signed
            let a := Array.repeat 64#usize 0#u8
            let f1 ←
              family.Family.named
                {
                  n,
                  f,
                  size,
                  signers,
                  sets := sets1,
                  signed := signed1,
                  digest := a
                }
            ok (some f1)
  else ok none

/-- [seed_engine::family::{seed_engine::family::Family}::sets]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.impl.sets
  (self : family.Family) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.sets)

/-- [seed_engine::family::{seed_engine::family::Family}::cheaters]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.cheaters (self : family.Family) : Result Std.Usize := do
  ok self.f

/-- [seed_engine::family::{seed_engine::family::Family}::size]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.impl.size (self : family.Family) : Result Std.Usize := do
  ok self.size

/-- [seed_engine::family::{seed_engine::family::Family}::signers]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.impl.signers (self : family.Family) : Result Std.U32 := do
  ok self.signers

/-- [seed_engine::family::{seed_engine::family::Family}::digest]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.impl.digest
  (self : family.Family) : Result (Array Std.U8 64#usize) := do
  ok self.digest

/-- [seed_engine::keys::{seed_engine::keys::Terms}::seeds]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Terms.seeds_loop.body
  (i : Std.Usize) (iter : core.ops.range.Range Std.U64) (out : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.U64) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepU64 iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let i2 ← lift (UScalar.cast .U64 i)
    let i3 ← i2 - 1#u64
    let i4 ← i3 - i1
    let i5 ← out * i4
    let i6 ← i1 + 1#u64
    let out1 ← i5 / i6
    ok (cont (iter1, out1))

/-- [seed_engine::keys::{seed_engine::keys::Terms}::seeds]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Terms.seeds_loop
  (iter : core.ops.range.Range Std.U64) (i : Std.Usize) (out : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, out1) => keys.Terms.seeds_loop.body i iter1 out1)
    (iter, out)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::seeds]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.seeds (self : keys.Terms) : Result Std.Usize := do
  let i ← lift (UScalar.cast .U64 self.f)
  let out ← keys.Terms.seeds_loop { start := 0#u64, «end» := i } self.n 1#u64
  ok (UScalar.cast .Usize out)

/-- [seed_engine::keys::MOST]
    Source: 'seed-engine/src/keys.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.keys.MOST : Std.Usize := 31#usize

/-- [seed_engine::keys::{seed_engine::keys::Terms}::valid]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.valid (self : keys.Terms) : Result Bool := do
  let sizes : Bool ←
    if 1#usize <= self.f
    then
      if self.f < keys.MOST
      then
        do
        let i ← 2#usize * self.f
        if i < self.n
        then
          if self.n <= keys.MOST
          then
            let i1 ← keys.Terms.seeds self
            let i2 ← keys.MOST_SEEDS
            ok (i1 <= i2)
          else ok false
        else ok false
      else ok false
    else ok false
  if sizes
  then
    if 1#usize <= self.slots
    then
      let i ← self.f + 1#usize
      if self.slots <= i
      then let i1 ← 2#usize * self.f
           let i2 ← i1 + self.slots
           ok (i2 <= self.n)
      else ok false
    else ok false
  else ok false

/-- [seed_engine::family::{seed_engine::family::Family}::fits]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.fits
  (self : family.Family) (terms1 : keys.Terms) : Result Bool := do
  let b ← keys.Terms.valid terms1
  if b
  then
    if terms1.n != self.n
    then ok false
    else
      let i ← core.num.U32.count_ones self.signers
      let t ← lift (UScalar.cast .Usize i)
      if t = 0#usize
      then ok (self.size = terms1.f)
      else
        let i1 ← 2#usize * terms1.f
        if t <= i1
        then let i2 ← family.wide self.n terms1.f
             ok (self.size = i2)
        else ok false
  else ok false

/-- [seed_engine::family::{seed_engine::family::Family}::held]: loop body 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop_body]
def _root_.seed_engine.family.Family.held_loop.body
  (i : Std.U32) (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32)
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sets : alloc.vec.Vec Std.U32) (signed : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32) × (alloc.vec.Vec Std.U32)) ((alloc.vec.Vec Std.U32) ×
    (alloc.vec.Vec Std.U32)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sets, signed))
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v i1
    let i3 ← i2 >>> me
    let i4 ← lift (i3 &&& 1#u32)
    if i4 = 0#u32
    then
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) v
          i1
      let sets1 ← alloc.vec.Vec.push sets i5
      if i != 0#u32
      then
        let i6 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
            v1 i1
        let signed1 ← alloc.vec.Vec.push signed i6
        ok (cont (iter1, sets1, signed1))
      else ok (cont (iter1, sets1, signed))
    else ok (cont (iter1, sets, signed))

/-- [seed_engine::family::{seed_engine::family::Family}::held]: loop 0:
    Source: 'seed-engine/src/family.rs' -/
@[rust_loop]
def _root_.seed_engine.family.Family.held_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.U32)
  (v : alloc.vec.Vec Std.U32) (v1 : alloc.vec.Vec Std.U32) (me : Std.Usize)
  (sets : alloc.vec.Vec Std.U32) (signed : alloc.vec.Vec Std.U32) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  loop
    (fun (iter1, sets1, signed1) => family.Family.held_loop.body i v v1 me
      iter1 sets1 signed1)
    (iter, sets, signed)

/-- [seed_engine::family::{seed_engine::family::Family}::held]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.held
  (self : family.Family) (me : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32))
  := do
  let i := alloc.vec.Vec.len self.sets
  family.Family.held_loop { start := 0#usize, «end» := i } self.signers
    self.sets self.signed me (alloc.vec.Vec.new Std.U32) (alloc.vec.Vec.new
    Std.U32)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop body 2:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Terms.covers_beside_loop0_loop0_loop0.body
  (g : Std.Usize) (first : Std.Usize) (picks : alloc.vec.Vec Std.U32)
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize) (anchor : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done anchor)
  | some b =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) picks
        i
    let i2 ← i1 >>> b
    let i3 ← lift (i2 &&& 1#u32)
    let i4 ← g * b
    let i5 ← first + i4
    let i6 ← i3 <<< i5
    let anchor1 ← lift (anchor ||| i6)
    ok (cont (iter1, anchor1))

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop 2:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Terms.covers_beside_loop0_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (g : Std.Usize) (first : Std.Usize)
  (picks : alloc.vec.Vec Std.U32) (i : Std.Usize) (anchor : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, anchor1) => keys.Terms.covers_beside_loop0_loop0_loop0.body g
      first picks i iter1 anchor1)
    (iter, anchor)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop body 3:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Terms.covers_beside_loop0_loop0_loop1.body
  (anchor : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← anchor >>> j
    let i1 ← lift (i &&& 1#u32)
    if i1 = 0#u32
    then
      let i2 ← 1#u32 <<< j
      let i3 ← lift (anchor ||| i2)
      let out1 ← alloc.vec.Vec.push out i3
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop 3:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Terms.covers_beside_loop0_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32)
  (anchor : Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keys.Terms.covers_beside_loop0_loop0_loop1.body
      anchor iter1 out1)
    (iter, out)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop body 1:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Terms.covers_beside_loop0_loop0.body
  (i : Std.Usize) (g : Std.Usize) (first : Std.Usize) (size : Std.Usize)
  (picks : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i1 =>
    let anchor ←
      keys.Terms.covers_beside_loop0_loop0_loop0
        { start := 0#usize, «end» := size } g first picks i1 0#u32
    let out1 ←
      keys.Terms.covers_beside_loop0_loop0_loop1
        { start := 0#usize, «end» := i } out anchor
    ok (cont (iter1, out1))

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop 1:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Terms.covers_beside_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (out : alloc.vec.Vec Std.U32) (g : Std.Usize) (first : Std.Usize)
  (size : Std.Usize) (picks : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keys.Terms.covers_beside_loop0_loop0.body i g first
      size picks iter1 out1)
    (iter, out)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Terms.covers_beside_loop0.body
  (self : keys.Terms) (i : Std.Usize) (f : Std.Usize) (g : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some first =>
    let i1 ← self.slots - 1#usize
    let i2 ← g * i1
    let i3 ← f + i2
    let i4 ← i3 + 1#usize
    let i5 ← i4 - first
    let size ← core.num.Usize.div_ceil i5 g
    let picks ←
      if size < self.slots
      then ok (alloc.vec.Vec.new Std.U32)
      else keys.sets size self.slots 0#u32
    let i6 := alloc.vec.Vec.len picks
    let out1 ←
      keys.Terms.covers_beside_loop0_loop0 { start := 0#usize, «end» := i6 } i
        out g first size picks
    ok (cont (iter1, out1))

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Terms.covers_beside_loop0
  (self : keys.Terms) (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (f : Std.Usize) (out : alloc.vec.Vec Std.U32) (g : Std.Usize) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keys.Terms.covers_beside_loop0.body self i f g iter1
      out1)
    (iter, out)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_beside]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.covers_beside
  (self : keys.Terms) (f : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  if self.slots < 2#usize
  then ok (alloc.vec.Vec.new Std.U32)
  else
    let i ← self.n - f
    let i1 ← i - 1#usize
    let i2 ← self.slots - 1#usize
    let g ← i1 / i2
    let out ←
      keys.Terms.covers_beside_loop0 self { start := 0#usize, «end» := g }
        self.n f (alloc.vec.Vec.new Std.U32) g
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
    let s1 ← core.slice.Slice.sort_unstable core.cmp.OrdU32 s
    let out1 := deref_mut_back s1
    alloc.vec.Vec.dedup Global core.cmp.PartialEqU32 out1

/-- [seed_engine::family::{seed_engine::family::Family}::covers]:
    Source: 'seed-engine/src/family.rs' -/
def _root_.seed_engine.family.Family.covers
  (self : family.Family) (terms1 : keys.Terms) :
  Result (alloc.vec.Vec Std.U32)
  := do
  if self.signers = 0#u32
  then keys.Terms.covers_beside terms1 self.f
  else ok (alloc.vec.Vec.new Std.U32)

/-- [seed_engine::keys::VERSION]
    Source: 'seed-engine/src/keys.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.keys.VERSION : Std.U8 := 1#u8

/-- [seed_engine::keys::version]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.version : Result Std.U8 := do
  ok keys.VERSION

/-- [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Long}::clone]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Long.Insts.CoreCloneClone.clone
  (self : keys.Long) : Result keys.Long := do
  ok self

/-- Trait implementation: [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Long}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Long.Insts.CoreCloneClone : core.clone.Clone keys.Long := {
  clone := keys.Long.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::keys::{impl core::marker::Copy for seed_engine::keys::Long}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Long.Insts.CoreMarkerCopy : core.marker.Copy keys.Long := {
  cloneInst := keys.Long.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::keys::{impl core::marker::StructuralPartialEq for seed_engine::keys::Long}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Long.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keys.Long := {
}

/-- [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Long> for seed_engine::keys::Long}::eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Long.Insts.CoreCmpPartialEqLong.eq
  (self : keys.Long) (other : keys.Long) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Long> for seed_engine::keys::Long}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
impl_def keys.Long.Insts.CoreCmpPartialEqLong : core.cmp.PartialEq keys.Long
  keys.Long := {
  eq := keys.Long.Insts.CoreCmpPartialEqLong.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keys.Long.Insts.CoreCmpPartialEqLong
}

/-- [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Long}::assert_fields_are_eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Long.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keys.Long) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Long}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Long.Insts.CoreCmpEq : core.cmp.Eq keys.Long := {
  partialEqInst := keys.Long.Insts.CoreCmpPartialEqLong
  assert_fields_are_eq := keys.Long.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Terms}::clone]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.Insts.CoreCloneClone.clone
  (self : keys.Terms) : Result keys.Terms := do
  ok self

/-- Trait implementation: [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Terms}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Terms.Insts.CoreCloneClone : core.clone.Clone keys.Terms := {
  clone := keys.Terms.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::keys::{impl core::marker::Copy for seed_engine::keys::Terms}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Terms.Insts.CoreMarkerCopy : core.marker.Copy keys.Terms := {
  cloneInst := keys.Terms.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::keys::{impl core::marker::StructuralPartialEq for seed_engine::keys::Terms}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Terms.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keys.Terms := {
}

/-- [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Terms> for seed_engine::keys::Terms}::eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.Insts.CoreCmpPartialEqTerms.eq
  (self : keys.Terms) (other : keys.Terms) : Result Bool := do
  if self.n = other.n
  then
    if self.f = other.f
    then
      let b ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.holders
          other.holders
      if b
      then
        let b1 ← keys.Long.Insts.CoreCmpPartialEqLong.eq self.long other.long
        if b1
        then ok (self.slots = other.slots)
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Terms> for seed_engine::keys::Terms}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
impl_def keys.Terms.Insts.CoreCmpPartialEqTerms : core.cmp.PartialEq keys.Terms
  keys.Terms := {
  eq := keys.Terms.Insts.CoreCmpPartialEqTerms.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keys.Terms.Insts.CoreCmpPartialEqTerms
}

/-- [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Terms}::assert_fields_are_eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keys.Terms) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Terms}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Terms.Insts.CoreCmpEq : core.cmp.Eq keys.Terms := {
  partialEqInst := keys.Terms.Insts.CoreCmpPartialEqTerms
  assert_fields_are_eq := keys.Terms.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::keys::{seed_engine::keys::Terms}::small]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.small (self : keys.Terms) : Result small.Small := do
  let i ← self.n + self.slots
  let i1 ← i - 1#usize
  small.Small.of i1

/-- [seed_engine::keys::{seed_engine::keys::Terms}::slot]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.slot (self : keys.Terms) (s : Std.Usize) : Result Std.U8 := do
  if s = 0#usize
  then ok 0#u8
  else let i ← self.n + s
       ok (UScalar.cast .U8 i)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.covers
  (self : keys.Terms) : Result (alloc.vec.Vec Std.U32) := do
  keys.Terms.covers_beside self self.f

/-- [seed_engine::keys::with]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.with_loop.body
  (all : Slice Std.U32) (me : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize all i
    let i2 ← i1 >>> me
    let i3 ← lift (i2 &&& 1#u32)
    if i3 = 1#u32
    then
      let i4 ← Slice.index_usize all i
      let out1 ← alloc.vec.Vec.push out i4
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::keys::with]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.with_loop
  (iter : core.ops.range.Range Std.Usize) (all : Slice Std.U32)
  (me : Std.Usize) (out : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, out1) => keys.with_loop.body all me iter1 out1)
    (iter, out)

/-- [seed_engine::keys::with]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.with
  (all : Slice Std.U32) (me : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let i := Slice.len all
  keys.with_loop { start := 0#usize, «end» := i } all me (alloc.vec.Vec.new
    Std.U32)

/-- [seed_engine::keys::{seed_engine::keys::Terms}::covers_of]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.covers_of
  (self : keys.Terms) (me : Std.Usize) : Result (alloc.vec.Vec Std.U32) := do
  let v ← keys.Terms.covers self
  let s := alloc.vec.Vec.deref v
  keys.with s me

/-- [seed_engine::keys::{seed_engine::keys::Terms}::encode]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Terms.encode (self : keys.Terms) : Result (alloc.vec.Vec Std.U8) := do
  let i ← lift (UScalar.cast .U8 self.n)
  let i1 ← lift (UScalar.cast .U8 self.f)
  let i2 ← keys.version
  let i3 ← i2 - 1#u8
  let i4 ← i3 <<< 4#i32
  let i5 ← lift (i1 ||| i4)
  let b ← keys.Long.Insts.CoreCmpPartialEqLong.eq self.long keys.Long.Keccak
  let i6 ← lift (UScalar.cast_fromBool .U8 b)
  let i7 ← lift (UScalar.cast .U8 self.slots)
  let i8 ← lift (core.num.U8.wrapping_sub i7 1#u8)
  let i9 ← i8 <<< 1#i32
  let i10 ← lift (i6 ||| i9)
  let y ←
    lift (Std.Array.to_slice (Array.make 3#usize [ i, i5, i10 ] : Array Std.U8
      3#usize))
  let ret := alloc.slice.Slice.into_vec y
  let s ← lift (Array.to_slice self.holders)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 ret s

/-- [seed_engine::keys::lists]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.lists
  (terms1 : keys.Terms) (family1 : Option family.Family) (me : Std.Usize) :
  Result ((alloc.vec.Vec Std.U32) × (alloc.vec.Vec Std.U32) × keys.Tag)
  := do
  match family1 with
  | none =>
    let i ← 1#u32 <<< me
    let v ← keys.sets terms1.n terms1.f i
    let v1 ← keys.Terms.covers_of terms1 me
    ok (v, v1,
      {
        digest := (alloc.vec.Vec.new Std.U8),
        cheaters := terms1.f,
        signers := 0#u32,
        signed := (alloc.vec.Vec.new Std.U32)
      })
  | some family2 =>
    let p ← family.Family.held family2 me
    let a ← family.Family.impl.digest family2
    let s ← lift (Array.to_slice a)
    let digest ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let (held, signed) := p
    let i ← family.Family.cheaters family2
    let i1 ← family.Family.impl.signers family2
    let v ← family.Family.covers family2 terms1
    let s1 := alloc.vec.Vec.deref v
    let v1 ← keys.with s1 me
    ok (held, v1, { digest, cheaters := i, signers := i1, signed })

/-- [seed_engine::keys::number]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.number (me : Std.Usize) (on_family : Bool) : Result Std.U8 := do
  let i ← lift (UScalar.cast .U8 me)
  let i1 ← lift (UScalar.cast_fromBool .U8 on_family)
  let i2 ← i1 <<< 7#i32
  ok (i ||| i2)

/-- [seed_engine::keys::serves]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.serves
  (terms1 : keys.Terms) (family1 : Option family.Family) : Result Bool := do
  match family1 with
  | none => keys.Terms.valid terms1
  | some family2 => family.Family.fits family2 terms1

/-- [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Origin}::clone]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Origin.Insts.CoreCloneClone.clone
  (self : keys.Origin) : Result keys.Origin := do
  ok self

/-- Trait implementation: [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Origin}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Origin.Insts.CoreCloneClone : core.clone.Clone keys.Origin := {
  clone := keys.Origin.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::keys::{impl core::marker::Copy for seed_engine::keys::Origin}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Origin.Insts.CoreMarkerCopy : core.marker.Copy keys.Origin := {
  cloneInst := keys.Origin.Insts.CoreCloneClone
}

/-- Trait implementation: [seed_engine::keys::{impl core::marker::StructuralPartialEq for seed_engine::keys::Origin}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Origin.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keys.Origin := {
}

/-- [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Origin> for seed_engine::keys::Origin}::eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Origin.Insts.CoreCmpPartialEqOrigin.eq
  (self : keys.Origin) (other : keys.Origin) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | keys.Origin.Run => ok true
    | keys.Origin.Dealt __self_0 =>
      match other with
      | keys.Origin.Run => ok true
      | keys.Origin.Dealt __arg1_0 =>
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 __self_0
          __arg1_0
  else ok false

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Origin> for seed_engine::keys::Origin}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
impl_def keys.Origin.Insts.CoreCmpPartialEqOrigin : core.cmp.PartialEq
  keys.Origin keys.Origin := {
  eq := keys.Origin.Insts.CoreCmpPartialEqOrigin.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keys.Origin.Insts.CoreCmpPartialEqOrigin
}

/-- [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Origin}::assert_fields_are_eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Origin.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keys.Origin) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Origin}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Origin.Insts.CoreCmpEq : core.cmp.Eq keys.Origin := {
  partialEqInst := keys.Origin.Insts.CoreCmpPartialEqOrigin
  assert_fields_are_eq := keys.Origin.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::keys::{seed_engine::keys::Origin}::of]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Origin.of (key : Slice Std.U8) : Result keys.Origin := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ key ]))
  let a ← hash.digest (Rust.toStr "seed-engine/origin") s
  ok (keys.Origin.Dealt a)

/-- [seed_engine::keys::{seed_engine::keys::Origin}::encode]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Origin.encode
  (self : keys.Origin) : Result (Array Std.U8 65#usize) := do
  let out := Array.repeat 65#usize 0#u8
  match self with
  | keys.Origin.Run => ok out
  | keys.Origin.Dealt dealer =>
    let out1 ← Array.update out 0#usize 1#u8
    let (s, index_mut_back) ←
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) out1
        { start := 1#usize }
    let s1 ← lift (Array.to_slice dealer)
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    ok (index_mut_back s2)

/-- [seed_engine::keys::{seed_engine::keys::Origin}::decode]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Origin.decode
  (b : Slice Std.U8) : Result (core.result.Result keys.Origin Abort) := do
  let i := Slice.len b
  if i != 65#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let dealer := Array.repeat 64#usize 0#u8
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut dealer)
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
        { start := 1#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let i1 ← Slice.index_usize b 0#usize
    let origin ←
      if i1 = 1#u8
      then let dealer1 := to_slice_mut_back s2
           ok (keys.Origin.Dealt dealer1)
      else ok keys.Origin.Run
    let a ← keys.Origin.encode origin
    let s3 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice
        Std.U8) b ()
    let b1 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s3 s4
    if b1
    then ok (core.result.Result.Ok origin)
    else ok (core.result.Result.Err Abort.Malformed)

/-- [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Report}::clone]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Report.Insts.CoreCloneClone.clone
  (self : keys.Report) : Result keys.Report := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.kid
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.tr
  let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self.profile
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.holders
  let a3 ← core.array.CloneArray.clone core.clone.CloneU8 self.setup
  let o ← keys.Origin.Insts.CoreCloneClone.clone self.keys
  let o1 ← keys.Origin.Insts.CoreCloneClone.clone self.shares
  ok
    {
      kid := a,
      tr := a1,
      profile := v,
      holders := a2,
      setup := a3,
      keys := o,
      shares := o1
    }

/-- Trait implementation: [seed_engine::keys::{impl core::clone::Clone for seed_engine::keys::Report}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Report.Insts.CoreCloneClone : core.clone.Clone keys.Report := {
  clone := keys.Report.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [seed_engine::keys::{impl core::marker::StructuralPartialEq for seed_engine::keys::Report}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Report.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq keys.Report := {
}

/-- [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Report> for seed_engine::keys::Report}::eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Report.Insts.CoreCmpPartialEqReport.eq
  (self : keys.Report) (other : keys.Report) : Result Bool := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.kid
      other.kid
  if b
  then
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.tr
        other.tr
    if b1
    then
      let b2 ←
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 self.profile
          other.profile
      if b2
      then
        let b3 ←
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
            self.holders other.holders
        if b3
        then
          let b4 ←
            core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
              self.setup other.setup
          if b4
          then
            let b5 ←
              keys.Origin.Insts.CoreCmpPartialEqOrigin.eq self.keys other.keys
            if b5
            then
              keys.Origin.Insts.CoreCmpPartialEqOrigin.eq self.shares
                other.shares
            else ok false
          else ok false
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::PartialEq<seed_engine::keys::Report> for seed_engine::keys::Report}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
impl_def keys.Report.Insts.CoreCmpPartialEqReport : core.cmp.PartialEq
  keys.Report keys.Report := {
  eq := keys.Report.Insts.CoreCmpPartialEqReport.eq
  ne := core.cmp.PartialEq.ne.trait_default
    keys.Report.Insts.CoreCmpPartialEqReport
}

/-- [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Report}::assert_fields_are_eq]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Report.Insts.CoreCmpEq.assert_fields_are_eq
  (self : keys.Report) : Result Unit := do
  ok ()

/-- Trait implementation: [seed_engine::keys::{impl core::cmp::Eq for seed_engine::keys::Report}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Report.Insts.CoreCmpEq : core.cmp.Eq keys.Report := {
  partialEqInst := keys.Report.Insts.CoreCmpPartialEqReport
  assert_fields_are_eq := keys.Report.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [seed_engine::keys::{seed_engine::keys::Report}::of]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Report.of
  (keys1 : keys.Keys) (kid : Array Std.U8 64#usize)
  (tr : Array Std.U8 64#usize) (profile : Slice Std.U8) (shares : keys.Origin)
  :
  Result keys.Report
  := do
  let profile1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 profile
  ok
    {
      kid,
      tr,
      profile := profile1,
      holders := keys1.terms.holders,
      setup := keys1.name,
      keys := keys1.origin,
      shares
    }

/-- [seed_engine::keys::{seed_engine::keys::Report}::encode]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Report.encode
  (self : keys.Report) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice self.kid)
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice self.tr)
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
  let s2 ← lift (Array.to_slice self.holders)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s2
  let s3 ← lift (Array.to_slice self.setup)
  let out3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s3
  let a ← keys.Origin.encode self.keys
  let s4 ← lift (Array.to_slice a)
  let out4 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 s4
  let a1 ← keys.Origin.encode self.shares
  let s5 ← lift (Array.to_slice a1)
  let out5 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out4 s5
  let s6 := alloc.vec.Vec.deref self.profile
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out5 s6

/-- [seed_engine::keys::{impl core::ops::drop::Drop for seed_engine::keys::Keys}::drop]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.Insts.CoreOpsDropDrop.drop
  (self : keys.Keys) : Result keys.Keys := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.pairs
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seeds
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.covers
  ok { self with pairs := v, seeds := v1, covers := v2 }

/-- Trait implementation: [seed_engine::keys::{impl core::ops::drop::Drop for seed_engine::keys::Keys}]
    Source: 'seed-engine/src/keys.rs' -/
@[reducible]
def _root_.seed_engine.keys.Keys.Insts.CoreOpsDropDrop : core.ops.drop.Drop keys.Keys := {
  drop := keys.Keys.Insts.CoreOpsDropDrop.drop
}

/-- [seed_engine::keys::TAIL]
    Source: 'seed-engine/src/keys.rs' -/
@[global_simps, irreducible] def _root_.seed_engine.keys.TAIL : Std.Usize := 193#usize

/-- [seed_engine::keys::sealed]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.sealed
  (family1 : Slice Std.U8) (stored : Slice Std.U8) :
  Result (zeroize.Zeroizing (Array Std.U8 64#usize))
  := do
  let s ← lift (Array.to_slice (Array.make 2#usize [ family1, stored ]))
  let a ← hash.digest (Rust.toStr "seed-engine/stored") s
  zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a

/-- [seed_engine::keys::ends]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.ends
  (a : Std.Usize) (b : Std.Usize) : Result (Array Std.U8 2#usize) := do
  if a < b
  then
    let i ← lift (UScalar.cast .U8 a)
    let i1 ← lift (UScalar.cast .U8 b)
    ok (Array.make 2#usize [ i, i1 ])
  else
    let i ← lift (UScalar.cast .U8 b)
    let i1 ← lift (UScalar.cast .U8 a)
    ok (Array.make 2#usize [ i, i1 ])

/-- [seed_engine::keys::ours]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.ours (label : Slice Std.U8) : Result Bool := do
  let i := Slice.len label
  if i >= 12#usize
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) label
        { «end» := 12#usize }
    let s1 ←
      lift (Array.to_slice
        (Array.make 12#usize [
          115#u8, 101#u8, 101#u8, 100#u8, 45#u8, 101#u8, 110#u8, 103#u8,
          105#u8, 110#u8, 101#u8, 47#u8
          ]))
    hash.same s s1
  else ok false

/-- [seed_engine::keys::{seed_engine::keys::Keys}::stream]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.stream
  (self : keys.Keys) (l : Std.Usize) (label : Str)
  (parts : Slice (Slice Std.U8)) :
  Result mldsa.keccak.Stream
  := do
  massert (l != self.me)
  let ends ← keys.ends self.me l
  let a ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.pairs l
  let s ← lift (Array.to_slice a)
  let s1 ← core.str.Str.as_bytes label
  let x ← mldsa.keccak.Xof.kmac256 s s1
  let s2 ← lift (Array.to_slice self.name)
  let x1 ← mldsa.keccak.Xof.with x s2
  let s3 ← lift (Array.to_slice ends)
  let x2 ← mldsa.keccak.Xof.with x1 s3
  let x3 ← sealed.Keys.mark self l x2
  let x4 ← hash.absorb x3 parts 0#usize
  mldsa.keccak.Xof.finish_kmac_xof x4

/-- [seed_engine::keys::{seed_engine::keys::Keys}::pair]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.pair
  (self : keys.Keys) (l : Std.Usize) (label : Str)
  (parts : Slice (Slice Std.U8)) (out : Slice Std.U8) :
  Result (Slice Std.U8)
  := do
  let s ← core.str.Str.as_bytes label
  let b ← keys.ours s
  massert (¬ b)
  let s1 ← keys.Keys.stream self l label parts
  let (_, out1) ← mldsa.keccak.Stream.squeeze s1 out
  ok out1

/-- [seed_engine::keys::{seed_engine::keys::Keys}::stored_bytes]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.stored_bytes (self : keys.Keys) : Result Std.Usize := do
  let b ← sealed.Keys.sealed self
  if b
  then
    let i ← self.terms.n - 1#usize
    let i1 := alloc.vec.Vec.len self.seeds
    let i2 ← i + i1
    let i3 := alloc.vec.Vec.len self.covers
    let keys1 ← i2 + i3
    let i4 ← 32#usize * keys1
    let i5 ← 132#usize + i4
    let i6 ← i5 + keys.TAIL
    let i7 ← i6 + 32#usize
    let i8 ← 64#usize * self.terms.n
    i7 + i8
  else
    let i ← self.terms.n - 1#usize
    let i1 := alloc.vec.Vec.len self.seeds
    let i2 ← i + i1
    let i3 := alloc.vec.Vec.len self.covers
    let i4 ← i2 + i3
    let i5 ← 32#usize * i4
    let i6 ← 132#usize + i5
    i6 + keys.TAIL

/-- [seed_engine::keys::{seed_engine::keys::Keys}::origin]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.impl.origin (self : keys.Keys) : Result keys.Origin := do
  ok self.origin

/-- [seed_engine::keys::{seed_engine::keys::Keys}::written]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Keys.written_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))) (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some l =>
    if l != i
    then
      let (v1, deref_mut_back) ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) out
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) v l
      let s ← lift (Array.to_slice a)
      let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let out1 := deref_mut_back v2
      ok (cont (iter1, out1))
    else ok (cont (iter1, out))

/-- [seed_engine::keys::{seed_engine::keys::Keys}::written]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Keys.written_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (out : zeroize.Zeroizing (alloc.vec.Vec Std.U8)) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => keys.Keys.written_loop.body i v iter1 out1)
    (iter, out)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::written]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.written
  (self : keys.Keys) (third : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let i ← keys.Keys.stored_bytes self
  let v := alloc.vec.Vec.with_capacity Std.U8 i
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← keys.Terms.encode self.terms
  let s := alloc.vec.Vec.deref v2
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
  let out1 := deref_mut_back v3
  let (v4, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let b ← alloc.vec.Vec.is_empty Global self.tag.digest
  let i1 ← keys.number self.me (¬ b)
  let v5 ← alloc.vec.Vec.push v4 i1
  let out2 := deref_mut_back1 v5
  let (v6, deref_mut_back2) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out2
  let s1 ← lift (Array.to_slice third)
  let v7 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v6 s1
  let out3 := deref_mut_back2 v7
  let out4 ←
    keys.Keys.written_loop { start := 0#usize, «end» := self.terms.n } 
      self.me self.pairs out3
  let (v8, deref_mut_back3) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out4
  let s2 := alloc.vec.Vec.deref self.seeds
  let s3 ← core.slice.SliceArray.as_flattened s2
  let v9 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v8 s3
  let out5 := deref_mut_back3 v9
  let (v10, deref_mut_back4) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out5
  let s4 := alloc.vec.Vec.deref self.covers
  let s5 ← core.slice.SliceArray.as_flattened s4
  let v11 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v10 s5
  ok (deref_mut_back4 v11)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::body]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.body
  (self : keys.Keys) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let out ← keys.Keys.written self self.name
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let a ← keys.Origin.encode self.origin
  let s ← lift (Array.to_slice a)
  let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
  let out1 := deref_mut_back v1
  let (v2, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let s1 ← lift (Array.to_slice self.salt)
  let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s1
  ok (deref_mut_back1 v3)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::encode]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.encode
  (self : keys.Keys) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let out ← keys.Keys.body self
  let s := alloc.vec.Vec.deref self.tag.digest
  let v ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let s1 := alloc.vec.Vec.deref v
  let «end» ← keys.sealed s s1
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) «end»
  let s2 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s2
  let out1 := deref_mut_back v2
  let (v3, deref_mut_back1) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out1
  let v4 ← sealed.append self v3
  ok (deref_mut_back1 v4)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::digest]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.digest
  (self : keys.Keys) : Result (zeroize.Zeroizing (Array Std.U8 64#usize)) := do
  match self.seal with
  | none =>
    let s := alloc.vec.Vec.deref self.tag.digest
    let z ← keys.Keys.body self
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    keys.sealed s s1
  | some «seal» =>
    let s := alloc.vec.Vec.deref self.tag.digest
    let z ← keys.Keys.body self
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s1 := alloc.vec.Vec.deref v
    let z1 ← keys.sealed s s1
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z1
    let s2 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
    sealed.digest self «seal» s2

/-- [seed_engine::keys::{seed_engine::keys::Keys}::string]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.string
  (self : keys.Keys) : Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) := do
  let out ← keys.Keys.written self self.salt
  let (v, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v1 ← hash.end (Rust.toStr "seed-engine/dealt-string") v
  ok (deref_mut_back v1)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::sent]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.sent
  (self : keys.Keys) :
  Result (Option (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let b ←
    keys.Origin.Insts.CoreCmpPartialEqOrigin.eq self.origin keys.Origin.Run
  let withheld ← if b
                 then ok true
                 else sealed.Keys.sealed self
  if withheld
  then ok none
  else let z ← keys.Keys.string self
       ok (some z)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::receipt]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.receipt
  (self : keys.Keys) :
  Result (Option (zeroize.Zeroizing (Array Std.U8 64#usize)))
  := do
  let o ← keys.Keys.sent self
  match o with
  | none => ok none
  | some sent =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sent
    let s := alloc.vec.Vec.deref v
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
    let a ← hash.digest (Rust.toStr "seed-engine/dealt-report") s1
    let z ←
      zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a
    ok (some z)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::repeats]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.repeats (self : keys.Keys) (b : Slice Std.U8) : Result Bool := do
  let o ← keys.Keys.sent self
  match o with
  | none => ok false
  | some sent =>
    let v ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) sent
    let s := alloc.vec.Vec.deref v
    hash.same s b

/-- [seed_engine::keys::{seed_engine::keys::Keys}::read]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Keys.read_loop0.body
  (b : Slice Std.U8) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.U8 32#usize)) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, «at»))
  | some l =>
    if l != me
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) pairs l
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let i ← «at» + 32#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := «at», «end» := i }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let at1 ← «at» + 32#usize
      let a1 := to_slice_mut_back s2
      let pairs1 := index_mut_back a1
      ok (cont (iter1, pairs1, at1))
    else ok (cont (iter1, pairs, «at»))

/-- [seed_engine::keys::{seed_engine::keys::Keys}::read]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Keys.read_loop0
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (me : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, pairs1, at1) => keys.Keys.read_loop0.body b me iter1 pairs1
      at1)
    (iter, pairs, «at»)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::read]: loop body 1:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.Keys.read_loop1.body
  (b : Slice Std.U8) (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × Std.Usize) ((alloc.vec.Vec (Array Std.U8 32#usize)) ×
    Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, «at»))
  | some l =>
    if l != me
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) pairs l
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let i ← «at» + 32#usize
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
          { start := «at», «end» := i }
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let at1 ← «at» + 32#usize
      let a1 := to_slice_mut_back s2
      let pairs1 := index_mut_back a1
      ok (cont (iter1, pairs1, at1))
    else ok (cont (iter1, pairs, «at»))

/-- [seed_engine::keys::{seed_engine::keys::Keys}::read]: loop 1:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.Keys.read_loop1
  (iter : core.ops.range.Range Std.Usize) (b : Slice Std.U8) (me : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) («at» : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × Std.Usize)
  := do
  loop
    (fun (iter1, pairs1, at1) => keys.Keys.read_loop1.body b me iter1 pairs1
      at1)
    (iter, pairs, «at»)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::read]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.read
  (b : Slice Std.U8) (on : Option family.Family) :
  Result (core.result.Result keys.Keys Abort)
  := do
  let i := Slice.len b
  if i < 132#usize
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let holders := Array.repeat 64#usize 0#u8
    let name1 := Array.repeat 64#usize 0#u8
    let i1 ← Slice.index_usize b 67#usize
    let i2 ← lift (i1 &&& 127#u8)
    let me ← lift (UScalar.cast .Usize i2)
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut holders)
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := 3#usize, «end» := 67#usize }
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let (s3, to_slice_mut_back1) ← lift (Array.to_slice_mut name1)
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) b { start := 68#usize, «end» := 132#usize }
    let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
    let i3 ← Slice.index_usize b 2#usize
    let i4 ← lift (i3 &&& 1#u8)
    let (holders1, name2, long1) ←
      if i4 = 0#u8
      then
        let name3 := to_slice_mut_back1 s5
        let holders2 := to_slice_mut_back s2
        ok (holders2, name3, keys.Long.Aes)
      else
        let name3 := to_slice_mut_back1 s5
        let holders2 := to_slice_mut_back s2
        ok (holders2, name3, keys.Long.Keccak)
    let i5 ← Slice.index_usize b 2#usize
    let i6 ← i5 >>> 1#i32
    let i7 ← lift (UScalar.cast .Usize i6)
    let slots ← i7 + 1#usize
    let i8 ← Slice.index_usize b 1#usize
    let i9 ← i8 >>> 4#i32
    let i10 ← keys.version
    let i11 ← i10 - 1#u8
    if i9 != i11
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let i12 ← Slice.index_usize b 0#usize
      let i13 ← lift (UScalar.cast .Usize i12)
      let i14 ← Slice.index_usize b 1#usize
      let i15 ← lift (i14 &&& 15#u8)
      let i16 ← lift (UScalar.cast .Usize i15)
      let b1 ←
        keys.serves
          { n := i13, f := i16, holders := holders1, long := long1, slots } on
      if b1
      then
        if me >= i13
        then ok (core.result.Result.Err Abort.Malformed)
        else
          let i17 ← Slice.index_usize b 67#usize
          let b2 := core.option.Option.is_some on
          let i18 ← keys.number me b2
          if i17 != i18
          then ok (core.result.Result.Err Abort.Malformed)
          else
            let b3 := core.option.Option.is_none on
            if b3
            then
              let i19 := Slice.len b
              let i20 ←
                keys.Terms.seeds
                  {
                    n := i13,
                    f := i16,
                    holders := holders1,
                    long := long1,
                    slots
                  }
              let i21 ← 32#usize * i20
              let i22 ← 132#usize + i21
              if i19 < i22
              then ok (core.result.Result.Err Abort.Malformed)
              else
                let (sets, crews, tag) ←
                  keys.lists
                    {
                      n := i13,
                      f := i16,
                      holders := holders1,
                      long := long1,
                      slots
                    } on me
                let i23 ← i13 - 1#usize
                let i24 := alloc.vec.Vec.len sets
                let i25 ← i23 + i24
                let i26 := alloc.vec.Vec.len crews
                let i27 ← i25 + i26
                let i28 ← 32#usize * i27
                let len ← 132#usize + i28
                let i29 := Slice.len b
                if i29 != len
                then ok (core.result.Result.Err Abort.Malformed)
                else
                  let a := Array.repeat 32#usize 0#u8
                  let pairs ←
                    alloc.vec.from_elem (core.clone.CloneArray 32#usize
                      core.clone.CloneU8) a i13
                  let a1 := Array.repeat 32#usize 0#u8
                  let i30 := alloc.vec.Vec.len sets
                  let seeds ←
                    alloc.vec.from_elem (core.clone.CloneArray 32#usize
                      core.clone.CloneU8) a1 i30
                  let (pairs1, «at») ←
                    keys.Keys.read_loop0 { start := 0#usize, «end» := i13 } b
                      me pairs 132#usize
                  let a2 := Array.repeat 32#usize 0#u8
                  let i31 := alloc.vec.Vec.len crews
                  let covers ←
                    alloc.vec.from_elem (core.clone.CloneArray 32#usize
                      core.clone.CloneU8) a2 i31
                  let i32 := alloc.vec.Vec.len seeds
                  let i33 ← 32#usize * i32
                  let «end» ← «at» + i33
                  let (s6, deref_mut_back) ←
                    lift (alloc.vec.Vec.deref_mut seeds)
                  let (s7, as_flattened_mut_back) ←
                    core.slice.SliceArray.as_flattened_mut s6
                  let s8 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                      { start := «at», «end» }
                  let s9 ←
                    core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
                  let (s10, deref_mut_back1) ←
                    lift (alloc.vec.Vec.deref_mut covers)
                  let (s11, as_flattened_mut_back1) ←
                    core.slice.SliceArray.as_flattened_mut s10
                  let s12 ←
                    core.slice.index.Slice.index
                      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                      { start := «end» }
                  let s13 ←
                    core.slice.Slice.copy_from_slice core.marker.CopyU8 s11 s12
                  let salt := Array.repeat 64#usize 0#u8
                  let s14 := as_flattened_mut_back s9
                  let seeds1 := deref_mut_back s14
                  let s15 := as_flattened_mut_back1 s13
                  let covers1 := deref_mut_back1 s15
                  ok (core.result.Result.Ok
                    {
                      terms :=
                        {
                          n := i13,
                          f := i16,
                          holders := holders1,
                          long := long1,
                          slots
                        },
                      me,
                      «name» := name2,
                      pairs := pairs1,
                      sets,
                      seeds := seeds1,
                      crews,
                      covers := covers1,
                      tag,
                      origin := keys.Origin.Run,
                      salt,
                      «seal» := none
                    })
            else
              let (sets, crews, tag) ←
                keys.lists
                  {
                    n := i13,
                    f := i16,
                    holders := holders1,
                    long := long1,
                    slots
                  } on me
              let i19 ← i13 - 1#usize
              let i20 := alloc.vec.Vec.len sets
              let i21 ← i19 + i20
              let i22 := alloc.vec.Vec.len crews
              let i23 ← i21 + i22
              let i24 ← 32#usize * i23
              let len ← 132#usize + i24
              let i25 := Slice.len b
              if i25 != len
              then ok (core.result.Result.Err Abort.Malformed)
              else
                let a := Array.repeat 32#usize 0#u8
                let pairs ←
                  alloc.vec.from_elem (core.clone.CloneArray 32#usize
                    core.clone.CloneU8) a i13
                let a1 := Array.repeat 32#usize 0#u8
                let i26 := alloc.vec.Vec.len sets
                let seeds ←
                  alloc.vec.from_elem (core.clone.CloneArray 32#usize
                    core.clone.CloneU8) a1 i26
                let (pairs1, «at») ←
                  keys.Keys.read_loop1 { start := 0#usize, «end» := i13 } b me
                    pairs 132#usize
                let a2 := Array.repeat 32#usize 0#u8
                let i27 := alloc.vec.Vec.len crews
                let covers ←
                  alloc.vec.from_elem (core.clone.CloneArray 32#usize
                    core.clone.CloneU8) a2 i27
                let i28 := alloc.vec.Vec.len seeds
                let i29 ← 32#usize * i28
                let «end» ← «at» + i29
                let (s6, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut seeds)
                let (s7, as_flattened_mut_back) ←
                  core.slice.SliceArray.as_flattened_mut s6
                let s8 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
                    { start := «at», «end» }
                let s9 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s7 s8
                let (s10, deref_mut_back1) ←
                  lift (alloc.vec.Vec.deref_mut covers)
                let (s11, as_flattened_mut_back1) ←
                  core.slice.SliceArray.as_flattened_mut s10
                let s12 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
                    { start := «end» }
                let s13 ←
                  core.slice.Slice.copy_from_slice core.marker.CopyU8 s11 s12
                let salt := Array.repeat 64#usize 0#u8
                let s14 := as_flattened_mut_back s9
                let seeds1 := deref_mut_back s14
                let s15 := as_flattened_mut_back1 s13
                let covers1 := deref_mut_back1 s15
                ok (core.result.Result.Ok
                  {
                    terms :=
                      {
                        n := i13,
                        f := i16,
                        holders := holders1,
                        long := long1,
                        slots
                      },
                    me,
                    «name» := name2,
                    pairs := pairs1,
                    sets,
                    seeds := seeds1,
                    crews,
                    covers := covers1,
                    tag,
                    origin := keys.Origin.Run,
                    salt,
                    «seal» := none
                  })
      else ok (core.result.Result.Err Abort.Malformed)

/-- [seed_engine::keys::dealt_name]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.dealt_name
  (dealer : Array Std.U8 64#usize) (terms1 : keys.Terms)
  (salt : Array Std.U8 64#usize) (family1 : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice dealer)
  let v ← keys.Terms.encode terms1
  let s1 := alloc.vec.Vec.deref v
  let s2 ← lift (Array.to_slice salt)
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ s, s1, s2, family1 ]))
  hash.digest (Rust.toStr "seed-engine/dealt-name") s3

/-- [seed_engine::keys::{seed_engine::keys::Keys}::named]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.named (self : keys.Keys) : Result Bool := do
  match self.origin with
  | keys.Origin.Run =>
    let a := Array.repeat 64#usize 0#u8
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.salt a
  | keys.Origin.Dealt dealer =>
    let s := alloc.vec.Vec.deref self.tag.digest
    let a ← keys.dealt_name dealer self.terms self.salt s
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 self.name a

/-- [seed_engine::keys::{seed_engine::keys::Keys}::stored]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.stored
  (b : Slice Std.U8) (on : Option family.Family) :
  Result (core.result.Result keys.Keys Abort)
  := do
  let i := Slice.len b
  let i1 ← 132#usize + keys.TAIL
  if i < i1
  then ok (core.result.Result.Err Abort.Malformed)
  else
    let i2 := Slice.len b
    let «end» ← i2 - keys.TAIL
    let i3 := Slice.len b
    let last ← i3 - 64#usize
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b { «end» }
    let r ← keys.Keys.read s on
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) b
          { start := last }
      let s2 := alloc.vec.Vec.deref val.tag.digest
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) b
          { «end» := last }
      let z ← keys.sealed s2 s3
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s4 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
      let b1 ← hash.same s1 s4
      if b1
      then
        let i4 ← «end» + 65#usize
        let s5 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
            { start := «end», «end» := i4 }
        let r1 ← keys.Origin.decode s5
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut val.salt)
          let i5 ← «end» + 65#usize
          let s7 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b
              { start := i5, «end» := last }
          let s8 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s6 s7
          let a1 := to_slice_mut_back s8
          let b2 ← keys.Keys.named { val with origin := val1, salt := a1 }
          if b2
          then
            ok (core.result.Result.Ok { val with origin := val1, salt := a1 })
          else ok (core.result.Result.Err Abort.Malformed)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            keys.Keys (core.convert.FromSame Abort) residual
      else ok (core.result.Result.Err Abort.Malformed)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keys.Keys (core.convert.FromSame Abort) residual

/-- [seed_engine::keys::{seed_engine::keys::Keys}::decode]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.decode
  (b : Slice Std.U8) : Result (core.result.Result keys.Keys Abort) := do
  keys.Keys.stored b none

/-- [seed_engine::keys::{seed_engine::keys::Keys}::decode_on]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.decode_on
  (family1 : family.Family) (b : Slice Std.U8) :
  Result (core.result.Result keys.Keys Abort)
  := do
  keys.Keys.stored b (some family1)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::family]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.family (self : keys.Keys) : Result (Slice Std.U8) := do
  ok (alloc.vec.Vec.deref self.tag.digest)

/-- [seed_engine::keys::{seed_engine::keys::Keys}::cheaters]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.cheaters (self : keys.Keys) : Result Std.Usize := do
  ok self.tag.cheaters

/-- [seed_engine::keys::{seed_engine::keys::Keys}::beside]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.beside (self : keys.Keys) (first : keys.Keys) : Result Bool := do
  let b ← keys.Terms.Insts.CoreCmpPartialEqTerms.eq self.terms first.terms
  let same ← if b
             then ok (self.me = first.me)
             else ok false
  if same
  then
    let s := alloc.vec.Vec.deref self.pairs
    let s1 ← core.slice.SliceArray.as_flattened s
    let s2 := alloc.vec.Vec.deref first.pairs
    let s3 ← core.slice.SliceArray.as_flattened s2
    hash.same s1 s3
  else ok false

/-- [seed_engine::keys::{seed_engine::keys::Keys}::signed]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.Keys.signed (self : keys.Keys) : Result (Slice Std.U32) := do
  ok (alloc.vec.Vec.deref self.tag.signed)

/-- [seed_engine::keys::listed]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.listed_loop.body
  (names : Slice (Array Std.U8 64#usize)) (name1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize names i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a name1
    ok (cont (iter1, out || b))

/-- [seed_engine::keys::listed]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.listed_loop
  (iter : core.ops.range.Range Std.Usize)
  (names : Slice (Array Std.U8 64#usize)) (name1 : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => keys.listed_loop.body names name1 iter1 out1)
    (iter, out)

/-- [seed_engine::keys::listed]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.listed
  (names : Slice (Array Std.U8 64#usize)) (name1 : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len names
  keys.listed_loop { start := 0#usize, «end» := i } names name1 false

/-- [seed_engine::keys::taken]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.taken
  (p : (keys.Terms × (Option family.Family))) (me : Std.Usize)
  (dealer : Array Std.U8 64#usize) (held : Slice (Array Std.U8 64#usize))
  (sent : Slice Std.U8) :
  Result (core.result.Result keys.Keys Abort)
  := do
  let (terms1, on) := p
  let o ← hash.whole (Rust.toStr "seed-engine/dealt-string") sent
  match o with
  | none => ok (core.result.Result.Err Abort.Malformed)
  | some len =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) sent
        { «end» := len }
    let r ← keys.Keys.read s on
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ←
        core.cmp.PartialEq.ne.trait_default
          keys.Terms.Insts.CoreCmpPartialEqTerms val.terms terms1
      if b || (val.me != me)
      then ok (core.result.Result.Err Abort.Order)
      else
        let s1 := alloc.vec.Vec.deref val.tag.digest
        let a ← keys.dealt_name dealer terms1 val.name s1
        let b1 ← keys.listed held a
        if b1
        then ok (core.result.Result.Err Abort.Used)
        else
          ok (core.result.Result.Ok
            {
              val
                with
                «name» := a,
                origin := (keys.Origin.Dealt dealer),
                salt := val.name
            })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        keys.Keys (core.convert.FromSame Abort) residual

/-- [seed_engine::keys::take]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.take
  (terms1 : keys.Terms) (me : Std.Usize) (dealer : Array Std.U8 64#usize)
  (held : Slice (Array Std.U8 64#usize)) (sent : Slice Std.U8) :
  Result (core.result.Result keys.Keys Abort)
  := do
  keys.taken (terms1, none) me dealer held sent

/-- [seed_engine::keys::take_on]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.take_on
  (p : (keys.Terms × family.Family)) (me : Std.Usize)
  (dealer : Array Std.U8 64#usize) (held : Slice (Array Std.U8 64#usize))
  (sent : Slice Std.U8) :
  Result (core.result.Result keys.Keys Abort)
  := do
  let (terms1, family1) := p
  keys.taken (terms1, some family1) me dealer held sent

/-- [seed_engine::keys::blank]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.blank_loop.body
  (x : Slice Std.U8) (iter : core.ops.range.Range Std.Usize) (acc : Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U8) Std.U8)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done acc)
  | some i =>
    let i1 ← Slice.index_usize x i
    let acc1 ← lift (acc ||| i1)
    ok (cont (iter1, acc1))

/-- [seed_engine::keys::blank]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.blank_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U8) (acc : Std.U8) :
  Result Std.U8
  := do
  loop
    (fun (iter1, acc1) => keys.blank_loop.body x iter1 acc1)
    (iter, acc)

/-- [seed_engine::keys::blank]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.blank (x : Slice Std.U8) : Result Bool := do
  let i := Slice.len x
  let acc ← keys.blank_loop { start := 0#usize, «end» := i } x 0#u8
  ct.open core.core.marker.CopyBool (acc = 0#u8)

/-- [seed_engine::keys::dealt]: loop body 1:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.dealt_loop0_loop0.body
  (name1 : Array Std.U8 64#usize) (key : Array Std.U8 32#usize)
  (me : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done pairs)
  | some l =>
    if l != me
    then
      let i ← 1#u32 <<< me
      let i1 ← 1#u32 <<< l
      let pair ← lift (i ||| i1)
      let s ← lift (Array.to_slice name1)
      let a ← lift (core.num.U32.to_le_bytes pair)
      let s1 ← lift (Array.to_slice a)
      let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
      let a1 ← hash.short key (Rust.toStr "seed-engine/dealt-pair") s2
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) pairs l
      let pairs1 := index_mut_back a1
      ok (cont (iter1, pairs1))
    else ok (cont (iter1, pairs))

/-- [seed_engine::keys::dealt]: loop 1:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.dealt_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (name1 : Array Std.U8 64#usize)
  (key : Array Std.U8 32#usize) (me : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, pairs1) => keys.dealt_loop0_loop0.body name1 key me iter1
      pairs1)
    (iter, pairs)

/-- [seed_engine::keys::dealt]: loop body 2:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.dealt_loop0_loop1.body
  (name1 : Array Std.U8 64#usize) (key : Array Std.U8 32#usize)
  (held : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done seeds)
  | some i =>
    let s ← lift (Array.to_slice name1)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) held
        i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let a1 ← hash.short key (Rust.toStr "seed-engine/dealt-seed") s2
    let seeds1 ← alloc.vec.Vec.push seeds a1
    ok (cont (iter1, seeds1))

/-- [seed_engine::keys::dealt]: loop 2:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.dealt_loop0_loop1
  (iter : core.ops.range.Range Std.Usize) (name1 : Array Std.U8 64#usize)
  (key : Array Std.U8 32#usize) (held : alloc.vec.Vec Std.U32)
  (seeds : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, seeds1) => keys.dealt_loop0_loop1.body name1 key held iter1
      seeds1)
    (iter, seeds)

/-- [seed_engine::keys::dealt]: loop body 3:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.dealt_loop0_loop2.body
  (name1 : Array Std.U8 64#usize) (key : Array Std.U8 32#usize)
  (crews : alloc.vec.Vec Std.U32) (iter : core.ops.range.Range Std.Usize)
  (covers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize))) (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done covers)
  | some i =>
    let s ← lift (Array.to_slice name1)
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) crews
        i
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s1 ← lift (Array.to_slice a)
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    let a1 ← hash.short key (Rust.toStr "seed-engine/dealt-cover") s2
    let covers1 ← alloc.vec.Vec.push covers a1
    ok (cont (iter1, covers1))

/-- [seed_engine::keys::dealt]: loop 3:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.dealt_loop0_loop2
  (iter : core.ops.range.Range Std.Usize) (name1 : Array Std.U8 64#usize)
  (key : Array Std.U8 32#usize) (crews : alloc.vec.Vec Std.U32)
  (covers : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (alloc.vec.Vec (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, covers1) => keys.dealt_loop0_loop2.body name1 key crews iter1
      covers1)
    (iter, covers)

/-- [seed_engine::keys::dealt]: loop body 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop_body]
def _root_.seed_engine.keys.dealt_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (a : Array Std.U8 64#usize) (l : keys.Long)
  (i2 : Std.Usize) (on : Option family.Family) (dealer : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (name1 : Array Std.U8 64#usize)
  (key : Array Std.U8 32#usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec keys.Keys) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    keys.Keys)) (alloc.vec.Vec keys.Keys))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some me =>
    let t ←
      keys.lists { n := i, f := i1, holders := a, long := l, slots := i2 } on
        me
    let a1 := Array.repeat 32#usize 0#u8
    let pairs ←
      alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
        a1 i
    let (held, crews, tag) := t
    let i3 := alloc.vec.Vec.len held
    let seeds := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) i3
    let pairs1 ←
      keys.dealt_loop0_loop0 { start := 0#usize, «end» := i } name1 key me
        pairs
    let i4 := alloc.vec.Vec.len held
    let seeds1 ←
      keys.dealt_loop0_loop1 { start := 0#usize, «end» := i4 } name1 key held
        seeds
    let i5 := alloc.vec.Vec.len crews
    let covers := alloc.vec.Vec.with_capacity (Array Std.U8 32#usize) i5
    let i6 := alloc.vec.Vec.len crews
    let covers1 ←
      keys.dealt_loop0_loop2 { start := 0#usize, «end» := i6 } name1 key crews
        covers
    let out1 ←
      alloc.vec.Vec.push out
        ({
           terms := { n := i, f := i1, holders := a, long := l, slots := i2 },
           me,
           «name» := name1,
           pairs := pairs1,
           sets := held,
           seeds := seeds1,
           crews,
           covers := covers1,
           tag,
           origin := (keys.Origin.Dealt dealer),
           salt,
           «seal» := none
         } : keys.Keys)
    ok (cont (iter1, out1))

/-- [seed_engine::keys::dealt]: loop 0:
    Source: 'seed-engine/src/keys.rs' -/
@[rust_loop]
def _root_.seed_engine.keys.dealt_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (a : Array Std.U8 64#usize) (l : keys.Long) (i2 : Std.Usize)
  (on : Option family.Family) (dealer : Array Std.U8 64#usize)
  (salt : Array Std.U8 64#usize) (name1 : Array Std.U8 64#usize)
  (out : alloc.vec.Vec keys.Keys) (key : Array Std.U8 32#usize) :
  Result (alloc.vec.Vec keys.Keys)
  := do
  loop
    (fun (iter1, out1) => keys.dealt_loop0.body i i1 a l i2 on dealer salt
      name1 key iter1 out1)
    (iter, out)

/-- [seed_engine::keys::dealt]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.dealt
  (terms1 : keys.Terms) (on : Option family.Family)
  (dealer : Array Std.U8 64#usize) (seed : Array Std.U8 64#usize) :
  Result (Option (alloc.vec.Vec keys.Keys))
  := do
  let b ← keys.serves terms1 on
  if b
  then
    let s ← lift (Array.to_slice seed)
    let b1 ← keys.blank s
    if b1
    then ok none
    else
      let v ← keys.Terms.encode terms1
      let s1 := alloc.vec.Vec.deref v
      let s2 ← lift (Array.to_slice seed)
      let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
      let a ← hash.digest (Rust.toStr "seed-engine/dealt-salt") s3
      let salt ←
        ct.open (Array.Insts.CoreMarkerCopy 64#usize core.marker.CopyU8) a
      let family1 ←
        match on with
        | none => ok (alloc.vec.Vec.new Std.U8)
        | some family2 =>
          do
          let a1 ← family.Family.impl.digest family2
          let s4 ← lift (Array.to_slice a1)
          alloc.slice.Slice.to_vec core.clone.CloneU8 s4
      let s4 := alloc.vec.Vec.deref family1
      let name1 ← keys.dealt_name dealer terms1 salt s4
      let out := alloc.vec.Vec.with_capacity keys.Keys terms1.n
      let key := Array.repeat 32#usize 0#u8
      let s5 ← lift (Array.to_slice seed)
      let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
      let s7 ← hash.oracle (Rust.toStr "seed-engine/dealt-key") s6
      let (s8, to_slice_mut_back) ← lift (Array.to_slice_mut key)
      let (_, s9) ← mldsa.keccak.Stream.squeeze s7 s8
      let key1 := to_slice_mut_back s9
      let out1 ←
        keys.dealt_loop0 { start := 0#usize, «end» := terms1.n } terms1.n
          terms1.f terms1.holders terms1.long terms1.slots on dealer salt name1
          out key1
      let _ ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) key1
      ok (some out1)
  else ok none

/-- [seed_engine::keys::deal]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.deal
  (terms1 : keys.Terms) (dealer : Array Std.U8 64#usize)
  (seed : Array Std.U8 64#usize) :
  Result (Option (alloc.vec.Vec keys.Keys))
  := do
  keys.dealt terms1 none dealer seed

/-- [seed_engine::keys::deal_on]:
    Source: 'seed-engine/src/keys.rs' -/
def _root_.seed_engine.keys.deal_on
  (terms1 : keys.Terms) (family1 : family.Family)
  (dealer : Array Std.U8 64#usize) (seed : Array Std.U8 64#usize) :
  Result (Option (alloc.vec.Vec keys.Keys))
  := do
  keys.dealt terms1 (some family1) dealer seed

end seed_engine
