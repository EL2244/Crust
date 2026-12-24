-- Written by code/translate.sh from the crate yedoma. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Yedoma.Types
import Rust.Yedoma.Ext
import Rust.Yedoma.Funs.Profile
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace yedoma

variable [X : Ext]

/-- [yedoma::count::below]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.below (n : Std.U32) : Result Std.U32 := do
  if n < 32#u32
  then let i ← 1#u32 <<< n
       i - 1#u32
  else ok core.num.U32.MAX

/-- [yedoma::count::row]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.row (v : Std.U32) (h : Std.Usize) : Result Std.U32 := do
  let i ← profile.LOW_ENTRIES * h
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← i1 + v
  let i3 ← i2 + profile.BETA
  let first ← i3 % seed_engine.fp.MOD
  let i4 ← 2#u32 * profile.BETA
  let i5 ← i4 + 1#u32
  let i6 ← lift (core.num.U32.saturating_sub i5 first)
  let i7 ← count.below i6
  let i8 ← seed_engine.fp.MOD - first
  let i9 ← count.below i8
  let i10 ← lift (~~~ i9)
  ok (i7 ||| i10)

/-- [yedoma::count::table]: loop body 0:
    Source: 'yedoma/src/count.rs' -/
@[rust_loop_body]
def _root_.yedoma.count.table_loop.body
  (v : Std.U32) (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × Std.U32)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec (Std.Usize × Std.U32))) (Std.U64 × (alloc.vec.Vec (Std.Usize
    × Std.U32))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (i, v1))
  | some h =>
    let row ← count.row v h
    if row = core.num.U32.MAX
    then
      let i1 ← 1#u64 <<< h
      let i2 ← lift (i ||| i1)
      ok (cont (iter1, i2, v1))
    else
      if row != 0#u32
      then let v2 ← alloc.vec.Vec.push v1 (h, row)
           ok (cont (iter1, i, v2))
      else ok (cont (iter1, i, v1))

/-- [yedoma::count::table]: loop 0:
    Source: 'yedoma/src/count.rs' -/
@[rust_loop]
def _root_.yedoma.count.table_loop
  (iter : core.ops.range.Range Std.Usize) (v : Std.U32) (i : Std.U64)
  (v1 : alloc.vec.Vec (Std.Usize × Std.U32)) :
  Result (Std.U64 × (alloc.vec.Vec (Std.Usize × Std.U32)))
  := do
  loop
    (fun (iter1, i1, v2) => count.table_loop.body v iter1 i1 v2)
    (iter, i, v1)

/-- [yedoma::count::table]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.table (v : Std.U32) : Result count.Table := do
  let v1 := alloc.vec.Vec.with_capacity (Std.Usize × Std.U32) 3#usize
  let (i, v2) ←
    count.table_loop { start := 0#usize, «end» := profile.HIGH_ENTRIES } v
      0#u64 v1
  ok { full := i, rows := v2 }

/-- [yedoma::count::hints]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.hints (u : Std.U32) (e : Std.I32) (w1 : Std.U32) : Result Bool := do
  if e > 0#i32
  then let i ← lift (UScalar.hcast .I32 u)
       ok (i < e)
  else
    if e < 0#i32
    then
      let i ← lift (UScalar.hcast .I32 u)
      let i1 ← lift (UScalar.hcast .I32 profile.G)
      let i2 ← i1 + e
      let i3 ← lift (IScalar.cast_fromBool .I32 (w1 = 0#u32))
      let i4 ← i2 + i3
      ok (i >= i4)
    else ok false

/-- [yedoma::count::{impl core::clone::Clone for yedoma::count::Count}::clone]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.Count.Insts.CoreCloneClone.clone
  (self : count.Count) : Result count.Count := do
  match self with
  | count.Count.Closed => ok count.Count.Closed
  | count.Count.Decided => ok count.Count.Decided
  | count.Count.Band __self_0 __self_1 =>
    let i ← lift (core.clone.impls.CloneUsize.clone __self_0)
    let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize __self_1
    ok (count.Count.Band i v)

/-- Trait implementation: [yedoma::count::{impl core::clone::Clone for yedoma::count::Count}]
    Source: 'yedoma/src/count.rs' -/
@[reducible]
def _root_.yedoma.count.Count.Insts.CoreCloneClone : core.clone.Clone count.Count := {
  clone := count.Count.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [yedoma::count::{impl core::marker::StructuralPartialEq for yedoma::count::Count}]
    Source: 'yedoma/src/count.rs' -/
@[reducible]
def _root_.yedoma.count.Count.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq count.Count := {
}

/-- [yedoma::count::{impl core::cmp::PartialEq<yedoma::count::Count> for yedoma::count::Count}::eq]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.Count.Insts.CoreCmpPartialEqCount.eq
  (self : count.Count) (other : count.Count) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | count.Count.Closed => ok true
    | count.Count.Decided => ok true
    | count.Count.Band __self_0 __self_1 =>
      match other with
      | count.Count.Closed => ok true
      | count.Count.Decided => ok true
      | count.Count.Band __arg1_0 __arg1_1 =>
        let b ← lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
        if b
        then
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize __self_1
            __arg1_1
        else ok false
  else ok false

/-- Trait implementation: [yedoma::count::{impl core::cmp::PartialEq<yedoma::count::Count> for yedoma::count::Count}]
    Source: 'yedoma/src/count.rs' -/
@[reducible]
impl_def count.Count.Insts.CoreCmpPartialEqCount : core.cmp.PartialEq
  count.Count count.Count := {
  eq := count.Count.Insts.CoreCmpPartialEqCount.eq
  ne := core.cmp.PartialEq.ne.trait_default
    count.Count.Insts.CoreCmpPartialEqCount
}

/-- [yedoma::count::{impl core::cmp::Eq for yedoma::count::Count}::assert_fields_are_eq]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.Count.Insts.CoreCmpEq.assert_fields_are_eq
  (self : count.Count) : Result Unit := do
  ok ()

/-- Trait implementation: [yedoma::count::{impl core::cmp::Eq for yedoma::count::Count}]
    Source: 'yedoma/src/count.rs' -/
@[reducible]
def _root_.yedoma.count.Count.Insts.CoreCmpEq : core.cmp.Eq count.Count := {
  partialEqInst := count.Count.Insts.CoreCmpPartialEqCount
  assert_fields_are_eq := count.Count.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [yedoma::count::LEAST]
    Source: 'yedoma/src/count.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.count.LEAST : Result Std.U32 := profile.BETA + 1#u32

/-- [yedoma::count::TOP]
    Source: 'yedoma/src/count.rs' -/
@[global_simps, irreducible]
def _root_.yedoma.count.TOP : Result Std.U32 := do let i ← profile.G - profile.BETA
                                                   i - 1#u32

/-- [yedoma::count::outside]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.outside (v : Std.U32) (range : Std.U32) : Result Bool := do
  let i ← count.LEAST
  if v < i
  then ok true
  else let i1 ← count.TOP
       let i2 ← i1 + range
       ok (v > i2)

/-- [yedoma::count::ends]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.ends
  (v : Std.U32) (e : Std.I32) (w1 : Std.U32) (range : Std.U32) :
  Result (Bool × Bool)
  := do
  let i ← count.LEAST
  let i1 ← i + range
  let low ← if v < i1
            then count.LEAST
            else v - range
  let i2 ← count.TOP
  let high ← if v > i2
             then count.TOP
             else ok v
  let b ← count.hints low e w1
  let b1 ← count.hints high e w1
  ok (b, b1)

/-- [yedoma::count::count]: loop body 0:
    Source: 'yedoma/src/count.rs' -/
@[rust_loop_body]
def _root_.yedoma.count.count_loop.body
  (v : Slice Std.U32) (e : Slice Std.I32) (w1 : Slice Std.U32)
  (range : Std.U32) (iter : core.ops.range.Range Std.Usize) (sure : Std.Usize)
  (doubt : alloc.vec.Vec Std.Usize) («over» : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec Std.Usize) × Bool) (Std.Usize × (alloc.vec.Vec Std.Usize) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sure, doubt, «over»))
  | some i =>
    let i1 ← Slice.index_usize v i
    let b ← count.outside i1 range
    let i2 ← Slice.index_usize v i
    let i3 ← Slice.index_usize e i
    let i4 ← Slice.index_usize w1 i
    let (a, b1) ← count.ends i2 i3 i4 range
    let i5 ← lift (UScalar.cast_fromBool .Usize (a && b1))
    let sure1 ← sure + i5
    if a != b1
    then
      let doubt1 ← alloc.vec.Vec.push doubt i
      ok (cont (iter1, sure1, doubt1, «over» || b))
    else ok (cont (iter1, sure1, doubt, «over» || b))

/-- [yedoma::count::count]: loop 0:
    Source: 'yedoma/src/count.rs' -/
@[rust_loop]
def _root_.yedoma.count.count_loop
  (iter : core.ops.range.Range Std.Usize) (v : Slice Std.U32)
  (e : Slice Std.I32) (w1 : Slice Std.U32) (range : Std.U32) (sure : Std.Usize)
  (doubt : alloc.vec.Vec Std.Usize) («over» : Bool) :
  Result (Std.Usize × (alloc.vec.Vec Std.Usize) × Bool)
  := do
  loop
    (fun (iter1, sure1, doubt1, over1) => count.count_loop.body v e w1 range
      iter1 sure1 doubt1 over1)
    (iter, sure, doubt, «over»)

/-- [yedoma::count::count]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.count
  (v : Slice Std.U32) (e : Slice Std.I32) (w1 : Slice Std.U32)
  (range : Std.U32) (most : Std.Usize) :
  Result count.Count
  := do
  let i := Slice.len v
  let (sure, doubt, «over») ←
    count.count_loop { start := 0#usize, «end» := i } v e w1 range 0#usize
      (alloc.vec.Vec.new Std.Usize) false
  if «over»
  then ok count.Count.Closed
  else
    if sure > most
    then ok count.Count.Closed
    else
      let i1 := alloc.vec.Vec.len doubt
      let i2 ← sure + i1
      if i2 <= most
      then ok count.Count.Decided
      else ok (count.Count.Band sure doubt)

/-- [yedoma::count::fits]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.fits
  (mask : Std.U32) (range : Std.U32) (v : Std.U32) : Result Bool := do
  if mask <= range
  then ok (mask <= v)
  else ok false

/-- [yedoma::count::band]: loop body 0:
    Source: 'yedoma/src/count.rs' -/
@[rust_loop_body]
def _root_.yedoma.count.band_loop.body
  (m : Slice Std.U32) (range : Std.U32) (v : Slice Std.U32) (e : Slice Std.I32)
  (w1 : Slice Std.U32) (doubt : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize × Bool)
    (Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, good))
  | some k =>
    let i ← Slice.index_usize doubt k
    let mask ← Slice.index_usize m k
    let i1 ← Slice.index_usize v i
    let b ← count.fits mask range i1
    let (good1, b1) ←
      if good && b
      then
        do
        let i2 ← Slice.index_usize v i
        let i3 ← i2 - mask
        let i4 ← Slice.index_usize e i
        let i5 ← Slice.index_usize w1 i
        let b2 ← count.hints i3 i4 i5
        ok (true, b2)
      else ok (false, false)
    let i2 ← lift (UScalar.cast_fromBool .Usize b1)
    let all1 ← all + i2
    ok (cont (iter1, all1, good1))

/-- [yedoma::count::band]: loop 0:
    Source: 'yedoma/src/count.rs' -/
@[rust_loop]
def _root_.yedoma.count.band_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice Std.U32) (range : Std.U32)
  (v : Slice Std.U32) (e : Slice Std.I32) (w1 : Slice Std.U32)
  (doubt : Slice Std.Usize) (all : Std.Usize) (good : Bool) :
  Result (Std.Usize × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => count.band_loop.body m range v e w1 doubt
      iter1 all1 good1)
    (iter, all, good)

/-- [yedoma::count::band]:
    Source: 'yedoma/src/count.rs' -/
def _root_.yedoma.count.band
  (t : ((Slice Std.U32) × (Slice Std.I32) × (Slice Std.U32)))
  (p : (Std.Usize × (Slice Std.Usize))) (m : Slice Std.U32) (range : Std.U32)
  (most : Std.Usize) :
  Result Bool
  := do
  let (v, e, w1) := t
  let (sure, doubt) := p
  let i := Slice.len doubt
  let (all, good) ←
    count.band_loop { start := 0#usize, «end» := i } m range v e w1 doubt sure
      true
  if good
  then ok (all <= most)
  else ok false

end yedoma
