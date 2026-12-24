-- Written by code/translate.sh from the crate frazil-large. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FrazilLargeRun.Types
import Rust.FrazilLargeRun.Funs.Batch
import Rust.FrazilLargeRun.Funs.Party
import Rust.Std.Extra.Keep
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.VecRemove
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace frazil_large

variable [X : frazil.Ext]

/-- [frazil_large::coordinator::{impl core::clone::Clone for frazil_large::coordinator::Counts}::clone]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Counts.Insts.CoreCloneClone.clone
  (self : coordinator.Counts) : Result coordinator.Counts := do
  ok self

/-- Trait implementation: [frazil_large::coordinator::{impl core::clone::Clone for frazil_large::coordinator::Counts}]
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.Counts.Insts.CoreCloneClone : core.clone.Clone
  coordinator.Counts := {
  clone := coordinator.Counts.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [frazil_large::coordinator::{impl core::marker::Copy for frazil_large::coordinator::Counts}]
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.Counts.Insts.CoreMarkerCopy : core.marker.Copy
  coordinator.Counts := {
  cloneInst := coordinator.Counts.Insts.CoreCloneClone
}

/-- [frazil_large::coordinator::{impl core::default::Default for frazil_large::coordinator::Counts}::default]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Counts.Insts.CoreDefaultDefault.default
  : Result coordinator.Counts := do
  let a ← core.default.DefaultArray.default 2#usize core.default.DefaultU64
  ok
    {
      lists := (core.default.DefaultU64.default),
      bodies := (core.default.DefaultU64.default),
      spent := a,
      tested := (core.default.DefaultU64.default),
      passed := (core.default.DefaultU64.default)
    }

/-- Trait implementation: [frazil_large::coordinator::{impl core::default::Default for frazil_large::coordinator::Counts}]
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.Counts.Insts.CoreDefaultDefault : core.default.Default
  coordinator.Counts := {
  default := coordinator.Counts.Insts.CoreDefaultDefault.default
}

/-- Trait implementation: [frazil_large::coordinator::{impl core::marker::StructuralPartialEq for frazil_large::coordinator::Counts}]
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.Counts.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Counts := {
}

/-- [frazil_large::coordinator::{impl core::cmp::PartialEq<frazil_large::coordinator::Counts> for frazil_large::coordinator::Counts}::eq]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  (self : coordinator.Counts) (other : coordinator.Counts) : Result Bool := do
  if self.lists = other.lists
  then
    if self.bodies = other.bodies
    then
      if self.tested = other.tested
      then
        if self.passed = other.passed
        then
          core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64
            self.spent other.spent
        else ok false
      else ok false
    else ok false
  else ok false

/-- Trait implementation: [frazil_large::coordinator::{impl core::cmp::PartialEq<frazil_large::coordinator::Counts> for frazil_large::coordinator::Counts}]
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Counts.Insts.CoreCmpPartialEqCounts : core.cmp.PartialEq
  coordinator.Counts coordinator.Counts := {
  eq := coordinator.Counts.Insts.CoreCmpPartialEqCounts.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Counts.Insts.CoreCmpPartialEqCounts
}

/-- [frazil_large::coordinator::{impl core::cmp::Eq for frazil_large::coordinator::Counts}::assert_fields_are_eq]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Counts) : Result Unit := do
  ok ()

/-- Trait implementation: [frazil_large::coordinator::{impl core::cmp::Eq for frazil_large::coordinator::Counts}]
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.Counts.Insts.CoreCmpEq : core.cmp.Eq coordinator.Counts := {
  partialEqInst := coordinator.Counts.Insts.CoreCmpPartialEqCounts
  assert_fields_are_eq :=
    coordinator.Counts.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [frazil_large::coordinator::among]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.among_loop.body
  (p : profile.Profile) (live : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let b ← core.slice.Slice.contains core.cmp.PartialEqUsize live j
    let b1 : Bool ←
      if b
      then
        do
        let o1 ← profile.Profile.rank p j
        ok (core.option.Option.is_some o1)
      else ok false
    let i ← lift (UScalar.cast_fromBool .Usize b1)
    let out1 ← out + i
    ok (cont (iter1, out1))

/-- [frazil_large::coordinator::among]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.among_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (live : Slice Std.Usize) (out : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, out1) => coordinator.among_loop.body p live iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::among]:
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.among
  (p : profile.Profile) (n : Std.Usize) (live : Slice Std.Usize) :
  Result Std.Usize
  := do
  coordinator.among_loop { start := 0#usize, «end» := n } p live 0#usize

/-- [frazil_large::coordinator::rising]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.rising
  (p : profile.Profile) (signers : Slice Std.Usize) : Result Bool := do
  let v ← profile.Profile.put_set p signers
  let s := alloc.vec.Vec.deref v
  let o ← profile.Profile.signers p s
  match o with
  | none => ok false
  | some members =>
    alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
      core.cmp.PartialEqUsize members signers

/-- [frazil_large::coordinator::used]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.used
  (result : core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) :
  Result Bool
  := do
  match result with
  | core.result.Result.Ok _ => ok false
  | core.result.Result.Err a =>
    match a with
    | seed_engine.Abort.Malformed => ok false
    | seed_engine.Abort.Order => ok false
    | seed_engine.Abort.Used => ok true
    | seed_engine.Abort.Test => ok false

/-- [frazil_large::coordinator::meets]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.meets_loop.body
  (taken : Slice (Array Std.U8 64#usize)) (digest : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize taken i
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
        { «end» := 8#usize }
    let b ← stock.begins a s
    ok (cont (iter1, out || b))

/-- [frazil_large::coordinator::meets]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.meets_loop
  (iter : core.ops.range.Range Std.Usize)
  (taken : Slice (Array Std.U8 64#usize)) (digest : Array Std.U8 64#usize)
  (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.meets_loop.body taken digest iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::meets]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.meets
  (taken : Slice (Array Std.U8 64#usize)) (digest : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := Slice.len taken
  coordinator.meets_loop { start := 0#usize, «end» := i } taken digest false

/-- [frazil_large::coordinator::drop_names]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.drop_names_loop.body
  (batch1 : Array Std.U8 64#usize) (names : alloc.vec.Vec view.Name)
  (i : Std.Usize) :
  Result (ControlFlow ((alloc.vec.Vec view.Name) × Std.Usize) (alloc.vec.Vec
    view.Name))
  := do
  let i1 := alloc.vec.Vec.len names
  if i < i1
  then
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Name)
        names i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch batch1
    if b
    then
      let (_, names1) ← alloc.vec.Vec.remove Global names i
      ok (cont (names1, i))
    else let i2 ← i + 1#usize
         ok (cont (names, i2))
  else ok (done names)

/-- [frazil_large::coordinator::drop_names]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.drop_names_loop
  (names : alloc.vec.Vec view.Name) (batch1 : Array Std.U8 64#usize)
  (i : Std.Usize) :
  Result (alloc.vec.Vec view.Name)
  := do
  loop
    (fun (names1, i1) => coordinator.drop_names_loop.body batch1 names1 i1)
    (names, i)

/-- [frazil_large::coordinator::drop_names]:
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.drop_names
  (names : alloc.vec.Vec view.Name) (batch1 : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec view.Name)
  := do
  coordinator.drop_names_loop names batch1 0#usize

/-- [frazil_large::coordinator::whole]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.whole_loop0_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (j : Std.Usize) (iter : core.ops.range.Range Std.Usize) (len : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done len)
  | some a2 =>
    let i6 ←
      commit.sent_bytes
        {
          t := i,
          terms := { n := i1, f := i2, slots := i3, base := i4, numbers := a },
          panels := a1,
          digits := i5,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        } a2 j
    let len1 ← len + i6
    ok (cont (iter1, len1))

/-- [frazil_large::coordinator::whole]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.whole_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (j : Std.Usize)
  (len : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, len1) => coordinator.whole_loop0_loop0.body i i1 i2 i3 i4 a a1
      i5 b b1 b2 b3 j iter1 len1)
    (iter, len)

/-- [frazil_large::coordinator::whole]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.whole_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (count : Std.Usize) (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let len ←
      coordinator.whole_loop0_loop0 { start := 0#usize, «end» := count } i i1
        i2 i3 i4 a a1 i5 b b1 b2 b3 j 0#usize
    let v ← Slice.index_usize messages j
    let i6 := alloc.vec.Vec.len v
    ok (cont (iter1, good && (i6 = len)))

/-- [frazil_large::coordinator::whole]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.whole_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (count : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.whole_loop0.body i i1 i2 i3 i4 a a1 i5 b
      b1 b2 b3 count messages iter1 good1)
    (iter, good)

/-- [frazil_large::coordinator::whole]:
    Source: 'frazil-large/src/coordinator.rs' -/
@[reducible]
def _root_.frazil_large.coordinator.whole
  (p : profile.Profile) (count : Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result Bool
  := do
  coordinator.whole_loop0 { start := 0#usize, «end» := p.terms.n } p.t
    p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers p.panels
    p.digits p.chain p.groups p.absent p.few count messages true

/-- [frazil_large::coordinator::opening]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.opening
  (p : profile.Profile) (coin : view.Name) :
  Result (alloc.vec.Vec Std.U8)
  := do
  if p.chain
  then
    let s ← lift (Array.to_slice (Std.Array.empty (Slice Std.U8)))
    coordinator.sums.entry view.LIST coin s
  else
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ view.LIST ] : Array Std.U8
        1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [frazil_large::coordinator::read_points]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.read_points_loop.body
  (tail : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (x : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (alloc.vec.Vec
    (Array Std.U64 8#usize)))) (Slice (alloc.vec.Vec (Array Std.U64 8#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let (v, index_mut_back) ← Slice.index_mut_usize x i
    let i1 ← view.POINT * i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) tail { start := i1 }
    let a ← view.take_point s
    let v1 ← alloc.vec.Vec.push v a
    let s1 := index_mut_back v1
    ok (cont (iter1, s1))

/-- [frazil_large::coordinator::read_points]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.read_points_loop
  (iter : core.ops.range.Range Std.Usize)
  (x : Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  (tail : alloc.vec.Vec Std.U8) :
  Result (Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  loop
    (fun (iter1, x1) => coordinator.read_points_loop.body tail iter1 x1)
    (iter, x)

/-- [frazil_large::coordinator::read_points]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.read_points
  (run : coordinator.Run) (p : (Std.Usize × Bool)) (key1 : Slice Std.U8)
  (wrapped : Slice Std.U8) (x : Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  :
  Result (coordinator.Run × (Slice (alloc.vec.Vec (Array Std.U64 8#usize))))
  := do
  let (signer, keeper) := p
  let tail ← alloc.slice.Slice.to_vec core.clone.CloneU8 wrapped
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut tail)
  let s1 ← view.wrap run.d signer key1 s
  let i := Slice.len x
  let i1 ← lift (UScalar.cast_fromBool .Usize keeper)
  let i2 ← i * i1
  let tail1 := deref_mut_back s1
  let x1 ←
    coordinator.read_points_loop { start := 0#usize, «end» := i2 } x tail1
  let a ← view.chain run.d signer key1
  let v ← alloc.vec.Vec.push run.chains a
  ok ({ run with chains := v }, x1)

/-- [frazil_large::coordinator::polynomials]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.polynomials_loop.body
  (p : profile.Profile) (signers : Slice Std.Usize)
  (x : Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let v ← Slice.index_usize x i
    let s := alloc.vec.Vec.deref v
    let v1 ← coordinator.sums.polynomial p signers s
    let s1 := alloc.vec.Vec.deref v1
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1))

/-- [frazil_large::coordinator::polynomials]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.polynomials_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (signers : Slice Std.Usize)
  (x : Slice (alloc.vec.Vec (Array Std.U64 8#usize)))
  (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.polynomials_loop.body p signers x iter1
      out1)
    (iter, out)

/-- [frazil_large::coordinator::polynomials]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.polynomials
  (p : profile.Profile) (signers : Slice Std.Usize)
  (x : Slice (alloc.vec.Vec (Array Std.U64 8#usize))) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i := Slice.len x
  coordinator.polynomials_loop { start := 0#usize, «end» := i } p signers x
    (alloc.vec.Vec.new Std.U8)

/-- [frazil_large::coordinator::ending]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.ending
  (run : coordinator.Run) (keys : Option (alloc.vec.Vec Std.U8))
  (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  match keys with
  | none =>
    let s ← lift (Array.to_slice (Std.Array.empty (Slice Std.U8)))
    coordinator.sums.entry view.CLOSE run.coin s
  | some keys1 =>
    let i1 ← lift (UScalar.cast .U8 run.opened)
    let i2 ← i1 - 1#u8
    let s ← lift (Array.to_slice (Array.make 1#usize [ i2 ]))
    let i3 ← 32#usize * i
    let i4 ← i + 1#usize
    let i5 ← 32#usize * i4
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        keys1 { start := i3, «end» := i5 }
    let s2 ← lift (Array.to_slice (Array.make 2#usize [ s, s1 ]))
    coordinator.sums.entry view.SHOW run.coin s2

/-- [frazil_large::coordinator::add_macs]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.add_macs_loop.body
  (j : Std.Usize) (b : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (macs : Slice (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.U8
    32#usize))) (Slice (Array Std.U8 32#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done macs)
  | some i =>
    let i1 ← Slice.index_usize b i
    let i2 ← i / 32#usize
    let i3 ← i / 32#usize
    let i4 ← lift (UScalar.cast_fromBool .Usize (i3 >= j))
    let i5 ← i2 + i4
    let i6 ← i % 32#usize
    let a ← Slice.index_usize macs i5
    let i7 ← Array.index_usize a i6
    let i8 ← lift (i7 ^^^ i1)
    let (a1, index_mut_back) ← Slice.index_mut_usize macs i5
    let a2 ← Array.update a1 i6 i8
    let s := index_mut_back a2
    ok (cont (iter1, s))

/-- [frazil_large::coordinator::add_macs]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.add_macs_loop
  (iter : core.ops.range.Range Std.Usize)
  (macs : Slice (Array Std.U8 32#usize)) (j : Std.Usize) (b : Slice Std.U8) :
  Result (Slice (Array Std.U8 32#usize))
  := do
  loop
    (fun (iter1, macs1) => coordinator.add_macs_loop.body j b iter1 macs1)
    (iter, macs)

/-- [frazil_large::coordinator::add_macs]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.add_macs
  (macs : Slice (Array Std.U8 32#usize)) (j : Std.Usize) (b : Slice Std.U8) :
  Result (Slice (Array Std.U8 32#usize))
  := do
  let i := Slice.len b
  coordinator.add_macs_loop { start := 0#usize, «end» := i } macs j b

/-- [frazil_large::coordinator::numbers]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.numbers_loop0_loop0.body
  (tails : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (x : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 8#usize))) (alloc.vec.Vec (Array Std.U64 8#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some j =>
    let v ← Slice.index_usize tails j
    let i1 ← view.POINT * i
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i1 }
    let a ← view.take_point s
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U64 8#usize)) x j
    let x1 := index_mut_back a
    ok (cont (iter1, x1))

/-- [frazil_large::coordinator::numbers]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.numbers_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (tails : Slice (alloc.vec.Vec Std.U8))
  (x : alloc.vec.Vec (Array Std.U64 8#usize)) (i : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 8#usize))
  := do
  loop
    (fun (iter1, x1) => coordinator.numbers_loop0_loop0.body tails i iter1 x1)
    (iter, x)

/-- [frazil_large::coordinator::numbers]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.numbers_loop0.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (signers : Slice Std.Usize) (tails : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U8)
  (x : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8) × (alloc.vec.Vec (Array Std.U64 8#usize))) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i6 =>
    let i7 := alloc.vec.Vec.len x
    let x1 ←
      coordinator.numbers_loop0_loop0 { start := 0#usize, «end» := i7 } tails x
        i6
    let s := alloc.vec.Vec.deref x1
    let i8 ←
      coordinator.sums.number
        {
          t := i,
          terms := { n := i1, f := i2, slots := i3, base := i4, numbers := a },
          panels := a1,
          digits := i5,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        } signers s
    let a2 ← lift (core.num.U64.to_le_bytes i8)
    let s1 ← lift (Array.to_slice a2)
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
    ok (cont (iter1, out1, x1))

/-- [frazil_large::coordinator::numbers]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.numbers_loop0
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (signers : Slice Std.Usize)
  (tails : Slice (alloc.vec.Vec Std.U8)) (out : alloc.vec.Vec Std.U8)
  (x : alloc.vec.Vec (Array Std.U64 8#usize)) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1, x1) => coordinator.numbers_loop0.body i i1 i2 i3 i4 a a1
      i5 b b1 b2 b3 signers tails iter1 out1 x1)
    (iter, out, x)

/-- [frazil_large::coordinator::numbers]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.numbers
  (p : profile.Profile) (signers : Slice Std.Usize)
  (tails : Slice (alloc.vec.Vec Std.U8)) (n : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← 8#usize * n
  let out := alloc.vec.Vec.with_capacity Std.U8 i
  let a := Array.repeat 8#usize 0#u64
  let i1 ← p.terms.f + 1#usize
  let x ←
    alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64) a
      i1
  coordinator.numbers_loop0 { start := 0#usize, «end» := n } p.t p.terms.n
    p.terms.f p.terms.slots p.terms.base p.terms.numbers p.panels p.digits
    p.chain p.groups p.absent p.few signers tails out x

/-- [frazil_large::coordinator::released]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.released
  (p : profile.Profile) (run : coordinator.Run) (first : Slice Std.U8)
  (second : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← lift (UScalar.cast .U8 run.asked)
  let i1 ← lift (UScalar.cast_fromBool .Usize p.chain)
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
      (Array.make 1#usize [ i ]) { «end» := i1 }
  let s1 ← lift (Array.to_slice (Array.make 3#usize [ s, first, second ]))
  coordinator.sums.entry view.RELEASE run.coin s1

/-- [frazil_large::coordinator::put_first]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.put_first
  (attempts : alloc.vec.Vec (view.Name × coordinator.Kept))
  («name» : view.Name) (kept : coordinator.Kept) :
  Result (alloc.vec.Vec (view.Name × coordinator.Kept))
  := do
  let i := alloc.vec.Vec.len attempts
  let i1 ← i + 1#usize
  let all := alloc.vec.Vec.with_capacity (view.Name × coordinator.Kept) i1
  let all1 ← alloc.vec.Vec.push all («name», kept)
  let (all2, _) ← alloc.vec.Vec.append Global all1 attempts
  ok all2

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::new]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.new
  (group : key.Group) :
  Result (core.result.Result coordinator.Coordinator seed_engine.Abort)
  := do
  if group.profile.few
  then ok (core.result.Result.Err seed_engine.Abort.Order)
  else
    let s := alloc.vec.Vec.deref group.pk
    let o ← mldsa.verify.PublicKey.expand mldsa.params.Set.MlDsa65 s
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Malformed)
    | some verifier =>
      let g ← key.Group.Insts.CoreCloneClone.clone group
      let ot ← view.offsets group
      let c ← coordinator.Counts.Insts.CoreDefaultDefault.default
      let (b, i, i1) ←
        if group.profile.chain
        then ok (true, 3#usize, 3#usize)
        else ok (false, 1#usize, 1#usize)
      let v ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
          (alloc.vec.Vec.new Std.U8) group.profile.terms.n
      ok (core.result.Result.Ok
        {
          group := g,
          table := ot,
          verifier,
          counts := c,
          schedule := (i, i1),
          attempts := (alloc.vec.Vec.new (view.Name × coordinator.Kept)),
          coins := (alloc.vec.Vec.new view.Name),
          kits := (alloc.vec.Vec.new view.Name),
          owed := v,
          taken := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
          next := { group.profile with chain := b },
          seats := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × items.Seat)),
          loads :=
            (alloc.vec.Vec.new ((Array Std.U8 64#usize) × profile.Profile)),
          work := none,
          task := none,
          run := none,
          without := 0#u64
        })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::reschedule]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.reschedule
  (self : coordinator.Coordinator) (length : Std.Usize) (width : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  if length = 0#usize
  then ok (core.result.Result.Err seed_engine.Abort.Order, self)
  else
    if width = 0#usize
    then ok (core.result.Result.Err seed_engine.Abort.Order, self)
    else
      let (b, i) ←
        if self.group.profile.chain
        then ok (true, profile.MOST_POSITIONS)
        else ok (false, 1#usize)
      if length > i
      then
        ok (core.result.Result.Err seed_engine.Abort.Order,
          {
            self
              with
              group :=
                {
                  self.group
                    with
                    profile := { self.group.profile with chain := b }
                }
          })
      else
        ok (core.result.Result.Ok (),
          {
            self
              with
              group :=
                {
                  self.group
                    with
                    profile := { self.group.profile with chain := b }
                },
              schedule := (length, width)
          })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::free]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.free
  (self : coordinator.Coordinator) : Result (Array Std.Usize 2#usize) := do
  let i := alloc.vec.Vec.len self.attempts
  let i1 := alloc.vec.Vec.len self.kits
  ok (Array.make 2#usize [ i, i1 ])

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::seat]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.seat
  (self : coordinator.Coordinator) (members : Slice Std.Usize)
  (slots : Std.Usize) :
  Result ((core.result.Result Unit seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ← profile.Profile.among self.group.profile members slots
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some next =>
    if self.group.profile.absent
    then ok (core.result.Result.Ok (), { self with next })
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::load]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.load_loop.body
  (p : profile.Profile)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (members : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : Option (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Option (Array Std.U8
    64#usize))) (Option (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (_, «from») ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × profile.Profile)) v i
    let b := core.option.Option.is_none out
    if b
    then
      if «from».terms.slots = p.terms.slots
      then
        let s := alloc.vec.Vec.deref members
        let b1 ← profile.Profile.holds «from» s
        if b1
        then
          let (a, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
              Std.U8 64#usize) × profile.Profile)) v i
          ok (cont (iter1, some a))
        else ok (cont (iter1, out))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::load]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.load_loop
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (out : Option (Array Std.U8 64#usize)) (members : alloc.vec.Vec Std.Usize) :
  Result (Option (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.load_loop.body p v members
      iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::load]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.load
  (self : coordinator.Coordinator) :
  Result (Option (Array Std.U8 64#usize))
  := do
  let members ← profile.Profile.members self.next
  let i := alloc.vec.Vec.len self.loads
  let out ←
    coordinator.Coordinator.load_loop { start := 0#usize, «end» := i }
      self.next self.loads none members
  let b := core.option.Option.is_some out
  if b
  then ok out
  else
    if self.group.profile.absent
    then ok out
    else let a := Array.repeat 64#usize 0#u8
         ok (some a)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::works_on]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.works_on
  (self : coordinator.Coordinator) (load : Array Std.U8 64#usize) :
  Result Bool
  := do
  match self.work with
  | none => ok false
  | some t =>
    let (_, order, seat) := t
    let b ← items.Order.attempts order
    if b
    then
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 seat.load load
    else ok false

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::has]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.has_loop0.body
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (batch1 : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        coordinator.Kept)) v k
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch batch1
    ok (cont (iter1, out || b))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::has]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.has_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.has_loop0.body v batch1 iter1
      out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::has]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.has_loop1.body
  (v : alloc.vec.Vec view.Name) (batch1 : Array Std.U8 64#usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some k =>
    let n ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Name) v k
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch batch1
    ok (cont (iter1, out || b))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::has]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.has_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec view.Name)
  (batch1 : Array Std.U8 64#usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.has_loop1.body v batch1 iter1
      out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::has]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.has
  (self : coordinator.Coordinator) (batch1 : Array Std.U8 64#usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.attempts
  let out ←
    coordinator.Coordinator.has_loop0 { start := 0#usize, «end» := i }
      self.attempts batch1 false
  let i1 := alloc.vec.Vec.len self.kits
  coordinator.Coordinator.has_loop1 { start := 0#usize, «end» := i1 } 
    self.kits batch1 out

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::owe]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.owe_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (drop : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some i4 =>
    let i5 ←
      large_engine.points.Terms.number
        { n := i, f := i1, slots := i2, base := i3, numbers := a } i4
    let (v, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) self.owed i5
    let s := alloc.vec.Vec.deref drop
    let v1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
    let v2 := index_mut_back v1
    ok (cont (iter1, { self with owed := v2 }))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::owe]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.owe_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (a : Array Std.U8 256#usize) (drop : alloc.vec.Vec Std.U8) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.owe_loop.body i i1 i2 i3 a
      drop iter1 self1)
    (iter, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::owe]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.owe
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (p : profile.Profile) :
  Result coordinator.Coordinator
  := do
  let s ← lift (Array.to_slice (Std.Array.empty (Slice Std.U8)))
  let drop ←
    coordinator.sums.entry view.DROP { batch := digest, index := 0#usize } s
  coordinator.Coordinator.owe_loop { start := 0#usize, «end» := p.terms.n }
    self p.terms.n p.terms.f p.terms.slots p.terms.base p.terms.numbers drop

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::owe_drop]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.owe_drop_loop.body
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (k : Std.Usize) :
  Result (ControlFlow Std.Usize (key.Group × moulin_core.pick.OffsetTable ×
    mldsa.verify.PublicKey × coordinator.Counts × (Std.Usize × Std.Usize) ×
    (alloc.vec.Vec (view.Name × coordinator.Kept)) × (alloc.vec.Vec view.Name)
    × (alloc.vec.Vec view.Name) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)) × profile.Profile × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × items.Seat)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × profile.Profile)) × (Option (large_engine.relay.Relay ×
    items.Order × items.Seat)) × (Option ((alloc.vec.Vec Std.Usize) × (Array
    Std.U8 64#usize))) × (Option coordinator.Run) × Std.U64 × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.seats
  if k < i
  then
    let (a, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × items.Seat)) self.seats k
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a digest
    if b
    then let k1 ← k + 1#usize
         ok (cont k1)
    else
      ok (done (self.group, self.table, self.verifier, self.counts,
        self.schedule, self.attempts, self.coins, self.kits, self.owed,
        self.taken, self.next, self.seats, self.loads, self.work, self.task,
        self.run, self.without, k))
  else
    ok (done (self.group, self.table, self.verifier, self.counts,
      self.schedule, self.attempts, self.coins, self.kits, self.owed,
      self.taken, self.next, self.seats, self.loads, self.work, self.task,
      self.run, self.without, k))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::owe_drop]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.owe_drop_loop
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (k : Std.Usize) :
  Result (key.Group × moulin_core.pick.OffsetTable × mldsa.verify.PublicKey ×
    coordinator.Counts × (Std.Usize × Std.Usize) × (alloc.vec.Vec (view.Name ×
    coordinator.Kept)) × (alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name)
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)) × profile.Profile × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    items.Seat)) × (alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
    × (Option (large_engine.relay.Relay × items.Order × items.Seat)) × (Option
    ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × Std.U64 × Std.Usize)
  := do
  loop
    (fun k1 => coordinator.Coordinator.owe_drop_loop.body self digest k1)
    k

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::owe_drop]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.owe_drop
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize) :
  Result coordinator.Coordinator
  := do
  let (g, ot, pk, c, p, v, v1, v2, v3, v4, p1, v5, v6, o, o1, o2, i, k) ←
    coordinator.Coordinator.owe_drop_loop self digest 0#usize
  let i1 := alloc.vec.Vec.len v5
  if k < i1
  then
    let ((_, seat), v7) ← alloc.vec.Vec.remove Global v5 k
    coordinator.Coordinator.owe
      {
        group := g,
        table := ot,
        verifier := pk,
        counts := c,
        schedule := p,
        attempts := v,
        coins := v1,
        kits := v2,
        owed := v3,
        taken := v4,
        next := p1,
        seats := v7,
        loads := v6,
        work := o,
        task := o1,
        run := o2,
        without := i
      } digest seat.profile
  else
    ok
      {
        group := g,
        table := ot,
        verifier := pk,
        counts := c,
        schedule := p,
        attempts := v,
        coins := v1,
        kits := v2,
        owed := v3,
        taken := v4,
        next := p1,
        seats := v5,
        loads := v6,
        work := o,
        task := o1,
        run := o2,
        without := i
      }

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::end]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.end_loop0.body
  (n : view.Name)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec view.Picked)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (i : Std.Usize) (i1 : Std.Usize)
  (keys : Option (alloc.vec.Vec Std.U8)) (signers : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v3)
  | some i2 =>
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i2
    let (v4, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) v3 i3
    let v5 ←
      coordinator.ending
        {
          coin := n,
          positions := v,
          d := a,
          picks := v1,
          chains := v2,
          opened := i,
          asked := i1
        } keys i2
    let s := alloc.vec.Vec.deref v5
    let v6 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v4 s
    let v7 := index_mut_back v6
    ok (cont (iter1, v7))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::end]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.end_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (n : view.Name)
  (v1 : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (a : Array Std.U8 64#usize) (v2 : alloc.vec.Vec view.Picked)
  (v3 : alloc.vec.Vec (Array Std.U8 64#usize)) (i : Std.Usize) (i1 : Std.Usize)
  (keys : Option (alloc.vec.Vec Std.U8)) (signers : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, v4) => coordinator.Coordinator.end_loop0.body n v1 a v2 v3 i
      i1 keys signers iter1 v4)
    (iter, v)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::end]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.end_loop1.body
  (keep : Std.Usize)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (v1 : alloc.vec.Vec (view.Name × coordinator.Kept))
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((alloc.vec.Vec (view.Name × coordinator.Kept ×
    view.Name)) × (alloc.vec.Vec (view.Name × coordinator.Kept)) ×
    (alloc.vec.Vec (Array Std.U8 64#usize))) ((alloc.vec.Vec (view.Name ×
    coordinator.Kept)) × (alloc.vec.Vec (Array Std.U8 64#usize))))
  := do
  let (o, v2) ← alloc.vec.Vec.pop Global v
  match o with
  | none => ok (done (v1, batches))
  | some t =>
    let («name», kept, kit) := t
    let s ←
      lift (Array.to_slice (Array.make 2#usize [ «name».batch, kit.batch ]))
    let batches1 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 64#usize
        core.clone.CloneU8) batches s
    let i := alloc.vec.Vec.len v2
    if i >= keep
    then
      let v3 ← coordinator.put_first v1 «name» kept
      ok (cont (v2, v3, batches1))
    else ok (cont (v2, v1, batches1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::end]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.end_loop1
  (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (v1 : alloc.vec.Vec (view.Name × coordinator.Kept)) (keep : Std.Usize)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result ((alloc.vec.Vec (view.Name × coordinator.Kept)) × (alloc.vec.Vec
    (Array Std.U8 64#usize)))
  := do
  loop
    (fun (v2, v3, batches1) => coordinator.Coordinator.end_loop1.body keep v2
      v3 batches1)
    (v, v1, batches)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::end]: loop body 2:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.end_loop2.body
  (batches : alloc.vec.Vec (Array Std.U8 64#usize))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some b =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        Std.U8 64#usize)) batches { «end» := b }
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) batches b
    let b1 ←
      core.slice.Slice.contains (Array.Insts.CoreCmpPartialEqArray 64#usize
        core.cmp.PartialEqU8) s a
    if b1
    then ok (cont (iter1, self))
    else
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) batches b
      let b2 ← coordinator.Coordinator.has self a1
      if b2
      then ok (cont (iter1, self))
      else
        let a2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) batches b
        let v ← coordinator.drop_names self.coins a2
        let a3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
            Std.U8 64#usize)) batches b
        let self1 ←
          coordinator.Coordinator.owe_drop { self with coins := v } a3
        ok (cont (iter1, self1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::end]: loop 2:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.end_loop2
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (batches : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.end_loop2.body batches iter1
      self1)
    (iter, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::end]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.end
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (keys : Option (alloc.vec.Vec Std.U8)) :
  Result coordinator.Coordinator
  := do
  let (o, signers) ←
    match self.task with
    | none => ok (none, alloc.vec.Vec.new Std.Usize)
    | some task =>
      do
      let (v, _) := task
      let v1 ← alloc.vec.CloneVec.clone core.clone.CloneUsize v
      ok (self.task, v1)
  let n := alloc.vec.Vec.len run.positions
  let (b, i) ←
    if self.group.profile.chain
    then let i1 := alloc.vec.Vec.len signers
         ok (true, i1)
    else
      do
      let i1 ←
        if run.opened = 0#usize
        then ok (alloc.vec.Vec.len signers)
        else ok 0#usize
      ok (false, i1)
  let v ←
    coordinator.Coordinator.end_loop0 { start := 0#usize, «end» := i }
      self.owed run.coin run.positions run.d run.picks run.chains run.opened
      run.asked keys signers
  let b1 := core.option.Option.is_some keys
  let keep ← if b1
             then ok run.opened
             else ok n
  let i1 ← Array.index_usize self.counts.spent 0#usize
  let i2 ← lift (UScalar.cast .U64 keep)
  let i3 ← i1 + i2
  let i4 ← Array.index_usize self.counts.spent 1#usize
  let i5 ← lift (UScalar.cast .U64 n)
  let i6 ← i4 + i5
  let a ← Array.update self.counts.spent 0#usize i3
  let a1 ← Array.update a 1#usize i6
  let (v1, batches) ←
    coordinator.Coordinator.end_loop1 run.positions self.attempts keep
      (alloc.vec.Vec.new (Array Std.U8 64#usize))
  let i7 := alloc.vec.Vec.len batches
  coordinator.Coordinator.end_loop2 { start := 0#usize, «end» := i7 }
    {
      self
        with
        group :=
          { self.group with profile := { self.group.profile with chain := b } },
        counts := { self.counts with spent := a1 },
        attempts := v1,
        owed := v,
        task := o
    } batches

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::abandon]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.abandon
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.run
  match o with
  | none => ok { self with run := o1 }
  | some run => coordinator.Coordinator.end { self with run := o1 } run none

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::fail]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none => ok { self with work := o1 }
  | some t =>
    let (relay, _, seat) := t
    let b ← large_engine.relay.Relay.ended relay
    if b
    then
      let s := alloc.vec.Vec.deref self.taken
      let a ← large_engine.relay.Relay.digest relay
      let b1 ← coordinator.meets s a
      if b1
      then ok { self with work := o1 }
      else
        let a1 ← large_engine.relay.Relay.digest relay
        coordinator.Coordinator.owe { self with work := o1 } a1 seat.profile
    else ok { self with work := o1 }

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::forget]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.forget_loop.body
  (batch1 : Array Std.U8 64#usize) (self : coordinator.Coordinator)
  (i : Std.Usize) :
  Result (ControlFlow (coordinator.Coordinator × Std.Usize) (key.Group ×
    moulin_core.pick.OffsetTable × mldsa.verify.PublicKey × coordinator.Counts
    × (Std.Usize × Std.Usize) × (alloc.vec.Vec (view.Name × coordinator.Kept))
    × (alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    profile.Profile × (alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile)) × (Option
    (large_engine.relay.Relay × items.Order × items.Seat)) × (Option
    ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × Std.U64))
  := do
  let i1 := alloc.vec.Vec.len self.attempts
  if i < i1
  then
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        coordinator.Kept)) self.attempts i
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 n.batch batch1
    if b
    then
      let (_, v) ← alloc.vec.Vec.remove Global self.attempts i
      ok (cont ({ self with attempts := v }, i))
    else let i2 ← i + 1#usize
         ok (cont (self, i2))
  else
    ok (done (self.group, self.table, self.verifier, self.counts,
      self.schedule, self.attempts, self.coins, self.kits, self.owed,
      self.taken, self.next, self.seats, self.loads, self.work, self.task,
      self.run, self.without))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::forget]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.forget_loop
  (self : coordinator.Coordinator) (batch1 : Array Std.U8 64#usize)
  (i : Std.Usize) :
  Result (key.Group × moulin_core.pick.OffsetTable × mldsa.verify.PublicKey ×
    coordinator.Counts × (Std.Usize × Std.Usize) × (alloc.vec.Vec (view.Name ×
    coordinator.Kept)) × (alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name)
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)) × profile.Profile × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    items.Seat)) × (alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
    × (Option (large_engine.relay.Relay × items.Order × items.Seat)) × (Option
    ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × Std.U64)
  := do
  loop
    (fun (self1, i1) => coordinator.Coordinator.forget_loop.body batch1 self1
      i1)
    (self, i)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::forget]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.forget
  (self : coordinator.Coordinator) (batch1 : Array Std.U8 64#usize) :
  Result coordinator.Coordinator
  := do
  let (g, ot, pk, c, p, v, v1, v2, v3, v4, p1, v5, v6, o, o1, o2, i) ←
    coordinator.Coordinator.forget_loop self batch1 0#usize
  let v7 ← coordinator.drop_names v1 batch1
  let v8 ← coordinator.drop_names v2 batch1
  coordinator.Coordinator.owe_drop
    {
      group := g,
      table := ot,
      verifier := pk,
      counts := c,
      schedule := p,
      attempts := v,
      coins := v7,
      kits := v8,
      owed := v3,
      taken := v4,
      next := p1,
      seats := v5,
      loads := v6,
      work := o,
      task := o1,
      run := o2,
      without := i
    } batch1

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::unload]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.unload_loop0.body
  (self : coordinator.Coordinator) (load : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (ControlFlow Std.Usize (key.Group × moulin_core.pick.OffsetTable ×
    mldsa.verify.PublicKey × coordinator.Counts × (Std.Usize × Std.Usize) ×
    (alloc.vec.Vec (view.Name × coordinator.Kept)) × (alloc.vec.Vec view.Name)
    × (alloc.vec.Vec view.Name) × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (Array Std.U8 64#usize)) × profile.Profile × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × items.Seat)) × (alloc.vec.Vec ((Array Std.U8
    64#usize) × profile.Profile)) × (Option (large_engine.relay.Relay ×
    items.Order × items.Seat)) × (Option ((alloc.vec.Vec Std.Usize) × (Array
    Std.U8 64#usize))) × (Option coordinator.Run) × Std.U64 × Std.Usize))
  := do
  let i := alloc.vec.Vec.len self.loads
  if «at» < i
  then
    let (a, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × profile.Profile)) self.loads «at»
    let b ← core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a load
    if b
    then let at1 ← «at» + 1#usize
         ok (cont at1)
    else
      ok (done (self.group, self.table, self.verifier, self.counts,
        self.schedule, self.attempts, self.coins, self.kits, self.owed,
        self.taken, self.next, self.seats, self.loads, self.work, self.task,
        self.run, self.without, «at»))
  else
    ok (done (self.group, self.table, self.verifier, self.counts,
      self.schedule, self.attempts, self.coins, self.kits, self.owed,
      self.taken, self.next, self.seats, self.loads, self.work, self.task,
      self.run, self.without, «at»))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::unload]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.unload_loop0
  (self : coordinator.Coordinator) (load : Array Std.U8 64#usize)
  («at» : Std.Usize) :
  Result (key.Group × moulin_core.pick.OffsetTable × mldsa.verify.PublicKey ×
    coordinator.Counts × (Std.Usize × Std.Usize) × (alloc.vec.Vec (view.Name ×
    coordinator.Kept)) × (alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name)
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)) × profile.Profile × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    items.Seat)) × (alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
    × (Option (large_engine.relay.Relay × items.Order × items.Seat)) × (Option
    ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × Std.U64 × Std.Usize)
  := do
  loop
    (fun at1 => coordinator.Coordinator.unload_loop0.body self load at1)
    «at»

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::unload]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.unload_loop1.body
  (load : Array Std.U8 64#usize)
  (seats : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let (_, s) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × items.Seat)) seats k
    let b ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 s.load load
    if b
    then
      let (a, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
          Std.U8 64#usize) × items.Seat)) seats k
      let self1 ← coordinator.Coordinator.forget self a
      ok (cont (iter1, self1))
    else ok (cont (iter1, self))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::unload]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.unload_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (load : Array Std.U8 64#usize)
  (seats : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat)) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.unload_loop1.body load seats
      iter1 self1)
    (iter, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::unload]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.unload
  (self : coordinator.Coordinator) (load : Array Std.U8 64#usize) :
  Result coordinator.Coordinator
  := do
  let (g, ot, pk, c, p, v, v1, v2, v3, v4, p1, v5, v6, o, o1, o2, i, «at») ←
    coordinator.Coordinator.unload_loop0 self load 0#usize
  let i1 := alloc.vec.Vec.len v6
  if «at» = i1
  then
    ok
      {
        group := g,
        table := ot,
        verifier := pk,
        counts := c,
        schedule := p,
        attempts := v,
        coins := v1,
        kits := v2,
        owed := v3,
        taken := v4,
        next := p1,
        seats := v5,
        loads := v6,
        work := o,
        task := o1,
        run := o2,
        without := i
      }
  else
    let self1 ←
      coordinator.Coordinator.abandon
        {
          group := g,
          table := ot,
          verifier := pk,
          counts := c,
          schedule := p,
          attempts := v,
          coins := v1,
          kits := v2,
          owed := v3,
          taken := v4,
          next := p1,
          seats := v5,
          loads := v6,
          work := o,
          task := o1,
          run := o2,
          without := i
        }
    let b ← coordinator.Coordinator.works_on self1 load
    let self2 ← if b
                then coordinator.Coordinator.fail self1
                else ok self1
    let ((_, «from»), v7) ← alloc.vec.Vec.remove Global self2.loads «at»
    let seats ←
      alloc.vec.CloneVec.clone (BuiltinClone ((Array Std.U8 64#usize) ×
        items.Seat)) self2.seats
    let self3 ←
      coordinator.Coordinator.owe { self2 with loads := v7 } load «from»
    let i2 := alloc.vec.Vec.len seats
    coordinator.Coordinator.unload_loop1 { start := 0#usize, «end» := i2 }
      self3 load seats

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::prune]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.prune_loop.body
  (live : Slice Std.Usize)
  (seats : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (loads : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator) coordinator.Coordinator)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done self)
  | some k =>
    let i := alloc.vec.Vec.len seats
    let p ←
      if k < i
      then
        do
        let (_, s) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × items.Seat)) seats k
        ok s.profile
      else
        do
        let i1 := alloc.vec.Vec.len seats
        let i2 ← k - i1
        let (_, p1) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × profile.Profile)) loads i2
        ok p1
    let left ← coordinator.among p self.group.profile.terms.n live
    if left < p.t
    then
      let i1 := alloc.vec.Vec.len seats
      if k < i1
      then
        let (a, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × items.Seat)) seats k
        let self1 ← coordinator.Coordinator.forget self a
        ok (cont (iter1, self1))
      else
        if left < p.t
        then
          let i2 := alloc.vec.Vec.len seats
          let i3 ← k - i2
          let (a, _) ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
              Std.U8 64#usize) × profile.Profile)) loads i3
          let self1 ← coordinator.Coordinator.unload self a
          ok (cont (iter1, self1))
        else ok (cont (iter1, self))
    else
      if left < p.t
      then
        let i1 := alloc.vec.Vec.len seats
        let i2 ← k - i1
        let (a, _) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × profile.Profile)) loads i2
        let self1 ← coordinator.Coordinator.unload self a
        ok (cont (iter1, self1))
      else ok (cont (iter1, self))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::prune]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.prune_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (live : Slice Std.Usize)
  (seats : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (loads : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile)) :
  Result coordinator.Coordinator
  := do
  loop
    (fun (iter1, self1) => coordinator.Coordinator.prune_loop.body live seats
      loads iter1 self1)
    (iter, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::prune]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.prune
  (self : coordinator.Coordinator) (live : Slice Std.Usize) :
  Result coordinator.Coordinator
  := do
  let self1 ← coordinator.Coordinator.abandon self
  let seats ←
    alloc.vec.CloneVec.clone (BuiltinClone ((Array Std.U8 64#usize) ×
      items.Seat)) self1.seats
  let loads ←
    alloc.vec.CloneVec.clone (BuiltinClone ((Array Std.U8 64#usize) ×
      profile.Profile)) self1.loads
  let i := alloc.vec.Vec.len seats
  let i1 := alloc.vec.Vec.len loads
  let i2 ← i + i1
  coordinator.Coordinator.prune_loop { start := 0#usize, «end» := i2 } self1
    live seats loads

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::pay]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.pay_loop.body
  (self : coordinator.Coordinator) (j : Std.Usize) («at» : Std.Usize)
  (count : Std.Usize) :
  Result (ControlFlow (Std.Usize × Std.Usize) (key.Group ×
    moulin_core.pick.OffsetTable × mldsa.verify.PublicKey × coordinator.Counts
    × (Std.Usize × Std.Usize) × (alloc.vec.Vec (view.Name × coordinator.Kept))
    × (alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8 64#usize)) ×
    profile.Profile × (alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile)) × (Option
    (large_engine.relay.Relay × items.Order × items.Seat)) × (Option
    ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × Std.U64 × Std.Usize))
  := do
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.owed j
  let i := alloc.vec.Vec.len v
  if «at» < i
  then
    if count < party.MOST_ENTRIES
    then
      let v1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) self.owed j
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v1
          «at»
      let i2 ← if i1 = view.SHOW
               then ok 44#usize
               else ok 11#usize
      let at1 ← «at» + i2
      let count1 ← count + 1#usize
      ok (cont (at1, count1))
    else
      ok (done (self.group, self.table, self.verifier, self.counts,
        self.schedule, self.attempts, self.coins, self.kits, self.owed,
        self.taken, self.next, self.seats, self.loads, self.work, self.task,
        self.run, self.without, «at»))
  else
    ok (done (self.group, self.table, self.verifier, self.counts,
      self.schedule, self.attempts, self.coins, self.kits, self.owed,
      self.taken, self.next, self.seats, self.loads, self.work, self.task,
      self.run, self.without, «at»))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::pay]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.pay_loop
  (self : coordinator.Coordinator) (j : Std.Usize) («at» : Std.Usize)
  (count : Std.Usize) :
  Result (key.Group × moulin_core.pick.OffsetTable × mldsa.verify.PublicKey ×
    coordinator.Counts × (Std.Usize × Std.Usize) × (alloc.vec.Vec (view.Name ×
    coordinator.Kept)) × (alloc.vec.Vec view.Name) × (alloc.vec.Vec view.Name)
    × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    64#usize)) × profile.Profile × (alloc.vec.Vec ((Array Std.U8 64#usize) ×
    items.Seat)) × (alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
    × (Option (large_engine.relay.Relay × items.Order × items.Seat)) × (Option
    ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize))) × (Option
    coordinator.Run) × Std.U64 × Std.Usize)
  := do
  loop
    (fun (at1, count1) => coordinator.Coordinator.pay_loop.body self j at1
      count1)
    («at», count)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::pay]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.pay
  (self : coordinator.Coordinator) (j : Std.Usize) :
  Result ((alloc.vec.Vec Std.U8) × coordinator.Coordinator)
  := do
  let (g, ot, pk, c, p, v, v1, v2, v3, v4, p1, v5, v6, o, o1, o2, i, «at») ←
    coordinator.Coordinator.pay_loop self j 0#usize 0#usize
  let (v7, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) v3 j
  let (rest, v8) ← alloc.vec.Vec.split_off core.core.clone.CloneGlobal v7 «at»
  let v9 := index_mut_back v8
  let (v10, index_mut_back1) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
      (alloc.vec.Vec Std.U8)) v9 j
  let (v11, v12) := core.mem.replace v10 rest
  let v13 := index_mut_back1 v12
  ok (v11,
    {
      group := g,
      table := ot,
      verifier := pk,
      counts := c,
      schedule := p,
      attempts := v,
      coins := v1,
      kits := v2,
      owed := v13,
      taken := v4,
      next := p1,
      seats := v5,
      loads := v6,
      work := o,
      task := o1,
      run := o2,
      without := i
    })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::ask]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.ask_loop.body
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, self))
  | some i =>
    let i1 ← large_engine.points.Terms.number self.next.terms i
    let (v, self1) ← coordinator.Coordinator.pay self i1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, self1, out1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::ask]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.ask_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  loop
    (fun (iter1, self1, out1) => coordinator.Coordinator.ask_loop.body iter1
      self1 out1)
    (iter, self, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::ask]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.ask
  (self : coordinator.Coordinator) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × coordinator.Coordinator)
  := do
  let out :=
    alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) self.next.terms.n
  coordinator.Coordinator.ask_loop
    { start := 0#usize, «end» := self.next.terms.n } self out

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::seat_of]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.seat_of
  (self : coordinator.Coordinator) (order : items.Order) :
  Result (core.result.Result items.Seat seed_engine.Abort)
  := do
  let o ← coordinator.Coordinator.load self
  let b ← items.Order.attempts order
  if b
  then
    match o with
    | none => ok (core.result.Result.Err seed_engine.Abort.Order)
    | some load => ok (core.result.Result.Ok { profile := self.next, load })
  else
    let a := Array.repeat 64#usize 0#u8
    ok (core.result.Result.Ok { profile := self.next, load := a })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::request]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.request_loop.body
  (salts : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize)) × Bool) ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (all, good))
  | some j =>
    let v ← Slice.index_usize salts j
    let i := alloc.vec.Vec.len v
    if good && (i = 64#usize)
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) all j
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let v1 ← Slice.index_usize salts j
      let s1 := alloc.vec.Vec.deref v1
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let all1 := index_mut_back a1
      ok (cont (iter1, all1, true))
    else ok (cont (iter1, all, false))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::request]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.request_loop
  (iter : core.ops.range.Range Std.Usize)
  (salts : Slice (alloc.vec.Vec Std.U8))
  (all : alloc.vec.Vec (Array Std.U8 64#usize)) (good : Bool) :
  Result ((alloc.vec.Vec (Array Std.U8 64#usize)) × Bool)
  := do
  loop
    (fun (iter1, all1, good1) => coordinator.Coordinator.request_loop.body
      salts iter1 all1 good1)
    (iter, all, good)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::request]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.request
  (self : coordinator.Coordinator) (order : items.Order)
  (salts : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let r ← coordinator.Coordinator.seat_of self order
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := Array.repeat 64#usize 0#u8
    let i := Slice.len salts
    let all ←
      alloc.vec.from_elem (core.clone.CloneArray 64#usize core.clone.CloneU8) a
        i
    let i1 := Slice.len salts
    if i1 != val.profile.terms.n
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      let i2 := Slice.len salts
      let (all1, good) ←
        coordinator.Coordinator.request_loop { start := 0#usize, «end» := i2 }
          salts all true
      if good
      then
        let body ← items.Seat.body val self.group.profile order
        let r1 ← batch.plan val.profile order
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r2 ←
            large_engine.relay.Relay.new val1
              {
                kid := self.group.kid,
                setup := self.group.setup,
                body,
                salts := all1
              }
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let v ←
              large_engine.keys.Request.encode
                {
                  kid := self.group.kid,
                  setup := self.group.setup,
                  body,
                  salts := all1
                }
            ok (core.result.Result.Ok v,
              { self with work := (some (val2, order, val)) })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                seed_engine.Abort) residual
            ok (r3, self)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r2, self)
      else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
        residual
    ok (r1, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::batch]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.batch
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
    seed_engine.Abort) × coordinator.Coordinator)
  := do
  match self.work with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some t =>
    let (relay, o, s) := t
    let (r, relay1) ← large_engine.relay.Relay.impl.round relay messages
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let b ← large_engine.relay.Relay.ended relay1
      ok (core.result.Result.Ok (val, b),
        { self with work := (some (relay1, o, s)) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
          (core.convert.FromSame seed_engine.Abort) residual
      ok (r1, { self with work := (some (relay1, o, s)) })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sum]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.sum_loop0.body
  (messages : Slice (alloc.vec.Vec Std.U8)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) («name» : view.Name)
  (iter : core.ops.range.Range Std.Usize) («at» : Slice Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.Usize) ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))) ((Slice Std.Usize) × view.Name ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done («at», «name», parts))
  | some j =>
    let len ←
      commit.sent_bytes
        {
          t := i,
          terms := { n := i1, f := i2, slots := i3, base := i4, numbers := a },
          panels := a1,
          digits := i5,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        } «name».index j
    let v ← Slice.index_usize messages j
    let i6 ← Slice.index_usize «at» j
    let i7 ← Slice.index_usize «at» j
    let i8 ← i7 + len
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := i6, «end» := i8 }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let parts1 ← alloc.vec.Vec.push parts v1
    let i9 ← Slice.index_usize «at» j
    let i10 ← i9 + len
    let s1 ← Slice.update «at» j i10
    ok (cont (iter1, s1, parts1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sum]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.sum_loop0
  (iter : core.ops.range.Range Std.Usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  («name» : view.Name) (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((Slice Std.Usize) × view.Name × (alloc.vec.Vec (alloc.vec.Vec
    Std.U8)))
  := do
  loop
    (fun (iter1, at1, parts1) => coordinator.Coordinator.sum_loop0.body
      messages i i1 i2 i3 i4 a a1 i5 b b1 b2 b3 «name» iter1 at1 parts1)
    (iter, «at», parts)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sum]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.sum_loop1.body
  (w : alloc.vec.Vec Std.U16) (iter : core.ops.range.Range Std.Usize)
  (wide : alloc.vec.Vec Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U32)) (alloc.vec.Vec Std.U32))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wide)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) w i
    let i2 ← lift (UScalar.cast .U32 i1)
    let wide1 ← alloc.vec.Vec.push wide i2
    ok (cont (iter1, wide1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sum]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.sum_loop1
  (iter : core.ops.range.Range Std.Usize) (w : alloc.vec.Vec Std.U16)
  (wide : alloc.vec.Vec Std.U32) :
  Result (alloc.vec.Vec Std.U32)
  := do
  loop
    (fun (iter1, wide1) => coordinator.Coordinator.sum_loop1.body w iter1
      wide1)
    (iter, wide)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sum]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.sum
  (self : coordinator.Coordinator) (p : (profile.Profile × view.Name))
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : Slice Std.Usize)
  (made : alloc.vec.Vec (view.Name × coordinator.Kept))
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit seed_engine.Abort) × (Slice Std.Usize) ×
    (alloc.vec.Vec (view.Name × coordinator.Kept)) × (alloc.vec.Vec Std.U8))
  := do
  let (p1, «name») := p
  let «from» := alloc.vec.Vec.len out
  let (at1, name1, parts) ←
    coordinator.Coordinator.sum_loop0 { start := 0#usize, «end» := p1.terms.n }
      messages «at» p1.t p1.terms.n p1.terms.f p1.terms.slots p1.terms.base
      p1.terms.numbers p1.panels p1.digits p1.chain p1.groups p1.absent 
      p1.few «name» (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
  let s := alloc.vec.Vec.deref parts
  let r ← commit.add (self.group, p1) name1.index s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (e, w) := val
    let i := alloc.vec.Vec.len w
    let wide := alloc.vec.Vec.with_capacity Std.U32 i
    let i1 := alloc.vec.Vec.len w
    let wide1 ←
      coordinator.Coordinator.sum_loop1 { start := 0#usize, «end» := i1 } w
        wide
    let s1 := alloc.vec.Vec.deref wide1
    let out1 ← seed_engine.wire.put_values out s1 14#usize
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) out1 { start := «from» }
    let a ← view.attempt name1 s2
    let made1 ←
      alloc.vec.Vec.push made (name1,
        ({ e, w, d := a, slots := p1.terms.slots } : coordinator.Kept))
    ok (core.result.Result.Ok (), at1, made1, out1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, at1, made, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::add]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.add_loop0.body
  (seat : items.Seat) (g : key.Group) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (c : coordinator.Counts)
  (p : (Std.Usize × Std.Usize))
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v1 : alloc.vec.Vec view.Name) (v2 : alloc.vec.Vec view.Name)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (Array Std.U8 64#usize)) (p1 : profile.Profile)
  (v5 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i : Std.U64) (digest : Array Std.U8 64#usize)
  (messages : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) («at» : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (made : alloc.vec.Vec (view.Name × coordinator.Kept))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize) × (alloc.vec.Vec Std.U8) × (alloc.vec.Vec (view.Name ×
    coordinator.Kept)) × (core.result.Result Unit seed_engine.Abort))
    ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (view.Name × coordinator.Kept)) ×
    (core.result.Result Unit seed_engine.Abort)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (out, made, result))
  | some a =>
    let b ← core.result.Result.is_ok result
    if b
    then
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut «at»)
      let (result1, s1, made1, out1) ←
        coordinator.Coordinator.sum
          {
            group := g,
            table := ot,
            verifier := pk,
            counts := c,
            schedule := p,
            attempts := v,
            coins := v1,
            kits := v2,
            owed := v3,
            taken := v4,
            next := p1,
            seats := v5,
            loads := v6,
            work := o,
            task := o1,
            run := o2,
            without := i
          } (seat.profile, { batch := digest, index := a }) messages s made out
      let at1 := deref_mut_back s1
      ok (cont (iter1, at1, out1, made1, result1))
    else ok (cont (iter1, «at», out, made, result))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::add]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.add_loop0
  (seat : items.Seat) (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (ot : moulin_core.pick.OffsetTable) (pk : mldsa.verify.PublicKey)
  (c : coordinator.Counts) (p : (Std.Usize × Std.Usize))
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v1 : alloc.vec.Vec view.Name) (v2 : alloc.vec.Vec view.Name)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (Array Std.U8 64#usize)) (p1 : profile.Profile)
  (v5 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i : Std.U64) (digest : Array Std.U8 64#usize)
  (messages : Slice (alloc.vec.Vec Std.U8)) («at» : alloc.vec.Vec Std.Usize)
  (out : alloc.vec.Vec Std.U8)
  (made : alloc.vec.Vec (view.Name × coordinator.Kept))
  (result : core.result.Result Unit seed_engine.Abort) :
  Result ((alloc.vec.Vec Std.U8) × (alloc.vec.Vec (view.Name ×
    coordinator.Kept)) × (core.result.Result Unit seed_engine.Abort))
  := do
  loop
    (fun (iter1, at1, out1, made1, result1) =>
      coordinator.Coordinator.add_loop0.body seat g ot pk c p v v1 v2 v3 v4 p1
      v5 v6 o o1 o2 i digest messages iter1 at1 out1 made1 result1)
    (iter, «at», out, made, result)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::add]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.add_loop1.body
  (made : alloc.vec.Vec (view.Name × coordinator.Kept))
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name)) (alloc.vec.Vec view.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some a =>
    let (n, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        coordinator.Kept)) made a
    let v1 ← alloc.vec.Vec.push v n
    ok (cont (iter1, v1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::add]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.add_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec view.Name)
  (made : alloc.vec.Vec (view.Name × coordinator.Kept)) :
  Result (alloc.vec.Vec view.Name)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.add_loop1.body made iter1 v1)
    (iter, v)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::add]: loop body 2:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.add_loop2.body
  (digest : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec view.Name) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    view.Name)) (alloc.vec.Vec view.Name))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some index =>
    let v1 ← alloc.vec.Vec.push v ({ batch := digest, index } : view.Name)
    ok (cont (iter1, v1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::add]: loop 2:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.add_loop2
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec view.Name)
  (digest : Array Std.U8 64#usize) :
  Result (alloc.vec.Vec view.Name)
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.add_loop2.body digest iter1 v1)
    (iter, v)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::add]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.add
  (self : coordinator.Coordinator) (digest : Array Std.U8 64#usize)
  (p : (items.Order × items.Seat)) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (order, seat) := p
  let i ← lift (UScalar.cast_fromBool .Usize (¬ order.kits))
  let count ← order.count * i
  let «at» ←
    alloc.vec.from_elem core.clone.CloneUsize 0#usize seat.profile.terms.n
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) digest
      { «end» := 8#usize }
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 := alloc.vec.Vec.deref self.taken
  let b ← coordinator.meets s1 digest
  if b
  then ok (core.result.Result.Err seed_engine.Abort.Used, self)
  else
    let i1 := Slice.len messages
    if i1 != seat.profile.terms.n
    then ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
    else
      let b1 ← coordinator.whole seat.profile count messages
      if b1
      then
        let (out1, made, result) ←
          coordinator.Coordinator.add_loop0 seat
            { start := 0#usize, «end» := count } self.group self.table
            self.verifier self.counts self.schedule self.attempts self.coins
            self.kits self.owed self.taken self.next self.seats self.loads
            self.work self.task self.run self.without digest messages «at» out
            (alloc.vec.Vec.new (view.Name × coordinator.Kept))
            (core.result.Result.Ok ())
        let cf ← core.result.Result.Insts.CoreOpsTry.branch result
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let v ←
            coordinator.Coordinator.add_loop1
              { start := 0#usize, «end» := count } self.coins made
          let (v1, _) ← alloc.vec.Vec.append Global self.attempts made
          let v2 ← alloc.vec.Vec.push self.taken digest
          let b2 ← items.Order.loads order
          let (v3, v4) ←
            if b2
            then
              do
              let v5 ← alloc.vec.Vec.push self.loads (digest, seat.profile)
              ok (self.seats, v5)
            else
              do
              let v5 ← alloc.vec.Vec.push self.seats (digest, seat)
              ok (v5, self.loads)
          let i2 ← order.count - count
          let v5 ←
            coordinator.Coordinator.add_loop2 { start := 0#usize, «end» := i2 }
              self.kits digest
          ok (core.result.Result.Ok out1,
            {
              self
                with
                attempts := v1,
                coins := v,
                kits := v5,
                taken := v2,
                seats := v3,
                loads := v4
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame seed_engine.Abort)
              residual
          ok (r, self)
      else ok (core.result.Result.Err seed_engine.Abort.Malformed, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::committed]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.committed
  (self : coordinator.Coordinator) (messages : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.work
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with work := o1 })
  | some t =>
    let (relay, order, seat) := t
    let b ← large_engine.relay.Relay.ended relay
    if b
    then
      let a ← large_engine.relay.Relay.digest relay
      let (out, self1) ←
        coordinator.Coordinator.add { self with work := o1 } a (order, seat)
          messages
      let b1 ← core.result.Result.is_err out
      if b1
      then
        let b2 ← coordinator.used out
        if b2
        then ok (out, self1)
        else
          let a1 ← large_engine.relay.Relay.digest relay
          let self2 ← coordinator.Coordinator.owe self1 a1 seat.profile
          ok (out, self2)
      else ok (out, self1)
    else
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with work := o1 })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::discard]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.discard
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let v ←
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8)
      (alloc.vec.Vec.new Std.U8) self.group.profile.terms.n
  ok
    {
      self
        with
        attempts := (alloc.vec.Vec.new (view.Name × coordinator.Kept)),
        coins := (alloc.vec.Vec.new view.Name),
        kits := (alloc.vec.Vec.new view.Name),
        owed := v,
        seats := (alloc.vec.Vec.new ((Array Std.U8 64#usize) × items.Seat)),
        loads :=
          (alloc.vec.Vec.new ((Array Std.U8 64#usize) × profile.Profile)),
        work := none,
        task := none,
        run := none
    }

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::serves]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.serves_loop.body
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (batch1 : Array Std.U8 64#usize) (signers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let (a, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array Std.U8
        64#usize) × items.Seat)) v i
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a batch1
    let b1 : Bool ←
      if b
      then
        do
        let (_, s) ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ((Array
            Std.U8 64#usize) × items.Seat)) v i
        profile.Profile.holds s.profile signers
      else ok false
    ok (cont (iter1, out || b1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::serves]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.serves_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (batch1 : Array Std.U8 64#usize) (signers : Slice Std.Usize) (out : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.serves_loop.body v batch1
      signers iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::serves]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.serves
  (self : coordinator.Coordinator) (batch1 : Array Std.U8 64#usize)
  (signers : Slice Std.Usize) :
  Result Bool
  := do
  let i := alloc.vec.Vec.len self.seats
  coordinator.Coordinator.serves_loop { start := 0#usize, «end» := i }
    self.seats batch1 signers false

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::first_names]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.first_names_loop.body
  (self : coordinator.Coordinator) (names : Slice view.Name) (most : Std.Usize)
  (signers : Slice Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := alloc.vec.Vec.len out
    if i1 < most
    then
      let n ← Slice.index_usize names i
      let b ← coordinator.Coordinator.serves self n.batch signers
      if b
      then
        let i2 := alloc.vec.Vec.len out
        let i3 ← i - i2
        let out1 ← alloc.vec.Vec.push out i3
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::first_names]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.first_names_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (names : Slice view.Name) (most : Std.Usize) (signers : Slice Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.first_names_loop.body self
      names most signers iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::first_names]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.first_names
  (self : coordinator.Coordinator) (names : Slice view.Name) (most : Std.Usize)
  (signers : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := Slice.len names
  coordinator.Coordinator.first_names_loop { start := 0#usize, «end» := i }
    self names most signers (alloc.vec.Vec.new Std.Usize)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::first_attempts]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.first_attempts_loop.body
  (g : key.Group) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (c : coordinator.Counts)
  (p : (Std.Usize × Std.Usize))
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v1 : alloc.vec.Vec view.Name) (v2 : alloc.vec.Vec view.Name)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (Array Std.U8 64#usize)) (p1 : profile.Profile)
  (v5 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i : Std.U64) (signers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some i1 =>
    let i2 := alloc.vec.Vec.len out
    let (i3, _) := p
    if i2 < i3
    then
      let (n, _) ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
          coordinator.Kept)) v i1
      let b ←
        coordinator.Coordinator.serves
          {
            group := g,
            table := ot,
            verifier := pk,
            counts := c,
            schedule := p,
            attempts := v,
            coins := v1,
            kits := v2,
            owed := v3,
            taken := v4,
            next := p1,
            seats := v5,
            loads := v6,
            work := o,
            task := o1,
            run := o2,
            without := i
          } n.batch signers
      if b
      then
        let i4 := alloc.vec.Vec.len out
        let i5 ← i1 - i4
        let out1 ← alloc.vec.Vec.push out i5
        ok (cont (iter1, out1))
      else ok (cont (iter1, out))
    else ok (cont (iter1, out))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::first_attempts]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.first_attempts_loop
  (iter : core.ops.range.Range Std.Usize) (g : key.Group)
  (ot : moulin_core.pick.OffsetTable) (pk : mldsa.verify.PublicKey)
  (c : coordinator.Counts) (p : (Std.Usize × Std.Usize))
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v1 : alloc.vec.Vec view.Name) (v2 : alloc.vec.Vec view.Name)
  (v3 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v4 : alloc.vec.Vec (Array Std.U8 64#usize)) (p1 : profile.Profile)
  (v5 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i : Std.U64) (signers : Slice Std.Usize)
  (out : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.first_attempts_loop.body g ot
      pk c p v v1 v2 v3 v4 p1 v5 v6 o o1 o2 i signers iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::first_attempts]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.first_attempts
  (self : coordinator.Coordinator) (signers : Slice Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  let i := alloc.vec.Vec.len self.attempts
  coordinator.Coordinator.first_attempts_loop { start := 0#usize, «end» := i }
    self.group self.table self.verifier self.counts self.schedule self.attempts
    self.coins self.kits self.owed self.taken self.next self.seats self.loads
    self.work self.task self.run self.without signers (alloc.vec.Vec.new
    Std.Usize)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::resume]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.resume_loop0.body
  («at» : Array (alloc.vec.Vec Std.Usize) 3#usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v1 : alloc.vec.Vec view.Name)
  (positions : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (named : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name))
  (list1 : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (view.Name × coordinator.Kept)) × (alloc.vec.Vec view.Name) ×
    (alloc.vec.Vec (view.Name × coordinator.Kept × view.Name)) × (alloc.vec.Vec
    ((Array Std.U8 64#usize) × view.Name)) × (alloc.vec.Vec Std.U8))
    ((alloc.vec.Vec (view.Name × coordinator.Kept)) × (alloc.vec.Vec view.Name)
    × (alloc.vec.Vec (view.Name × coordinator.Kept × view.Name)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) × (alloc.vec.Vec
    Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, positions, named, list1))
  | some i =>
    let v2 ← Array.index_usize «at» 0#usize
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v2
        i
    let (p, v3) ← alloc.vec.Vec.remove Global v i1
    let v4 ← Array.index_usize «at» 1#usize
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v4
        i
    let (kit, v5) ← alloc.vec.Vec.remove Global v1 i2
    let («name», kept) := p
    let v6 ← view.Name.bytes «name» 8#usize
    let s := alloc.vec.Vec.deref v6
    let list2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 list1 s
    let v7 ← view.Name.bytes kit 8#usize
    let s1 := alloc.vec.Vec.deref v7
    let list3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 list2 s1
    let named1 ← alloc.vec.Vec.push named (kept.d, kit)
    let positions1 ← alloc.vec.Vec.push positions («name», kept, kit)
    ok (cont (iter1, v3, v5, positions1, named1, list3))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::resume]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.resume_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v1 : alloc.vec.Vec view.Name)
  («at» : Array (alloc.vec.Vec Std.Usize) 3#usize)
  (positions : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (named : alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name))
  (list1 : alloc.vec.Vec Std.U8) :
  Result ((alloc.vec.Vec (view.Name × coordinator.Kept)) × (alloc.vec.Vec
    view.Name) × (alloc.vec.Vec (view.Name × coordinator.Kept × view.Name)) ×
    (alloc.vec.Vec ((Array Std.U8 64#usize) × view.Name)) × (alloc.vec.Vec
    Std.U8))
  := do
  loop
    (fun (iter1, v2, v3, positions1, named1, list2) =>
      coordinator.Coordinator.resume_loop0.body «at» iter1 v2 v3 positions1
      named1 list2)
    (iter, v, v1, positions, named, list1)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::resume]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.resume_loop1.body
  (signers : alloc.vec.Vec Std.Usize) (list1 : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    (coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        signers i
    let (v, self1) ← coordinator.Coordinator.pay self i1
    let out1 ← alloc.vec.Vec.push out v
    let (v1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) out1 i
    let s := alloc.vec.Vec.deref list1
    let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
    let out2 := index_mut_back v2
    ok (cont (iter1, self1, out2))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::resume]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.resume_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (signers : alloc.vec.Vec Std.Usize) (list1 : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (coordinator.Coordinator × (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, self1, out1) => coordinator.Coordinator.resume_loop1.body
      signers list1 iter1 self1 out1)
    (iter, self, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::resume]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.resume
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (BuiltinClone ((alloc.vec.Vec
      Std.Usize) × (Array Std.U8 64#usize))) self.task
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Order, self)
  | some p =>
    match self.run with
    | none =>
      let (signers, mu) := p
      let s := alloc.vec.Vec.deref signers
      let v ← coordinator.Coordinator.first_attempts self s
      let s1 := alloc.vec.Vec.deref self.kits
      let (i, _) := self.schedule
      let s2 := alloc.vec.Vec.deref signers
      let v1 ← coordinator.Coordinator.first_names self s1 i s2
      let s3 := alloc.vec.Vec.deref self.coins
      let s4 := alloc.vec.Vec.deref signers
      let v2 ← coordinator.Coordinator.first_names self s3 1#usize s4
      let v3 ← Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 0#usize
      let i1 := alloc.vec.Vec.len v3
      let v4 ← Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 1#usize
      let i2 := alloc.vec.Vec.len v4
      let n ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 i2
      if n = 0#usize
      then
        let s5 := alloc.vec.Vec.deref signers
        let b ← profile.Profile.holds self.next s5
        if b
        then
          let v5 ← Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 0#usize
          let b1 ← alloc.vec.Vec.is_empty Global v5
          if b1
          then ok (core.result.Result.Ok (coordinator.Turn.Empty false), self)
          else
            let v6 ←
              Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 2#usize
            let b2 ← alloc.vec.Vec.is_empty Global v6
            ok (core.result.Result.Ok (coordinator.Turn.Empty (¬ b2)), self)
        else ok (core.result.Result.Err seed_engine.Abort.Order, self)
      else
        let v5 ← Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 2#usize
        let b ← alloc.vec.Vec.is_empty Global v5
        if b
        then
          let s5 := alloc.vec.Vec.deref signers
          let b1 ← profile.Profile.holds self.next s5
          if b1
          then
            let v6 ←
              Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 0#usize
            let b2 ← alloc.vec.Vec.is_empty Global v6
            if b2
            then
              ok (core.result.Result.Ok (coordinator.Turn.Empty false), self)
            else
              let v7 ←
                Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 2#usize
              let b3 ← alloc.vec.Vec.is_empty Global v7
              ok (core.result.Result.Ok (coordinator.Turn.Empty (¬ b3)), self)
          else ok (core.result.Result.Err seed_engine.Abort.Order, self)
        else
          let v6 ← Array.index_usize (Array.make 3#usize [ v, v1, v2 ]) 2#usize
          let i3 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              Std.Usize) v6 0#usize
          let (coin, v7) ← alloc.vec.Vec.remove Global self.coins i3
          let s5 := alloc.vec.Vec.deref signers
          let set ← profile.Profile.put_set self.group.profile s5
          let list1 ← coordinator.opening self.group.profile coin
          let (v8, v9, positions, named, list2) ←
            coordinator.Coordinator.resume_loop0
              { start := 0#usize, «end» := n } self.attempts self.kits
              (Array.make 3#usize [ v, v1, v2 ]) (alloc.vec.Vec.new (view.Name
              × coordinator.Kept × view.Name)) (alloc.vec.Vec.new ((Array
              Std.U8 64#usize) × view.Name)) list1
          let s6 := alloc.vec.Vec.deref set
          let list3 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 list2 s6
          let i4 := alloc.vec.Vec.len signers
          let (self1, out) ←
            coordinator.Coordinator.resume_loop1
              { start := 0#usize, «end» := i4 }
              { self with attempts := v8, coins := v7, kits := v9 } signers
              list3 (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
          let s7 := alloc.vec.Vec.deref set
          let s8 := alloc.vec.Vec.deref named
          let d ← view.list self1.group s7 mu coin s8
          let i5 ← self1.counts.lists + 1#u64
          ok (core.result.Result.Ok (coordinator.Turn.List out),
            {
              self1
                with
                counts := { self1.counts with lists := i5 },
                run :=
                  (some
                    {
                      coin,
                      positions,
                      d,
                      picks := (alloc.vec.Vec.new view.Picked),
                      chains := (alloc.vec.Vec.new (Array Std.U8 64#usize)),
                      opened := 0#usize,
                      asked := 0#usize
                    })
            })
    | some _ => ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::begin]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.begin
  (self : coordinator.Coordinator) (signers : Slice Std.Usize)
  (ctx : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ← mldsa.hash.mu self.group.tr ctx message
  match o with
  | none => ok (core.result.Result.Err seed_engine.Abort.Malformed, self)
  | some mu =>
    let b ← coordinator.rising self.group.profile signers
    if b
    then
      let self1 ← coordinator.Coordinator.abandon self
      let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize signers
      coordinator.Coordinator.resume { self1 with task := (some (v, mu)) }
    else ok (core.result.Result.Err seed_engine.Abort.Order, self)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::finish]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.finish_loop0.body
  (picked : view.Picked) (z : Slice Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 5#usize)) (view.Picked × (Array (Array Std.U32 256#usize)
    5#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (picked, sum))
  | some i =>
    let i1 ← Slice.index_usize z i
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        picked.shift i
    let i3 ← mldsa.ring.add i1 i2
    let i4 ← i / 256#usize
    let i5 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize sum i4
    let a1 ← Array.update a i5 i3
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::finish]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.finish_loop0
  (iter : core.ops.range.Range Std.Usize) (picked : view.Picked)
  (z : Slice Std.U32) (sum : Array (Array Std.U32 256#usize) 5#usize) :
  Result (view.Picked × (Array (Array Std.U32 256#usize) 5#usize))
  := do
  loop
    (fun (iter1, sum1) => coordinator.Coordinator.finish_loop0.body picked z
      iter1 sum1)
    (iter, sum)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::finish]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.finish_loop1.body
  (picked : view.Picked) (iter : core.ops.range.Range Std.Usize)
  (high : Array (Array Std.U32 256#usize) 6#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array Std.U32
    256#usize) 6#usize)) (view.Picked × (Array (Array Std.U32 256#usize)
    6#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (picked, high))
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8)
        picked.pick.w1 i
    let i2 ← i / 256#usize
    let i3 ← i % 256#usize
    let (a, index_mut_back) ← Array.index_mut_usize high i2
    let i4 ← lift (UScalar.cast .U32 i1)
    let a1 ← Array.update a i3 i4
    let a2 := index_mut_back a1
    ok (cont (iter1, a2))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::finish]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.finish_loop1
  (iter : core.ops.range.Range Std.Usize) (picked : view.Picked)
  (high : Array (Array Std.U32 256#usize) 6#usize) :
  Result (view.Picked × (Array (Array Std.U32 256#usize) 6#usize))
  := do
  loop
    (fun (iter1, high1) => coordinator.Coordinator.finish_loop1.body picked
      iter1 high1)
    (iter, high)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::finish]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.finish
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize)
  (picked : view.Picked) (z : Slice Std.U32) :
  Result (Option (alloc.vec.Vec Std.U8))
  := do
  let a := Array.repeat 256#usize 0#u32
  let sum := Array.repeat 5#usize a
  let a1 := Array.repeat 256#usize 0#u32
  let high := Array.repeat 6#usize a1
  let i ← mldsa.params.Set.sig_len mldsa.params.Set.MlDsa65
  let out ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let i1 ← Array.index_usize profile.PLACES 0#usize
  let (picked1, sum1) ←
    coordinator.Coordinator.finish_loop0 { start := 0#usize, «end» := i1 }
      picked z sum
  let i2 ← Array.index_usize profile.PLACES 1#usize
  let (picked2, high1) ←
    coordinator.Coordinator.finish_loop1 { start := 0#usize, «end» := i2 }
      picked1 high
  let s ← lift (Array.to_slice picked2.pick.ctilde)
  let s1 ← lift (Array.to_slice sum1)
  let s2 ← lift (Array.to_slice high1)
  let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut out)
  let (good, s4) ← mldsa.verify.PublicKey.assemble self.verifier s s1 s2 s3
  if good
  then
    let out1 := deref_mut_back s4
    let s5 := alloc.vec.Vec.deref out1
    let b ← mldsa.verify.PublicKey.verify_mu self.verifier mu s5
    if b
    then ok (some out1)
    else ok none
  else ok none

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::body]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.body_loop0.body
  (a : Array Std.U8 64#usize) (v : alloc.vec.Vec (Array Std.U8 64#usize))
  (i : Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  («to» : Std.Usize) (signers : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (b : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (parts, b))
  | some j =>
    let v1 ← Slice.index_usize answers j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := «from», «end» := «to» }
    let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let parts1 ← alloc.vec.Vec.push parts v2
    if b
    then
      let i1 ← Slice.index_usize signers j
      let a1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 64#usize)) v j
      let (v3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) parts1 j
      let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v3)
      let s2 ← view.hide a i i1 a1 s1
      let v4 := deref_mut_back s2
      let parts2 := index_mut_back v4
      ok (cont (iter1, parts2, true))
    else ok (cont (iter1, parts1, false))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::body]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.body_loop0
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (i : Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) («from» : Std.Usize)
  («to» : Std.Usize) (signers : Slice Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (b : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, parts1, b1) => coordinator.Coordinator.body_loop0.body a v i
      answers «from» «to» signers iter1 parts1 b1)
    (iter, parts, b)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::body]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.body_loop1.body
  (a : Array Std.U8 64#usize) (i : Std.Usize) (signers : Slice Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (cut : Std.Usize)
  (keys : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done points)
  | some j =>
    let v ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parts j
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := cut }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
    let points1 ← alloc.vec.Vec.push points v1
    let i1 ← Slice.index_usize signers j
    let i2 ← 32#usize * j
    let i3 ← j + 1#usize
    let i4 ← 32#usize * i3
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        keys { start := i2, «end» := i4 }
    let (v2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        (alloc.vec.Vec Std.U8)) points1 j
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v2)
    let s3 ← view.lock a i i1 s1 s2
    let v3 := deref_mut_back s3
    let points2 := index_mut_back v3
    ok (cont (iter1, points2))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::body]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.body_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (i : Std.Usize) (signers : Slice Std.Usize)
  (parts : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (points : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (cut : Std.Usize)
  (keys : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, points1) => coordinator.Coordinator.body_loop1.body a i
      signers parts cut keys iter1 points1)
    (iter, points)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::body]: loop body 2:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.body_loop2.body
  (i : Std.U64) (i1 : Std.Usize) (keys : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 64#usize))) (alloc.vec.Vec (Array Std.U8 64#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some j =>
    let i2 ← i1 + j
    let i3 ← 32#usize * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) keys { start := i3 }
    let i4 ← rule.NEXT_KEY
    let b ← rule.holds i i4
    let i5 ← lift (UScalar.cast_fromBool .Usize b)
    let i6 ← 32#usize * i5
    let key1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := i6 }
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v j
    let a1 ← view.next a key1
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 64#usize)) v j
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::body]: loop 2:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.body_loop2
  (iter : core.ops.range.Range Std.Usize) (i : Std.U64)
  (v : alloc.vec.Vec (Array Std.U8 64#usize)) (i1 : Std.Usize)
  (keys : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  loop
    (fun (iter1, v1) => coordinator.Coordinator.body_loop2.body i i1 keys iter1
      v1)
    (iter, v)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::body]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.body
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (p : ((Slice Std.Usize) × (Array Std.U8 64#usize)))
  (answers : Slice (alloc.vec.Vec Std.U8)) (p1 : (Std.Usize × Std.Usize)) :
  Result ((Option ((Option (alloc.vec.Vec Std.U8)) × (Option (alloc.vec.Vec
    Std.U8)))) × coordinator.Coordinator × coordinator.Run)
  := do
  let (signers, mu) := p
  let («from», «to») := p1
  let i := Slice.len answers
  let parts := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) i
  let (_, k, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      coordinator.Kept × view.Name)) run.positions run.opened
  let p2 ← profile.Profile.on self.group.profile k.slots
  let i1 ← 32#usize * p2.t
  let i2 ← lift (UScalar.cast_fromBool .Usize p2.chain)
  let i3 ← 1#usize + i2
  let cut ← i1 * i3
  let (parts1, b) ←
    coordinator.Coordinator.body_loop0 { start := 0#usize, «end» := p2.t }
      run.d run.chains run.opened answers «from» «to» signers parts p2.chain
  let s := alloc.vec.Vec.deref parts1
  let keys ← coordinator.sums.xor s 0#usize cut
  let i4 ←
    if b
    then ok p2.t
    else do
         let i5 ← large_engine.points.Terms.degree p2.terms
         i5 + 1#usize
  let points ←
    coordinator.Coordinator.body_loop1 { start := 0#usize, «end» := i4 } 
      run.d run.opened signers parts1 (alloc.vec.Vec.new (alloc.vec.Vec
      Std.U8)) cut keys
  let i5 ← run.opened + 1#usize
  let i6 ← self.counts.tested + 1#u64
  let s1 := alloc.vec.Vec.deref points
  let (_, k1, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      coordinator.Kept × view.Name)) run.positions run.opened
  let s2 := alloc.vec.Vec.deref k1.e
  let o ← coordinator.sums.response { p2 with chain := b } signers s1 s2
  match o with
  | none =>
    let i7 ← if b
             then ok p2.t
             else ok 0#usize
    let v ←
      coordinator.Coordinator.body_loop2 { start := 0#usize, «end» := i7 }
        self.without run.chains p2.t keys
    ok (none, { self with counts := { self.counts with tested := i6 } },
      { run with chains := v, opened := i5 })
  | some z =>
    let i7 ← self.counts.passed + 1#u64
    let keys1 ←
      if b
      then
        do
        let s3 := alloc.vec.Vec.deref points
        let b1 ← coordinator.sums.fit { p2 with chain := true } signers s3
        if b1
        then ok (some keys)
        else ok none
      else ok none
    let p3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice view.Picked)
        run.picks run.opened
    let s3 := alloc.vec.Vec.deref z
    let o1 ←
      coordinator.Coordinator.finish
        { self with counts := { self.counts with tested := i6, passed := i7 } }
        mu p3 s3
    ok (some (keys1, o1),
      { self with counts := { self.counts with tested := i6, passed := i7 } },
      { run with opened := i5 })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sized]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.sized_loop.body
  (answers : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (less : Std.Usize)
  (t : large_engine.points.Terms) (iter : core.ops.range.Range Std.Usize)
  (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done good)
  | some j =>
    let v ← Slice.index_usize answers j
    let i := alloc.vec.Vec.len v
    let less1 ← if j <= t.f
                then ok less
                else ok 0#usize
    let i1 ← len - less1
    ok (cont (iter1, good && (i = i1)))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sized]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.sized_loop
  (iter : core.ops.range.Range Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (len : Std.Usize) (less : Std.Usize)
  (t : large_engine.points.Terms) (good : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, good1) => coordinator.Coordinator.sized_loop.body answers len
      less t iter1 good1)
    (iter, good)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::sized]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.sized
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8))
  (len : Std.Usize) (less : Std.Usize) :
  Result (core.result.Result Unit seed_engine.Abort)
  := do
  let i := Slice.len answers
  let i1 := Slice.len answers
  let good ←
    coordinator.Coordinator.sized_loop { start := 0#usize, «end» := i1 }
      answers len less self.group.profile.terms (i = self.group.profile.t)
  if good
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err seed_engine.Abort.Malformed)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::open]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.open_loop0.body
  (p : profile.Profile)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (i : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (ends : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done ends)
  | some b =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        ends b
    let i2 ← i + b
    let (_, k, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
        coordinator.Kept × view.Name)) v i2
    let p1 ← profile.Profile.on p k.slots
    let i3 ← view.body_bytes p1
    let i4 ← i1 + i3
    let ends1 ← alloc.vec.Vec.push ends i4
    ok (cont (iter1, ends1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::open]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.open_loop0
  (iter : core.ops.range.Range Std.Usize) (p : profile.Profile)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (i : Std.Usize) (ends : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, ends1) => coordinator.Coordinator.open_loop0.body p v i iter1
      ends1)
    (iter, ends)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::open]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.open_loop1.body
  (signers : Slice Std.Usize) (mu : Array Std.U8 64#usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (ends : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run)
  (out : Option ((Option (alloc.vec.Vec Std.U8)) × (Option (alloc.vec.Vec
  Std.U8)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    coordinator.Coordinator × coordinator.Run × (Option ((Option (alloc.vec.Vec
    Std.U8)) × (Option (alloc.vec.Vec Std.U8))))) (coordinator.Coordinator ×
    coordinator.Run × (Option ((Option (alloc.vec.Vec Std.U8)) × (Option
    (alloc.vec.Vec Std.U8))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, run, out))
  | some b =>
    let b1 := core.option.Option.is_none out
    if b1
    then
      let i ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          ends b
      let i1 ← b + 1#usize
      let i2 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          ends i1
      let (out1, self1, run1) ←
        coordinator.Coordinator.body self run (signers, mu) answers (i, i2)
      ok (cont (iter1, self1, run1, out1))
    else ok (cont (iter1, self, run, out))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::open]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.open_loop1
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run) (signers : Slice Std.Usize)
  (mu : Array Std.U8 64#usize) (answers : Slice (alloc.vec.Vec Std.U8))
  (ends : alloc.vec.Vec Std.Usize)
  (out : Option ((Option (alloc.vec.Vec Std.U8)) × (Option (alloc.vec.Vec
  Std.U8)))) :
  Result (coordinator.Coordinator × coordinator.Run × (Option ((Option
    (alloc.vec.Vec Std.U8)) × (Option (alloc.vec.Vec Std.U8)))))
  := do
  loop
    (fun (iter1, self1, run1, out1) => coordinator.Coordinator.open_loop1.body
      signers mu answers ends iter1 self1 run1 out1)
    (iter, self, run, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::open]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.open
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (signers : Slice Std.Usize) (mu : Array Std.U8 64#usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option ((Option (alloc.vec.Vec Std.U8)) ×
    (Option (alloc.vec.Vec Std.U8)))) seed_engine.Abort) ×
    coordinator.Coordinator × coordinator.Run)
  := do
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ 0#usize ] : Array Std.Usize
      1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let ends ←
    coordinator.Coordinator.open_loop0 { start := 0#usize, «end» := run.asked }
      self.group.profile run.positions run.opened ret
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) ends
      run.asked
  let r ← coordinator.Coordinator.sized self answers i 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← lift (UScalar.cast .U64 run.asked)
    let i2 ← self.counts.bodies + i1
    let (self1, run1, out) ←
      coordinator.Coordinator.open_loop1
        { start := 0#usize, «end» := run.asked }
        { self with counts := { self.counts with bodies := i2 } } run signers
        mu answers ends none
    ok (core.result.Result.Ok out, self1, run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option ((Option (alloc.vec.Vec Std.U8)) × (Option (alloc.vec.Vec
        Std.U8)))) (core.convert.FromSame seed_engine.Abort) residual
    ok (r1, self, run)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::next]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.impl.next
  (self : coordinator.Coordinator) (run : coordinator.Run) :
  Result ((Option (alloc.vec.Vec (alloc.vec.Vec Std.U8))) × coordinator.Run)
  := do
  let (_, i) := self.schedule
  let i1 := alloc.vec.Vec.len run.positions
  let i2 ← i1 - run.opened
  let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let a ← view.release run.d i3 s
  let i4 ← lift (UScalar.cast .U8 i3)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ i4 ]))
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
  let out ← coordinator.sums.entry view.NEXT run.coin s2
  if i3 > 0#usize
  then
    let v ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) out
        self.group.profile.t
    ok (some v, { run with d := a, asked := i3 })
  else ok (none, { run with d := a, asked := i3 })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release_on]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.release_on_loop0.body
  (self : coordinator.Coordinator) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (keys : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize) (run : coordinator.Run)
  (x : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Run ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))) (coordinator.Run ×
    (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, x))
  | some j =>
    let i ← Slice.index_usize signers j
    let i1 ← 32#usize * j
    let i2 ← j + 1#usize
    let i3 ← 32#usize * i2
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        keys { start := i1, «end» := i3 }
    let v ← Slice.index_usize answers j
    let i4 ← 32#usize * self.group.profile.t
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v { start := i4 }
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut x)
    let (run1, s3) ←
      coordinator.read_points run (i, j <= self.group.profile.terms.f) s s1 s2
    let x1 := deref_mut_back s3
    ok (cont (iter1, run1, x1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release_on]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.release_on_loop0
  (self : coordinator.Coordinator) (iter : core.ops.range.Range Std.Usize)
  (run : coordinator.Run) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8))
  (x : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 8#usize)))
  (keys : alloc.vec.Vec Std.U8) :
  Result (coordinator.Run × (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64
    8#usize))))
  := do
  loop
    (fun (iter1, run1, x1) => coordinator.Coordinator.release_on_loop0.body
      self signers answers keys iter1 run1 x1)
    (iter, run, x)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release_on]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.release_on_loop1.body
  (n : view.Name)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec view.Picked)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a1 : Array Std.U8 256#usize) (a2 : Array Std.Usize 2#usize)
  (i7 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (keys : alloc.vec.Vec Std.U8) (values : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i8 ← 32#usize * j
    let i9 ← j + 1#usize
    let i10 ← 32#usize * i9
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        keys { start := i8, «end» := i10 }
    let s1 := alloc.vec.Vec.deref values
    let v3 ←
      coordinator.released
        {
          t := i2,
          terms := { n := i3, f := i4, slots := i5, base := i6, numbers := a1 },
          panels := a2,
          digits := i7,
          chain := b,
          groups := b1,
          absent := b2,
          few := b3
        }
        {
          coin := n,
          positions := v,
          d := a,
          picks := v1,
          chains := v2,
          opened := i,
          asked := i1
        } s s1
    let out1 ← alloc.vec.Vec.push out v3
    ok (cont (iter1, out1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release_on]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.release_on_loop1
  (iter : core.ops.range.Range Std.Usize) (n : view.Name)
  (v : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (a : Array Std.U8 64#usize) (v1 : alloc.vec.Vec view.Picked)
  (v2 : alloc.vec.Vec (Array Std.U8 64#usize)) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize) (i5 : Std.Usize)
  (i6 : Std.Usize) (a1 : Array Std.U8 256#usize) (a2 : Array Std.Usize 2#usize)
  (i7 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (keys : alloc.vec.Vec Std.U8) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (values : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.release_on_loop1.body n v a
      v1 v2 i i1 i2 i3 i4 i5 i6 a1 a2 i7 b b1 b2 b3 keys values iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release_on]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.release_on
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (signers : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × coordinator.Run)
  := do
  let n := alloc.vec.Vec.len run.positions
  let i ← 32#usize * self.group.profile.t
  let i1 ← view.POINT * n
  let i2 ← i + i1
  let r ← coordinator.Coordinator.sized self answers i2 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let x ←
      alloc.vec.from_elem (core.clone.CloneallocvecVec (core.clone.CloneArray
        8#usize core.clone.CloneU64)) (alloc.vec.Vec.new (Array Std.U64
        8#usize)) n
    let i3 ← 32#usize * self.group.profile.t
    let keys ← coordinator.sums.xor answers 0#usize i3
    let out :=
      alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) self.group.profile.t
    let (run1, x1) ←
      coordinator.Coordinator.release_on_loop0 self
        { start := 0#usize, «end» := self.group.profile.t } run signers answers
        x keys
    let s := alloc.vec.Vec.deref x1
    let values ← coordinator.polynomials self.group.profile signers s
    let (_, i4) := self.schedule
    let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i4 n
    let out1 ←
      coordinator.Coordinator.release_on_loop1
        { start := 0#usize, «end» := self.group.profile.t } run1.coin
        run1.positions run1.d run1.picks run1.chains run1.opened i5
        self.group.profile.t self.group.profile.terms.n
        self.group.profile.terms.f self.group.profile.terms.slots
        self.group.profile.terms.base self.group.profile.terms.numbers
        self.group.profile.panels self.group.profile.digits
        self.group.profile.chain self.group.profile.groups
        self.group.profile.absent self.group.profile.few keys out values
    let s1 := alloc.vec.Vec.deref values
    let a ← view.release run1.d i5 s1
    ok (core.result.Result.Ok out1, { run1 with d := a, asked := i5 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, run)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::give]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.give_loop.body
  (each : Std.Usize) (tails : Slice (alloc.vec.Vec Std.U8))
  (given : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        given i
    let v ← Slice.index_usize tails i1
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := each }
    let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s
    ok (cont (iter1, out1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::give]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.give_loop
  (iter : core.ops.range.Range Std.Usize) (each : Std.Usize)
  (out : alloc.vec.Vec Std.U8) (tails : Slice (alloc.vec.Vec Std.U8))
  (given : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.give_loop.body each tails
      given iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::give]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.give
  (self : coordinator.Coordinator) (j : Std.Usize)
  (p : ((Slice (alloc.vec.Vec Std.U8)) × Std.Usize))
  (macs : Array Std.U8 32#usize) (out : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let (tails, each) := p
  let given ← view.given self.group.profile j
  let out1 ←
    coordinator.Coordinator.give_loop
      { start := 0#usize, «end» := self.group.profile.terms.f } each out tails
      given
  let s ← lift (Array.to_slice macs)
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s
  let i ← rule.OWN_POINT
  let b ← rule.holds self.without i
  if b
  then ok out2
  else
    let v ← Slice.index_usize tails j
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
        v { «end» := each }
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out2 s1

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::bare]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.bare
  (self : coordinator.Coordinator) (run : coordinator.Run) (signer : Std.Usize)
  (key1 : Slice Std.U8) (wrapped : Slice Std.U8) :
  Result ((alloc.vec.Vec Std.U8) × coordinator.Run)
  := do
  let tail ← alloc.slice.Slice.to_vec core.clone.CloneU8 wrapped
  let i := alloc.vec.Vec.len run.positions
  let each ← view.POINT * i
  let i1 ← rule.WRAPPED_MACS
  let b ← rule.holds self.without i1
  let «end» ← if b
              then ok (alloc.vec.Vec.len tail)
              else ok each
  let b1 ← rule.holds self.without rule.WRAP
  let tail1 ←
    if b1
    then
      do
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) tail { «end» }
      let s1 ← view.wrap run.d signer key1 s
      ok (index_mut_back s1)
    else ok tail
  let a ← view.chain run.d signer key1
  let v ← alloc.vec.Vec.push run.chains a
  ok (tail1, { run with chains := v })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.release_loop0.body
  (self : coordinator.Coordinator) (t : Std.Usize) (i : Std.Usize)
  (f : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i3 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a5 : Array Std.U8 64#usize) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (c : coordinator.Counts)
  (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v2 : alloc.vec.Vec view.Name) (v3 : alloc.vec.Vec view.Name)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (p1 : profile.Profile)
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i4 : Std.U64) (signers : Slice Std.Usize)
  (answers : Slice (alloc.vec.Vec Std.U8)) (each : Std.Usize)
  (keys : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (run : coordinator.Run) (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Run ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × (alloc.vec.Vec (Array Std.U8
    32#usize))) (coordinator.Run × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (Array Std.U8 32#usize))))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done (run, tails, macs))
  | some j =>
    let i5 ← Slice.index_usize signers j
    let i6 ← 32#usize * j
    let i7 ← j + 1#usize
    let i8 ← 32#usize * i7
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        keys { start := i6, «end» := i8 }
    let v8 ← Slice.index_usize answers j
    let i9 ← 32#usize * self.group.profile.t
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) v8 { start := i9 }
    let (tail, run1) ←
      coordinator.Coordinator.bare
        {
          group :=
            {
              profile :=
                {
                  t,
                  terms := { n := i, f, slots := i1, base := i2, numbers := a },
                  panels := a1,
                  digits := i3,
                  chain := b,
                  groups := b1,
                  absent := b2,
                  few := b3
                },
              setup := a2,
              kid := a3,
              pk := v,
              t := a4,
              a := m,
              tr := a5
            },
          table := ot,
          verifier := pk,
          counts := c,
          schedule := p,
          attempts := v1,
          coins := v2,
          kits := v3,
          owed := v4,
          taken := v5,
          next := p1,
          seats := v6,
          loads := v7,
          work := o,
          task := o1,
          run := o2,
          without := i4
        } run i5 s s1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut macs)
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        Std.U8) tail { start := each }
    let s4 ← coordinator.add_macs s2 j s3
    let tails1 ← alloc.vec.Vec.push tails tail
    let macs1 := deref_mut_back s4
    ok (cont (iter1, run1, tails1, macs1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.release_loop0
  (self : coordinator.Coordinator) (iter : core.ops.range.Range Std.Usize)
  (t : Std.Usize) (i : Std.Usize) (f : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i3 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a5 : Array Std.U8 64#usize)
  (ot : moulin_core.pick.OffsetTable) (pk : mldsa.verify.PublicKey)
  (c : coordinator.Counts) (p : (Std.Usize × Std.Usize))
  (v1 : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v2 : alloc.vec.Vec view.Name) (v3 : alloc.vec.Vec view.Name)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (p1 : profile.Profile)
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i4 : Std.U64) (run : coordinator.Run)
  (signers : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8))
  (each : Std.Usize) (keys : alloc.vec.Vec Std.U8)
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result (coordinator.Run × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, run1, tails1, macs1) =>
      coordinator.Coordinator.release_loop0.body self t i f i1 i2 a a1 i3 b b1
      b2 b3 a2 a3 v a4 m a5 ot pk c p v1 v2 v3 v4 v5 p1 v6 v7 o o1 o2 i4
      signers answers each keys iter1 run1 tails1 macs1)
    (iter, run, tails, macs)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release]: loop body 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.release_loop1.body
  (self : coordinator.Coordinator) (i : Std.Usize) (i1 : Std.Usize)
  (i2 : Std.Usize) (i3 : Std.Usize) (i4 : Std.Usize)
  (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize) (i5 : Std.Usize)
  (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool) (a2 : Array Std.U8 64#usize)
  (a3 : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.U8)
  (a4 : Array (Array Std.U32 256#usize) 6#usize) (m : mldsa.ring.Matrix)
  (a5 : Array Std.U8 64#usize) (ot : moulin_core.pick.OffsetTable)
  (pk : mldsa.verify.PublicKey) (c : coordinator.Counts) (i6 : Std.Usize)
  (i7 : Std.Usize) (v1 : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v2 : alloc.vec.Vec view.Name) (v3 : alloc.vec.Vec view.Name)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (p : profile.Profile)
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i8 : Std.U64) (n : view.Name)
  (v8 : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (a6 : Array Std.U8 64#usize) (v9 : alloc.vec.Vec view.Picked)
  (v10 : alloc.vec.Vec (Array Std.U8 64#usize)) (i9 : Std.Usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (i12 : Std.Usize) (i13 : Std.Usize)
  (i14 : Std.Usize) (i15 : Std.Usize) (a7 : Array Std.U8 256#usize)
  (a8 : Array Std.Usize 2#usize) (i16 : Std.Usize) (b4 : Bool) (b5 : Bool)
  (b6 : Bool) (b7 : Bool) (each : Std.Usize)
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) (told : alloc.vec.Vec Std.U8)
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8))) (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  := do
  let (o3, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o3 with
  | none => ok (done out)
  | some j =>
    let s := alloc.vec.Vec.deref told
    let s1 ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let v11 ←
      coordinator.released
        {
          t := i11,
          terms :=
            { n := i12, f := i13, slots := i14, base := i15, numbers := a7 },
          panels := a8,
          digits := i16,
          chain := b4,
          groups := b5,
          absent := b6,
          few := b7
        }
        {
          coin := n,
          positions := v8,
          d := a6,
          picks := v9,
          chains := v10,
          opened := i9,
          asked := i10
        } s s1
    let out1 ← alloc.vec.Vec.push out v11
    if j <= self.group.profile.terms.f
    then
      let s2 := alloc.vec.Vec.deref tails
      let a9 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) macs j
      let (v12, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          (alloc.vec.Vec Std.U8)) out1 j
      let v13 ←
        coordinator.Coordinator.give
          {
            group :=
              {
                profile :=
                  {
                    t := i,
                    terms :=
                      { n := i1, f := i2, slots := i3, base := i4, numbers := a
                      },
                    panels := a1,
                    digits := i5,
                    chain := b,
                    groups := b1,
                    absent := b2,
                    few := b3
                  },
                setup := a2,
                kid := a3,
                pk := v,
                t := a4,
                a := m,
                tr := a5
              },
            table := ot,
            verifier := pk,
            counts := c,
            schedule := (i6, i7),
            attempts := v1,
            coins := v2,
            kits := v3,
            owed := v4,
            taken := v5,
            next := p,
            seats := v6,
            loads := v7,
            work := o,
            task := o1,
            run := o2,
            without := i8
          } j (s2, each) a9 v12
      let out2 := index_mut_back v13
      ok (cont (iter1, out2))
    else ok (cont (iter1, out1))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release]: loop 1:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.release_loop1
  (self : coordinator.Coordinator) (iter : core.ops.range.Range Std.Usize)
  (i : Std.Usize) (i1 : Std.Usize) (i2 : Std.Usize) (i3 : Std.Usize)
  (i4 : Std.Usize) (a : Array Std.U8 256#usize) (a1 : Array Std.Usize 2#usize)
  (i5 : Std.Usize) (b : Bool) (b1 : Bool) (b2 : Bool) (b3 : Bool)
  (a2 : Array Std.U8 64#usize) (a3 : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.U8) (a4 : Array (Array Std.U32 256#usize) 6#usize)
  (m : mldsa.ring.Matrix) (a5 : Array Std.U8 64#usize)
  (ot : moulin_core.pick.OffsetTable) (pk : mldsa.verify.PublicKey)
  (c : coordinator.Counts) (i6 : Std.Usize) (i7 : Std.Usize)
  (v1 : alloc.vec.Vec (view.Name × coordinator.Kept))
  (v2 : alloc.vec.Vec view.Name) (v3 : alloc.vec.Vec view.Name)
  (v4 : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (v5 : alloc.vec.Vec (Array Std.U8 64#usize)) (p : profile.Profile)
  (v6 : alloc.vec.Vec ((Array Std.U8 64#usize) × items.Seat))
  (v7 : alloc.vec.Vec ((Array Std.U8 64#usize) × profile.Profile))
  (o : Option (large_engine.relay.Relay × items.Order × items.Seat))
  (o1 : Option ((alloc.vec.Vec Std.Usize) × (Array Std.U8 64#usize)))
  (o2 : Option coordinator.Run) (i8 : Std.U64) (n : view.Name)
  (v8 : alloc.vec.Vec (view.Name × coordinator.Kept × view.Name))
  (a6 : Array Std.U8 64#usize) (v9 : alloc.vec.Vec view.Picked)
  (v10 : alloc.vec.Vec (Array Std.U8 64#usize)) (i9 : Std.Usize)
  (i10 : Std.Usize) (i11 : Std.Usize) (i12 : Std.Usize) (i13 : Std.Usize)
  (i14 : Std.Usize) (i15 : Std.Usize) (a7 : Array Std.U8 256#usize)
  (a8 : Array Std.Usize 2#usize) (i16 : Std.Usize) (b4 : Bool) (b5 : Bool)
  (b6 : Bool) (b7 : Bool) (each : Std.Usize)
  (tails : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (macs : alloc.vec.Vec (Array Std.U8 32#usize)) (told : alloc.vec.Vec Std.U8)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, out1) => coordinator.Coordinator.release_loop1.body self i i1
      i2 i3 i4 a a1 i5 b b1 b2 b3 a2 a3 v a4 m a5 ot pk c i6 i7 v1 v2 v3 v4 v5
      p v6 v7 o o1 o2 i8 n v8 a6 v9 v10 i9 i10 i11 i12 i13 i14 i15 a7 a8 i16 b4
      b5 b6 b7 each tails macs told iter1 out1)
    (iter, out)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::release]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.release
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (signers : Slice Std.Usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    seed_engine.Abort) × coordinator.Run)
  := do
  let n := alloc.vec.Vec.len run.positions
  let each ← view.POINT * n
  if self.group.profile.absent
  then coordinator.Coordinator.release_on self run signers answers
  else
    let i ← self.group.profile.t + self.group.profile.terms.f
    let i1 ← i + 1#usize
    let i2 ← 32#usize * i1
    let i3 ← i2 + each
    let r ← coordinator.Coordinator.sized self answers i3 32#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i4 ← 32#usize * self.group.profile.t
      let keys ← coordinator.sums.xor answers 0#usize i4
      let a := Array.repeat 32#usize 0#u8
      let i5 ← self.group.profile.terms.f + 1#usize
      let macs ←
        alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
          a i5
      let (run1, tails, macs1) ←
        coordinator.Coordinator.release_loop0 self
          { start := 0#usize, «end» := self.group.profile.t }
          self.group.profile.t self.group.profile.terms.n
          self.group.profile.terms.f self.group.profile.terms.slots
          self.group.profile.terms.base self.group.profile.terms.numbers
          self.group.profile.panels self.group.profile.digits
          self.group.profile.chain self.group.profile.groups
          self.group.profile.absent self.group.profile.few self.group.setup
          self.group.kid self.group.pk self.group.t self.group.a self.group.tr
          self.table self.verifier self.counts self.schedule self.attempts
          self.coins self.kits self.owed self.taken self.next self.seats
          self.loads self.work self.task self.run self.without run signers
          answers each keys (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) macs
      let s := alloc.vec.Vec.deref tails
      let told ← coordinator.numbers self.group.profile signers s n
      let out :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) self.group.profile.t
      let (i6, i7) := self.schedule
      let i8 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i7 n
      let out1 ←
        coordinator.Coordinator.release_loop1 self
          { start := 0#usize, «end» := self.group.profile.t }
          self.group.profile.t self.group.profile.terms.n
          self.group.profile.terms.f self.group.profile.terms.slots
          self.group.profile.terms.base self.group.profile.terms.numbers
          self.group.profile.panels self.group.profile.digits
          self.group.profile.chain self.group.profile.groups
          self.group.profile.absent self.group.profile.few self.group.setup
          self.group.kid self.group.pk self.group.t self.group.a self.group.tr
          self.table self.verifier self.counts i6 i7 self.attempts self.coins
          self.kits self.owed self.taken self.next self.seats self.loads
          self.work self.task self.run self.without run1.coin run1.positions
          run1.d run1.picks run1.chains run1.opened i8 self.group.profile.t
          self.group.profile.terms.n self.group.profile.terms.f
          self.group.profile.terms.slots self.group.profile.terms.base
          self.group.profile.terms.numbers self.group.profile.panels
          self.group.profile.digits self.group.profile.chain
          self.group.profile.groups self.group.profile.absent
          self.group.profile.few each tails macs1 told out
      let s1 := alloc.vec.Vec.deref told
      let a1 ← view.release run1.d i8 s1
      ok (core.result.Result.Ok out1, { run1 with d := a1, asked := i8 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          seed_engine.Abort) residual
      ok (r1, run)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::pick]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.pick
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (mu : Array Std.U8 64#usize) (coin : Slice Std.U8) (i : Std.Usize) :
  Result (Bool × coordinator.Run)
  := do
  let (_, k, _) ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (view.Name ×
      coordinator.Kept × view.Name)) run.positions i
  let s := alloc.vec.Vec.deref k.w
  let o ← view.picked (self.group, self.table) (mu, coin, run.d) i s
  match o with
  | none => ok (false, run)
  | some x =>
    let v ← alloc.vec.Vec.push run.picks x
    ok (true, { run with picks := v })

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::number]: loop body 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.frazil_large.coordinator.Coordinator.number_loop.body
  (self : coordinator.Coordinator) (mu : Array Std.U8 64#usize)
  (coin : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (run : coordinator.Run) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × coordinator.Run ×
    Bool) (coordinator.Run × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (run, good))
  | some i =>
    if good
    then
      let s := alloc.vec.Vec.deref coin
      let (good1, run1) ← coordinator.Coordinator.pick self run mu s i
      ok (cont (iter1, run1, good1))
    else ok (cont (iter1, run, false))

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::number]: loop 0:
    Source: 'frazil-large/src/coordinator.rs' -/
@[rust_loop]
def _root_.frazil_large.coordinator.Coordinator.number_loop
  (iter : core.ops.range.Range Std.Usize) (self : coordinator.Coordinator)
  (run : coordinator.Run) (mu : Array Std.U8 64#usize)
  (coin : alloc.vec.Vec Std.U8) (good : Bool) :
  Result (coordinator.Run × Bool)
  := do
  loop
    (fun (iter1, run1, good1) => coordinator.Coordinator.number_loop.body self
      mu coin iter1 run1 good1)
    (iter, run, good)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::number]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.number
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (mu : Array Std.U8 64#usize) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
    seed_engine.Abort) × coordinator.Run)
  := do
  let r ← coordinator.Coordinator.sized self answers 32#usize 0#usize
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let coin ← coordinator.sums.xor answers 0#usize 32#usize
    let i := alloc.vec.Vec.len run.positions
    let (run1, good) ←
      coordinator.Coordinator.number_loop { start := 0#usize, «end» := i } self
        run mu coin true
    if good
    then
      let s := alloc.vec.Vec.deref coin
      let s1 := alloc.vec.Vec.deref run1.picks
      let a ← view.number run1.d s s1
      let s2 := alloc.vec.Vec.deref coin
      let s3 ← lift (Array.to_slice (Array.make 1#usize [ s2 ]))
      let v ← coordinator.sums.entry view.NUMBER run1.coin s3
      let i1 := Slice.len answers
      let v1 ←
        alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU8) v
          i1
      ok (core.result.Result.Ok (some v1), { run1 with d := a })
    else ok (core.result.Result.Ok none, run1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8))) (core.convert.FromSame
        seed_engine.Abort) residual
    ok (r1, run)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::go_on]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.go_on
  (self : coordinator.Coordinator) (run : coordinator.Run)
  (next : core.result.Result (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8)))
  seed_engine.Abort) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  match next with
  | core.result.Result.Ok o =>
    match o with
    | none =>
      let self1 ←
        coordinator.Coordinator.abandon { self with run := (some run) }
      let cf ← core.result.Result.Insts.CoreOpsTry.branch next
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        coordinator.Coordinator.resume self1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Turn (core.convert.FromSame seed_engine.Abort) residual
        ok (r, self1)
    | some out =>
      ok (core.result.Result.Ok (coordinator.Turn.Step out),
        { self with run := (some run) })
  | core.result.Result.Err _ =>
    let self1 ← coordinator.Coordinator.abandon { self with run := (some run) }
    let cf ← core.result.Result.Insts.CoreOpsTry.branch next
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      coordinator.Coordinator.resume self1
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          coordinator.Turn (core.convert.FromSame seed_engine.Abort) residual
      ok (r, self1)

/-- [frazil_large::coordinator::{frazil_large::coordinator::Coordinator}::round]:
    Source: 'frazil-large/src/coordinator.rs' -/
def _root_.frazil_large.coordinator.Coordinator.round
  (self : coordinator.Coordinator) (answers : Slice (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result coordinator.Turn seed_engine.Abort) ×
    coordinator.Coordinator)
  := do
  let o ←
    core.option.Option.Insts.CoreCloneClone.clone (BuiltinClone ((alloc.vec.Vec
      Std.Usize) × (Array Std.U8 64#usize))) self.task
  let (o1, o2) := core.option.Option.take self.run
  match o with
  | none =>
    ok (core.result.Result.Err seed_engine.Abort.Order,
      { self with run := o2 })
  | some p =>
    match o1 with
    | none =>
      ok (core.result.Result.Err seed_engine.Abort.Order,
        { self with run := o2 })
    | some run =>
      let (signers, mu) := p
      if run.asked > 0#usize
      then
        let s := alloc.vec.Vec.deref signers
        let (r, self1, run1) ←
          coordinator.Coordinator.open { self with run := o2 } run s mu answers
        match r with
        | core.result.Result.Ok o3 =>
          match o3 with
          | none =>
            let (o4, run2) ← coordinator.Coordinator.impl.next self1 run1
            coordinator.Coordinator.go_on self1 run2 (core.result.Result.Ok o4)
          | some p1 =>
            let (keys, signature) := p1
            let self2 ← coordinator.Coordinator.end self1 run1 keys
            match signature with
            | none => coordinator.Coordinator.resume self2
            | some signature1 =>
              ok (core.result.Result.Ok (coordinator.Turn.Signed signature1),
                { self2 with task := none })
        | core.result.Result.Err why =>
          coordinator.Coordinator.go_on self1 run1 (core.result.Result.Err why)
      else
        let b ← alloc.vec.Vec.is_empty Global run.picks
        let (run1, next) ←
          if b
          then
            do
            let (next1, run2) ←
              coordinator.Coordinator.number { self with run := o2 } run mu
                answers
            ok (run2, next1)
          else
            do
            let s := alloc.vec.Vec.deref signers
            let (r, run2) ←
              coordinator.Coordinator.release { self with run := o2 } run s
                answers
            let r1 ←
              match r with
              | core.result.Result.Ok out =>
                ok (core.result.Result.Ok (some out))
              | core.result.Result.Err why => ok (core.result.Result.Err why)
            ok (run2, r1)
        coordinator.Coordinator.go_on { self with run := o2 } run1 next

end frazil_large
