-- Written by code/translate.sh from the crate glaze-engine. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeEngine.Types
import Rust.GlazeEngine.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_engine

variable [X : Ext]

/-- [glaze_engine::place::{impl core::clone::Clone for glaze_engine::place::Placement}::clone]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.Insts.CoreCloneClone.clone
  (self : place.Placement) : Result place.Placement := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.attempts)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.chain)
  let s ← moulin_mpc.mac.Stacks.Insts.CoreCloneClone.clone self.stacks
  let a ← core.array.CloneArray.clone core.clone.CloneUsize self.first
  let a1 ← core.array.CloneArray.clone core.clone.CloneUsize self.groups
  let l ← moulin_mpc.layout.Layout.Insts.CoreCloneClone.clone self.layout
  ok
    {
      attempts := i,
      chain := i1,
      «stacks» := s,
      first := a,
      groups := a1,
      layout := l
    }

/-- [glaze_engine::place::{glaze_engine::place::Placement}::key]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.key
  (self : place.Placement) (k : Std.Usize) (later : Bool) (l : Std.Usize) :
  Result Std.Usize
  := do
  let i ← 2#usize * k
  let i1 ← lift (UScalar.cast_fromBool .Usize later)
  let i2 ← i + i1
  moulin_mpc.mac.Stacks.key self.stacks i2 l

/-- [glaze_engine::place::{glaze_engine::place::Placement}::kind_index]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.kind_index (kind : place.Kind) : Result Std.Usize := do
  match kind with
  | place.Kind.One => ok 0#usize
  | place.Kind.Pair => ok 1#usize
  | place.Kind.Base => ok 2#usize
  | place.Kind.Five => ok 3#usize

/-- [glaze_engine::place::{glaze_engine::place::Kind}::ciphertexts]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Kind.ciphertexts (self : place.Kind) : Result Std.Usize := do
  match self with
  | place.Kind.One => ok 2#usize
  | place.Kind.Pair => ok 2#usize
  | place.Kind.Base => ok 4#usize
  | place.Kind.Five => ok 6#usize

/-- [glaze_engine::place::KINDS]
    Source: 'glaze/engine/src/place.rs' -/
@[global_simps, irreducible]
def _root_.glaze_engine.place.KINDS : Array place.Kind 4#usize :=
  Array.make 4#usize [
    place.Kind.One, place.Kind.Pair, place.Kind.Base, place.Kind.Five
    ]

/-- [glaze_engine::place::{glaze_engine::place::Placement}::at]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.at
  (self : place.Placement) (kind : Std.Usize) (u : Std.Usize) (off : Std.Usize)
  :
  Result Std.Usize
  := do
  let g ← u / moulin_mpc.layout.SLOTS
  let slot ← u % moulin_mpc.layout.SLOTS
  let i ← Array.index_usize self.first kind
  let k ← Array.index_usize place.KINDS kind
  let i1 ← place.Kind.ciphertexts k
  let i2 ← g * i1
  let i3 ← i + i2
  let i4 ← i3 + off
  let i5 ← moulin_mpc.layout.SLOTS * i4
  i5 + slot

/-- [glaze_engine::place::unit_of]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.unit_of
  (sign : place.Sign) (chain : Std.Usize) :
  Result (place.Kind × Std.Usize × Std.Usize)
  := do
  match sign with
  | place.Sign.Chain i =>
    let i1 ← i + 2#usize
    if i1 < chain
    then ok (place.Kind.One, i, 0#usize)
    else
      let i2 ← i + 2#usize
      let i3 ← i2 - chain
      ok (place.Kind.Pair, 0#usize, i3)
  | place.Sign.Index i =>
    if i < 3#usize
    then ok (place.Kind.Base, 0#usize, i)
    else
      match i.val with
      | 3 => let i1 ← chain - 2#usize
             ok (place.Kind.One, i1, 0#usize)
      | _ => let i1 ← i - 4#usize
             ok (place.Kind.Five, i1, 0#usize)

/-- [glaze_engine::place::{glaze_engine::place::Kind}::units]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Kind.units
  (self : place.Kind) (chain : Std.Usize) : Result Std.Usize := do
  match self with
  | place.Kind.One => chain - 1#usize
  | place.Kind.Pair => ok 1#usize
  | place.Kind.Base => ok 1#usize
  | place.Kind.Five => ok 3#usize

/-- [glaze_engine::place::{glaze_engine::place::Placement}::sign]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.sign
  (self : place.Placement) (sign : place.Sign) (k : Std.Usize) :
  Result Std.Usize
  := do
  let (kind, r, off) ← place.unit_of sign self.chain
  let i ← place.Kind.units kind self.chain
  let i1 ← k * i
  let u ← i1 + r
  let i2 ← place.Placement.kind_index kind
  place.Placement.at self i2 u off

/-- [glaze_engine::place::{impl core::cmp::PartialEq<glaze_engine::place::Sign> for glaze_engine::place::Sign}::eq]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Sign.Insts.CoreCmpPartialEqSign.eq
  (self : place.Sign) (other : place.Sign) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | place.Sign.Chain __self_0 =>
      match other with
      | place.Sign.Chain __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
      | place.Sign.Index _ => fail panic
    | place.Sign.Index __self_0 =>
      match other with
      | place.Sign.Chain _ => fail panic
      | place.Sign.Index __arg1_0 =>
        lift (core.cmp.impls.PartialEqUsize.eq __self_0 __arg1_0)
  else ok false

/-- [glaze_engine::place::twins]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.twins
  (sign : place.Sign) (chain : Std.Usize) : Result Std.Usize := do
  let (k, _, _) ← place.unit_of sign chain
  match k with
  | place.Kind.One => ok 1#usize
  | place.Kind.Pair => ok 0#usize
  | place.Kind.Base =>
    let b ←
      place.Sign.Insts.CoreCmpPartialEqSign.eq sign (place.Sign.Index 2#usize)
    ok (UScalar.cast_fromBool .Usize b)
  | place.Kind.Five => ok 5#usize

/-- [glaze_engine::place::{glaze_engine::place::Placement}::twin]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.twin
  (self : place.Placement) (sign : place.Sign) (j : Std.Usize) (k : Std.Usize)
  :
  Result Std.Usize
  := do
  let i ← place.twins sign self.chain
  massert (j < i)
  let (kind, r, _) ← place.unit_of sign self.chain
  let i1 ← place.Kind.units kind self.chain
  let i2 ← k * i1
  let u ← i2 + r
  let off ←
    match kind with
    | place.Kind.One => ok 1#usize
    | place.Kind.Pair => 1#usize + j
    | place.Kind.Base => ok 3#usize
    | place.Kind.Five => 1#usize + j
  let i3 ← place.Placement.kind_index kind
  place.Placement.at self i3 u off

/-- [glaze_engine::place::{glaze_engine::place::Placement}::mask]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.mask
  (self : place.Placement) (k : Std.Usize) (v : Std.Usize) :
  Result (Std.Usize × Bool)
  := do
  let i ← 2#usize * k
  let i1 ← lift (UScalar.cast_fromBool .Usize (v >= moulin_mpc.mac.MASKS))
  let i2 ← i + i1
  let i3 ← v % moulin_mpc.mac.MASKS
  let i4 ← moulin_mpc.mac.Stacks.mask self.stacks i2 i3
  ok (i4, decide (v >= moulin_mpc.mac.MASKS))

/-- [glaze_engine::place::INDEX]
    Source: 'glaze/engine/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_engine.place.INDEX : Std.Usize := 7#usize

/-- [glaze_engine::place::ROW]
    Source: 'glaze/engine/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_engine.place.ROW : Std.Usize := 5#usize

/-- [glaze_engine::place::CAPS]
    Source: 'glaze/engine/src/place.rs' -/
@[global_simps, irreducible]
def _root_.glaze_engine.place.CAPS : Array Std.Usize 3#usize :=
  Array.make 3#usize [ 176#usize, 192#usize, 24#usize ]

/-- [glaze_engine::place::TOSSES]
    Source: 'glaze/engine/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_engine.place.TOSSES : Std.Usize := 3#usize

/-- [glaze_engine::place::{impl core::clone::Clone for glaze_engine::place::Sign}::clone]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Sign.Insts.CoreCloneClone.clone
  (self : place.Sign) : Result place.Sign := do
  ok self

/-- Trait implementation: [glaze_engine::place::{impl core::clone::Clone for glaze_engine::place::Sign}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Sign.Insts.CoreCloneClone : core.clone.Clone place.Sign := {
  clone := place.Sign.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_engine::place::{impl core::marker::Copy for glaze_engine::place::Sign}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Sign.Insts.CoreMarkerCopy : core.marker.Copy place.Sign := {
  cloneInst := place.Sign.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_engine::place::{impl core::marker::StructuralPartialEq for glaze_engine::place::Sign}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Sign.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq place.Sign := {
}

/-- Trait implementation: [glaze_engine::place::{impl core::cmp::PartialEq<glaze_engine::place::Sign> for glaze_engine::place::Sign}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
impl_def place.Sign.Insts.CoreCmpPartialEqSign : core.cmp.PartialEq place.Sign
  place.Sign := {
  eq := place.Sign.Insts.CoreCmpPartialEqSign.eq
  ne := core.cmp.PartialEq.ne.trait_default
    place.Sign.Insts.CoreCmpPartialEqSign
}

/-- [glaze_engine::place::{impl core::cmp::Eq for glaze_engine::place::Sign}::assert_fields_are_eq]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Sign.Insts.CoreCmpEq.assert_fields_are_eq
  (self : place.Sign) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_engine::place::{impl core::cmp::Eq for glaze_engine::place::Sign}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Sign.Insts.CoreCmpEq : core.cmp.Eq place.Sign := {
  partialEqInst := place.Sign.Insts.CoreCmpPartialEqSign
  assert_fields_are_eq := place.Sign.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_engine::place::{impl core::clone::Clone for glaze_engine::place::Kind}::clone]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Kind.Insts.CoreCloneClone.clone
  (self : place.Kind) : Result place.Kind := do
  ok self

/-- Trait implementation: [glaze_engine::place::{impl core::clone::Clone for glaze_engine::place::Kind}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Kind.Insts.CoreCloneClone : core.clone.Clone place.Kind := {
  clone := place.Kind.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_engine::place::{impl core::marker::Copy for glaze_engine::place::Kind}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Kind.Insts.CoreMarkerCopy : core.marker.Copy place.Kind := {
  cloneInst := place.Kind.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_engine::place::{impl core::marker::StructuralPartialEq for glaze_engine::place::Kind}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Kind.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq place.Kind := {
}

/-- [glaze_engine::place::{impl core::cmp::PartialEq<glaze_engine::place::Kind> for glaze_engine::place::Kind}::eq]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Kind.Insts.CoreCmpPartialEqKind.eq
  (self : place.Kind) (other : place.Kind) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_engine::place::{impl core::cmp::PartialEq<glaze_engine::place::Kind> for glaze_engine::place::Kind}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
impl_def place.Kind.Insts.CoreCmpPartialEqKind : core.cmp.PartialEq place.Kind
  place.Kind := {
  eq := place.Kind.Insts.CoreCmpPartialEqKind.eq
  ne := core.cmp.PartialEq.ne.trait_default
    place.Kind.Insts.CoreCmpPartialEqKind
}

/-- [glaze_engine::place::{impl core::cmp::Eq for glaze_engine::place::Kind}::assert_fields_are_eq]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Kind.Insts.CoreCmpEq.assert_fields_are_eq
  (self : place.Kind) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_engine::place::{impl core::cmp::Eq for glaze_engine::place::Kind}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Kind.Insts.CoreCmpEq : core.cmp.Eq place.Kind := {
  partialEqInst := place.Kind.Insts.CoreCmpPartialEqKind
  assert_fields_are_eq := place.Kind.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_engine::place::{glaze_engine::place::Kind}::pairs]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Kind.pairs
  (self : place.Kind) : Result (alloc.vec.Vec (Array Std.Usize 2#usize)) := do
  match self with
  | place.Kind.One =>
    let a := Array.repeat 2#usize 0#usize
    let y ←
      lift (Std.Array.to_slice
        (Array.make 2#usize [ a, Array.make 2#usize [ 0#usize, 1#usize ] ] :
        Array (Array Std.Usize 2#usize) 2#usize))
    ok (alloc.slice.Slice.into_vec y)
  | place.Kind.Pair =>
    let a := Array.repeat 2#usize 0#usize
    let a1 := Array.repeat 2#usize 1#usize
    let y ←
      lift (Std.Array.to_slice
        (Array.make 3#usize [ a, a1, Array.make 2#usize [ 0#usize, 1#usize ] ]
        : Array (Array Std.Usize 2#usize) 3#usize))
    ok (alloc.slice.Slice.into_vec y)
  | place.Kind.Base =>
    let a := Array.repeat 2#usize 0#usize
    let a1 := Array.repeat 2#usize 1#usize
    let a2 := Array.repeat 2#usize 2#usize
    let y ←
      lift (Std.Array.to_slice
        (Array.make 7#usize [
           a, a1, a2, Array.make 2#usize [ 0#usize, 1#usize ],
           Array.make 2#usize [ 0#usize, 2#usize ],
           Array.make 2#usize [ 1#usize, 2#usize ],
           Array.make 2#usize [ 2#usize, 3#usize ]
           ] : Array (Array Std.Usize 2#usize) 7#usize))
    ok (alloc.slice.Slice.into_vec y)
  | place.Kind.Five =>
    let a := Array.repeat 2#usize 0#usize
    let y ←
      lift (Std.Array.to_slice
        (Array.make 6#usize [
           a, Array.make 2#usize [ 0#usize, 1#usize ],
           Array.make 2#usize [ 0#usize, 2#usize ],
           Array.make 2#usize [ 0#usize, 3#usize ],
           Array.make 2#usize [ 0#usize, 4#usize ],
           Array.make 2#usize [ 0#usize, 5#usize ]
           ] : Array (Array Std.Usize 2#usize) 6#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [glaze_engine::place::group]: loop body 0:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.place.group_loop.body
  (base : Std.Usize) (used : Std.Usize)
  (list : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize × (core.ops.range.Range
    Std.Usize)))) ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    (Std.Usize × (core.ops.range.Range Std.Usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, opened))
  | some p =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i ← Array.index_usize a 0#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i1 ← Array.index_usize a1 1#usize
    let opened1 ←
      if i = i1
      then
        let i2 := alloc.vec.Vec.len pairs
        alloc.vec.Vec.push opened (i2, ({ start := 0#usize, «end» := used } :
          core.ops.range.Range Std.Usize))
      else ok opened
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i2 ← Array.index_usize a2 0#usize
    let i3 ← base + i2
    let a3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i4 ← Array.index_usize a3 1#usize
    let i5 ← base + i4
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i3, i5 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_engine::place::group]: loop 0:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop]
def _root_.glaze_engine.place.group_loop
  (iter : core.ops.range.Range Std.Usize) (base : Std.Usize) (used : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (list : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.group_loop.body base used list iter1
      pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_engine::place::group]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.group
  (kind : place.Kind) (base : Std.Usize) (used : Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  let list ← place.Kind.pairs kind
  let i := alloc.vec.Vec.len list
  place.group_loop { start := 0#usize, «end» := i } base used pairs opened list

/-- Trait implementation: [glaze_engine::place::{impl core::clone::Clone for glaze_engine::place::Placement}]
    Source: 'glaze/engine/src/place.rs' -/
@[reducible]
def _root_.glaze_engine.place.Placement.Insts.CoreCloneClone : core.clone.Clone place.Placement
  := {
  clone := place.Placement.Insts.CoreCloneClone.clone
}

/-- [glaze_engine::place::{glaze_engine::place::Placement}::new]: loop body 0:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.place.Placement.new_loop0.body
  (attempts : Std.Usize) (chain : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.Usize 4#usize)
  (groups : Array Std.Usize 4#usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    4#usize) × (Array Std.Usize 4#usize) × Std.Usize) ((Array Std.Usize
    4#usize) × (Array Std.Usize 4#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, groups, «at»))
  | some k =>
    let a ← Array.update first k «at»
    let k1 ← Array.index_usize place.KINDS k
    let i ← place.Kind.units k1 chain
    let i1 ← i * attempts
    let i2 ← core.num.Usize.div_ceil i1 moulin_mpc.layout.SLOTS
    let groups1 ← Array.update groups k i2
    let i3 ← Array.index_usize groups1 k
    let k2 ← Array.index_usize place.KINDS k
    let i4 ← place.Kind.ciphertexts k2
    let i5 ← i3 * i4
    let at1 ← «at» + i5
    ok (cont (iter1, a, groups1, at1))

/-- [glaze_engine::place::{glaze_engine::place::Placement}::new]: loop 0:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop]
def _root_.glaze_engine.place.Placement.new_loop0
  (iter : core.ops.range.Range Std.Usize) (attempts : Std.Usize)
  (chain : Std.Usize) (first : Array Std.Usize 4#usize)
  (groups : Array Std.Usize 4#usize) («at» : Std.Usize) :
  Result ((Array Std.Usize 4#usize) × (Array Std.Usize 4#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, first1, groups1, at1) => place.Placement.new_loop0.body
      attempts chain iter1 first1 groups1 at1)
    (iter, first, groups, «at»)

/-- [glaze_engine::place::{glaze_engine::place::Placement}::new]: loop body 2:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.place.Placement.new_loop1_loop0.body
  (first : Array Std.Usize 4#usize) (k : Std.Usize) (used_all : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize × (core.ops.range.Range
    Std.Usize)))) ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    (Std.Usize × (core.ops.range.Range Std.Usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, opened))
  | some g =>
    let i ← Array.index_usize first k
    let k1 ← Array.index_usize place.KINDS k
    let i1 ← place.Kind.ciphertexts k1
    let i2 ← g * i1
    let base ← i + i2
    let i3 ← g * moulin_mpc.layout.SLOTS
    let i4 ← used_all - i3
    let used ←
      core.cmp.Ord.min.trait_default core.cmp.OrdUsize i4
        moulin_mpc.layout.SLOTS
    let k2 ← Array.index_usize place.KINDS k
    let (pairs1, opened1) ← place.group k2 base used pairs opened
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_engine::place::{glaze_engine::place::Placement}::new]: loop 2:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop]
def _root_.glaze_engine.place.Placement.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.Usize 4#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (k : Std.Usize) (used_all : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop1_loop0.body first
      k used_all iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_engine::place::{glaze_engine::place::Placement}::new]: loop body 1:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_engine.place.Placement.new_loop1.body
  (attempts : Std.Usize) (chain : Std.Usize) (first : Array Std.Usize 4#usize)
  (groups : Array Std.Usize 4#usize) (iter : core.ops.range.Range Std.Usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize × (core.ops.range.Range
    Std.Usize)))) ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec
    (Std.Usize × (core.ops.range.Range Std.Usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (pairs, opened))
  | some k =>
    let k1 ← Array.index_usize place.KINDS k
    let i ← place.Kind.units k1 chain
    let used_all ← i * attempts
    let i1 ← Array.index_usize groups k
    let (pairs1, opened1) ←
      place.Placement.new_loop1_loop0 { start := 0#usize, «end» := i1 } first
        pairs opened k used_all
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_engine::place::{glaze_engine::place::Placement}::new]: loop 1:
    Source: 'glaze/engine/src/place.rs' -/
@[rust_loop]
def _root_.glaze_engine.place.Placement.new_loop1
  (iter : core.ops.range.Range Std.Usize) (attempts : Std.Usize)
  (chain : Std.Usize) (first : Array Std.Usize 4#usize)
  (groups : Array Std.Usize 4#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop1.body attempts
      chain first groups iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_engine::place::{glaze_engine::place::Placement}::new]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.new
  (attempts : Std.Usize) (chain : Std.Usize) :
  Result (Option place.Placement)
  := do
  let i ← Array.index_usize place.CAPS 0#usize
  let most ← i * moulin_mpc.layout.SLOTS
  if attempts = 0#usize
  then ok none
  else
    if chain < 3#usize
    then ok none
    else
      if attempts > most
      then ok none
      else
        let i1 ← most / attempts
        if chain > i1
        then ok none
        else
          let i2 ← 2#usize * attempts
          let i3 ← core.num.Usize.div_ceil i2 moulin_mpc.layout.SLOTS
          let v ←
            alloc.vec.from_elem core.clone.CloneUsize moulin_mpc.mac.MASKS i3
          let s := alloc.vec.Vec.deref v
          let «stacks» ← moulin_mpc.mac.Stacks.new s
          let first := Array.repeat 4#usize 0#usize
          let groups := Array.repeat 4#usize 0#usize
          let «at» ← moulin_mpc.mac.Stacks.ciphertexts «stacks»
          let (first1, groups1, at1) ←
            place.Placement.new_loop0 { start := 0#usize, «end» := 4#usize }
              attempts chain first groups «at»
          let i4 ← Array.index_usize place.CAPS 0#usize
          if at1 > i4
          then ok none
          else
            let pairs ← moulin_mpc.mac.Stacks.pairs «stacks»
            let (pairs1, opened) ←
              place.Placement.new_loop1 { start := 0#usize, «end» := 4#usize }
                attempts chain first1 groups1 pairs (alloc.vec.Vec.new
                (Std.Usize × (core.ops.range.Range Std.Usize)))
            let i5 := alloc.vec.Vec.len pairs1
            let i6 ← Array.index_usize place.CAPS 1#usize
            if i5 > i6
            then ok none
            else
              let s1 := alloc.vec.Vec.deref pairs1
              let s2 := alloc.vec.Vec.deref opened
              let layout ←
                moulin_mpc.layout.Layout.new at1 s1 s2 place.TOSSES 0#usize
              ok (some
                {
                  attempts,
                  chain,
                  «stacks»,
                  first := first1,
                  groups := groups1,
                  layout
                })

/-- [glaze_engine::place::{glaze_engine::place::Placement}::layout]:
    Source: 'glaze/engine/src/place.rs' -/
def _root_.glaze_engine.place.Placement.impl.layout
  (self : place.Placement) : Result moulin_mpc.layout.Layout := do
  ok self.layout

end glaze_engine
