-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedPool.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::place::{impl core::clone::Clone for glaze_joined::place::Placement}::clone]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.Insts.CoreCloneClone.clone
  (self : place.Placement) : Result place.Placement := do
  let i ← lift (core.clone.impls.CloneUsize.clone self.coins)
  let i1 ← lift (core.clone.impls.CloneUsize.clone self.chain)
  let i2 ← lift (core.clone.impls.CloneUsize.clone self.index)
  let a ←
    core.array.CloneArray.clone (core.clone.CloneArray 3#usize
      core.clone.CloneUsize) self.shape
  let a1 ← core.array.CloneArray.clone core.clone.CloneUsize self.first
  let l ← moulin_mpc.layout.Layout.Insts.CoreCloneClone.clone self.layout
  ok
    {
      coins := i,
      chain := i1,
      index := i2,
      shape := a,
      first := a1,
      layout := l
    }

/-- [glaze_joined::place::{glaze_joined::place::Placement}::at]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.at
  (self : place.Placement) (kind : Std.Usize) (r : Std.Usize) (k : Std.Usize)
  (off : Std.Usize) :
  Result Std.Usize
  := do
  let a ← Array.index_usize self.shape kind
  let i ← Array.index_usize a 2#usize
  let i1 ← k * i
  let u ← i1 + r
  let i2 ← Array.index_usize self.first kind
  let i3 ← u / moulin_mpc.layout.SLOTS
  let a1 ← Array.index_usize self.shape kind
  let i4 ← Array.index_usize a1 0#usize
  let a2 ← Array.index_usize self.shape kind
  let i5 ← Array.index_usize a2 1#usize
  let i6 ← i4 + i5
  let i7 ← i3 * i6
  let i8 ← i2 + i7
  let i9 ← i8 + off
  let i10 ← moulin_mpc.layout.SLOTS * i9
  let i11 ← u % moulin_mpc.layout.SLOTS
  i10 + i11

/-- [glaze_joined::place::FOUR]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.place.FOUR : Std.Usize := 4#usize

/-- [glaze_joined::place::UPPER]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.place.UPPER : Std.Usize := 3#usize

/-- [glaze_joined::place::BASE]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.place.BASE : Std.Usize := 2#usize

/-- [glaze_joined::place::PAIR]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.place.PAIR : Std.Usize := 1#usize

/-- [glaze_joined::place::ONE]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.place.ONE : Std.Usize := 0#usize

/-- [glaze_joined::place::{glaze_joined::place::Placement}::unit_of]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.unit_of
  (self : place.Placement) (sign1 : place.Sign) :
  Result (Std.Usize × Std.Usize × Std.Usize)
  := do
  match sign1 with
  | place.Sign.Chain i =>
    let i1 ← i + 2#usize
    if i1 < self.chain
    then ok (place.ONE, i, 0#usize)
    else
      let i2 ← i + 2#usize
      let i3 ← i2 - self.chain
      ok (place.PAIR, 0#usize, i3)
  | place.Sign.Index i =>
    if i < 3#usize
    then ok (place.BASE, 0#usize, i)
    else
      match i.val with
      | 3 => let i1 ← self.chain - 2#usize
             ok (place.ONE, i1, 0#usize)
      | _ =>
        if i < 6#usize
        then let i1 ← i - 4#usize
             ok (place.UPPER, i1, 0#usize)
        else ok (place.FOUR, 0#usize, 0#usize)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::sign]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.sign
  (self : place.Placement) (sign1 : place.Sign) (k : Std.Usize) :
  Result Std.Usize
  := do
  let (kind, r, off) ← place.Placement.unit_of self sign1
  place.Placement.at self kind r k off

/-- [glaze_joined::place::{glaze_joined::place::Placement}::twins]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.twins
  (self : place.Placement) (sign1 : place.Sign) : Result Std.Usize := do
  let (kind, _, off) ← place.Placement.unit_of self sign1
  let i ← off + 1#usize
  let a ← Array.index_usize self.shape kind
  let i1 ← Array.index_usize a 0#usize
  if i = i1
  then let a1 ← Array.index_usize self.shape kind
       Array.index_usize a1 1#usize
  else ok 0#usize

/-- [glaze_joined::place::{glaze_joined::place::Placement}::twin]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.twin
  (self : place.Placement) (sign1 : place.Sign) (j : Std.Usize) (k : Std.Usize)
  :
  Result Std.Usize
  := do
  let i ← place.Placement.twins self sign1
  massert (j < i)
  let (kind, r, _) ← place.Placement.unit_of self sign1
  let a ← Array.index_usize self.shape kind
  let i1 ← Array.index_usize a 0#usize
  let i2 ← i1 + j
  place.Placement.at self kind r k i2

/-- [glaze_joined::place::{glaze_joined::place::Placement}::mask]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.mask
  (self : place.Placement) (g : Std.Usize) (j : Std.Usize) :
  Result Std.Usize
  := do
  let i ← 4#usize * g
  i + j

/-- [glaze_joined::place::CAPS]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.place.CAPS : Array Std.Usize 2#usize :=
  Array.make 2#usize [ 176#usize, 192#usize ]

/-- [glaze_joined::place::TOSSES]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.place.TOSSES : Std.Usize := 3#usize

/-- [glaze_joined::place::KINDS]
    Source: 'glaze/joined/src/place.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.place.KINDS : Std.Usize := 5#usize

/-- [glaze_joined::place::pairs_of]: loop body 0:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.pairs_of_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ a, a ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, out1))

/-- [glaze_joined::place::pairs_of]: loop 0:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.pairs_of_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1) => place.pairs_of_loop0.body iter1 out1)
    (iter, out)

/-- [glaze_joined::place::pairs_of]: loop body 2:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.pairs_of_loop1_loop0.body
  (a : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some b =>
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ a, b ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, out1))

/-- [glaze_joined::place::pairs_of]: loop 2:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.pairs_of_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) (a : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1) => place.pairs_of_loop1_loop0.body a iter1 out1)
    (iter, out)

/-- [glaze_joined::place::pairs_of]: loop body 1:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.pairs_of_loop1.body
  (sources : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some a =>
    let i ← a + 1#usize
    let out1 ←
      place.pairs_of_loop1_loop0 { start := i, «end» := sources } out a
    ok (cont (iter1, out1))

/-- [glaze_joined::place::pairs_of]: loop 1:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.pairs_of_loop1
  (iter : core.ops.range.Range Std.Usize) (sources : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1) => place.pairs_of_loop1.body sources iter1 out1)
    (iter, out)

/-- [glaze_joined::place::pairs_of]: loop body 3:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.pairs_of_loop2.body
  (sources : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.Usize 2#usize))) (alloc.vec.Vec (Array Std.Usize 2#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← sources - 1#usize
    let i1 ← sources + j
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ i, i1 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, out1))

/-- [glaze_joined::place::pairs_of]: loop 3:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.pairs_of_loop2
  (iter : core.ops.range.Range Std.Usize) (sources : Std.Usize)
  (out : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  loop
    (fun (iter1, out1) => place.pairs_of_loop2.body sources iter1 out1)
    (iter, out)

/-- [glaze_joined::place::pairs_of]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.pairs_of
  (sources : Std.Usize) (twins : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.Usize 2#usize))
  := do
  let out ←
    place.pairs_of_loop0 { start := 0#usize, «end» := sources }
      (alloc.vec.Vec.new (Array Std.Usize 2#usize))
  let out1 ←
    place.pairs_of_loop1 { start := 0#usize, «end» := sources } sources out
  place.pairs_of_loop2 { start := 0#usize, «end» := twins } sources out1

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 0:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop0.body
  (coins : Std.Usize) (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.Usize 5#usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    5#usize) × Std.Usize) ((Array Std.Usize 5#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, «at»))
  | some k =>
    let a ← Array.update first k «at»
    let a1 ← Array.index_usize shape k
    let i ← Array.index_usize a1 2#usize
    let i1 ← i * coins
    let i2 ← core.num.Usize.div_ceil i1 moulin_mpc.layout.SLOTS
    let a2 ← Array.index_usize shape k
    let i3 ← Array.index_usize a2 0#usize
    let a3 ← Array.index_usize shape k
    let i4 ← Array.index_usize a3 1#usize
    let i5 ← i3 + i4
    let i6 ← i2 * i5
    let at1 ← «at» + i6
    ok (cont (iter1, a, at1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 0:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop0
  (iter : core.ops.range.Range Std.Usize) (coins : Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize) («at» : Std.Usize) :
  Result ((Array Std.Usize 5#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, first1, at1) => place.Placement.new_loop0.body coins shape
      iter1 first1 at1)
    (iter, first, «at»)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 3:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop1_loop0_loop0.body
  (shape : Array (Array Std.Usize 3#usize) 5#usize) (k : Std.Usize)
  (units : Std.Usize) (list : alloc.vec.Vec (Array Std.Usize 2#usize))
  (g : Std.Usize) (base : Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let a ← Array.index_usize shape k
    let i ← Array.index_usize a 0#usize
    let opened1 ←
      if p < i
      then
        do
        let i1 := alloc.vec.Vec.len pairs
        let i2 ← g * moulin_mpc.layout.SLOTS
        let i3 ← units - i2
        let i4 ←
          core.cmp.Ord.min.trait_default core.cmp.OrdUsize i3
            moulin_mpc.layout.SLOTS
        alloc.vec.Vec.push opened (i1, ({ start := 0#usize, «end» := i4 } :
          core.ops.range.Range Std.Usize))
      else ok opened
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i1 ← Array.index_usize a1 0#usize
    let i2 ← base + i1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i3 ← Array.index_usize a2 1#usize
    let i4 ← base + i3
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i2, i4 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 3:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop1_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (k : Std.Usize) (units : Std.Usize)
  (list : alloc.vec.Vec (Array Std.Usize 2#usize)) (g : Std.Usize)
  (base : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop1_loop0_loop0.body
      shape k units list g base iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 2:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop1_loop0.body
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize) (k : Std.Usize) (units : Std.Usize)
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
  | some g =>
    let i ← Array.index_usize first k
    let a ← Array.index_usize shape k
    let i1 ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize shape k
    let i2 ← Array.index_usize a1 1#usize
    let i3 ← i1 + i2
    let i4 ← g * i3
    let base ← i + i4
    let i5 := alloc.vec.Vec.len list
    let (pairs1, opened1) ←
      place.Placement.new_loop1_loop0_loop0 { start := 0#usize, «end» := i5 }
        shape pairs opened k units list g base
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 2:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop1_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (k : Std.Usize) (units : Std.Usize)
  (list : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop1_loop0.body shape
      first k units list iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 1:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop1.body
  (coins : Std.Usize) (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize)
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
    let a ← Array.index_usize shape k
    let i ← Array.index_usize a 2#usize
    let units ← i * coins
    let a1 ← Array.index_usize shape k
    let i1 ← Array.index_usize a1 0#usize
    let a2 ← Array.index_usize shape k
    let i2 ← Array.index_usize a2 1#usize
    let list ← place.pairs_of i1 i2
    let i3 ← core.num.Usize.div_ceil units moulin_mpc.layout.SLOTS
    let (pairs1, opened1) ←
      place.Placement.new_loop1_loop0 { start := 0#usize, «end» := i3 } shape
        first pairs opened k units list
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 1:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop1
  (iter : core.ops.range.Range Std.Usize) (coins : Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop1.body coins shape
      first iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 4:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop2.body
  (coins : Std.Usize) (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (first : Array Std.Usize 5#usize)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.Usize
    5#usize) × Std.Usize) ((Array Std.Usize 5#usize) × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (first, «at»))
  | some k =>
    let a ← Array.update first k «at»
    let a1 ← Array.index_usize shape k
    let i ← Array.index_usize a1 2#usize
    let i1 ← i * coins
    let i2 ← core.num.Usize.div_ceil i1 moulin_mpc.layout.SLOTS
    let a2 ← Array.index_usize shape k
    let i3 ← Array.index_usize a2 0#usize
    let a3 ← Array.index_usize shape k
    let i4 ← Array.index_usize a3 1#usize
    let i5 ← i3 + i4
    let i6 ← i2 * i5
    let at1 ← «at» + i6
    ok (cont (iter1, a, at1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 4:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop2
  (iter : core.ops.range.Range Std.Usize) (coins : Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize) («at» : Std.Usize) :
  Result ((Array Std.Usize 5#usize) × Std.Usize)
  := do
  loop
    (fun (iter1, first1, at1) => place.Placement.new_loop2.body coins shape
      iter1 first1 at1)
    (iter, first, «at»)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 7:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop3_loop0_loop0.body
  (shape : Array (Array Std.Usize 3#usize) 5#usize) (k : Std.Usize)
  (units : Std.Usize) (list : alloc.vec.Vec (Array Std.Usize 2#usize))
  (g : Std.Usize) (base : Std.Usize) (iter : core.ops.range.Range Std.Usize)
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
    let a ← Array.index_usize shape k
    let i ← Array.index_usize a 0#usize
    let opened1 ←
      if p < i
      then
        do
        let i1 := alloc.vec.Vec.len pairs
        let i2 ← g * moulin_mpc.layout.SLOTS
        let i3 ← units - i2
        let i4 ←
          core.cmp.Ord.min.trait_default core.cmp.OrdUsize i3
            moulin_mpc.layout.SLOTS
        alloc.vec.Vec.push opened (i1, ({ start := 0#usize, «end» := i4 } :
          core.ops.range.Range Std.Usize))
      else ok opened
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i1 ← Array.index_usize a1 0#usize
    let i2 ← base + i1
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) list p
    let i3 ← Array.index_usize a2 1#usize
    let i4 ← base + i3
    let pairs1 ←
      alloc.vec.Vec.push pairs (Array.make 2#usize [ i2, i4 ] : Array Std.Usize
        2#usize)
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 7:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop3_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (k : Std.Usize) (units : Std.Usize)
  (list : alloc.vec.Vec (Array Std.Usize 2#usize)) (g : Std.Usize)
  (base : Std.Usize) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop3_loop0_loop0.body
      shape k units list g base iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 6:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop3_loop0.body
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize) (k : Std.Usize) (units : Std.Usize)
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
  | some g =>
    let i ← Array.index_usize first k
    let a ← Array.index_usize shape k
    let i1 ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize shape k
    let i2 ← Array.index_usize a1 1#usize
    let i3 ← i1 + i2
    let i4 ← g * i3
    let base ← i + i4
    let i5 := alloc.vec.Vec.len list
    let (pairs1, opened1) ←
      place.Placement.new_loop3_loop0_loop0 { start := 0#usize, «end» := i5 }
        shape pairs opened k units list g base
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 6:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop3_loop0
  (iter : core.ops.range.Range Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize)))
  (k : Std.Usize) (units : Std.Usize)
  (list : alloc.vec.Vec (Array Std.Usize 2#usize)) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop3_loop0.body shape
      first k units list iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop body 5:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.place.Placement.new_loop3.body
  (coins : Std.Usize) (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize) (iter : core.ops.range.Range Std.Usize)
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
    let a ← Array.index_usize shape k
    let i ← Array.index_usize a 2#usize
    let units ← i * coins
    let a1 ← Array.index_usize shape k
    let i1 ← Array.index_usize a1 0#usize
    let a2 ← Array.index_usize shape k
    let i2 ← Array.index_usize a2 1#usize
    let list ← place.pairs_of i1 i2
    let i3 ← core.num.Usize.div_ceil units moulin_mpc.layout.SLOTS
    let (pairs1, opened1) ←
      place.Placement.new_loop3_loop0 { start := 0#usize, «end» := i3 } shape
        first pairs opened k units list
    ok (cont (iter1, pairs1, opened1))

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]: loop 5:
    Source: 'glaze/joined/src/place.rs' -/
@[rust_loop]
def _root_.glaze_joined.place.Placement.new_loop3
  (iter : core.ops.range.Range Std.Usize) (coins : Std.Usize)
  (shape : Array (Array Std.Usize 3#usize) 5#usize)
  (first : Array Std.Usize 5#usize)
  (pairs : alloc.vec.Vec (Array Std.Usize 2#usize))
  (opened : alloc.vec.Vec (Std.Usize × (core.ops.range.Range Std.Usize))) :
  Result ((alloc.vec.Vec (Array Std.Usize 2#usize)) × (alloc.vec.Vec (Std.Usize
    × (core.ops.range.Range Std.Usize))))
  := do
  loop
    (fun (iter1, pairs1, opened1) => place.Placement.new_loop3.body coins shape
      first iter1 pairs1 opened1)
    (iter, pairs, opened)

/-- [glaze_joined::place::{glaze_joined::place::Placement}::new]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.new
  (quartets : Std.Usize) (chain : Std.Usize) (comb : Std.Usize) :
  Result (Option place.Placement)
  := do
  let i ← Array.index_usize place.CAPS 0#usize
  let most ← i * moulin_mpc.layout.SLOTS
  if quartets = 0#usize
  then ok none
  else
    if quartets > most
    then ok none
    else
      if chain < 3#usize
      then ok none
      else
        let i1 ← most / quartets
        if chain > i1
        then ok none
        else
          if comb != 128#usize
          then
            if comb != 64#usize
            then ok none
            else
              let coins ← 4#usize * quartets
              let wide ← lift (UScalar.cast_fromBool .Usize (comb = 128#usize))
              let i2 ← chain - 1#usize
              let i3 ← 2#usize * wide
              let i4 ← 3#usize + i3
              let first := Array.repeat 5#usize 0#usize
              let «at» ← core.num.Usize.div_ceil coins moulin_mpc.layout.SLOTS
              let (first1, at1) ←
                place.Placement.new_loop0
                  { start := 0#usize, «end» := place.KINDS } coins
                  (Array.make 5#usize [
                    Array.make 3#usize [ 1#usize, 1#usize, i2 ],
                    Array.make 3#usize [ 2#usize, 0#usize, 1#usize ],
                    Array.make 3#usize [ 3#usize, 1#usize, 1#usize ],
                    Array.make 3#usize [ 1#usize, i4, 2#usize ],
                    Array.make 3#usize [ 1#usize, 4#usize, wide ]
                    ]) first «at»
              let i5 ← Array.index_usize place.CAPS 0#usize
              if at1 > i5
              then ok none
              else
                let (pairs, opened) ←
                  place.Placement.new_loop1
                    { start := 0#usize, «end» := place.KINDS } coins
                    (Array.make 5#usize [
                      Array.make 3#usize [ 1#usize, 1#usize, i2 ],
                      Array.make 3#usize [ 2#usize, 0#usize, 1#usize ],
                      Array.make 3#usize [ 3#usize, 1#usize, 1#usize ],
                      Array.make 3#usize [ 1#usize, i4, 2#usize ],
                      Array.make 3#usize [ 1#usize, 4#usize, wide ]
                      ]) first1 (alloc.vec.Vec.new (Array Std.Usize 2#usize))
                    (alloc.vec.Vec.new (Std.Usize × (core.ops.range.Range
                    Std.Usize)))
                let i6 := alloc.vec.Vec.len pairs
                let i7 ← Array.index_usize place.CAPS 1#usize
                if i6 > i7
                then ok none
                else
                  let s := alloc.vec.Vec.deref pairs
                  let s1 := alloc.vec.Vec.deref opened
                  let layout ←
                    moulin_mpc.layout.Layout.new at1 s s1 place.TOSSES 0#usize
                  let i8 ← 6#usize + wide
                  ok (some
                    {
                      coins,
                      chain,
                      index := i8,
                      shape :=
                        (Array.make 5#usize [
                          Array.make 3#usize [ 1#usize, 1#usize, i2 ],
                          Array.make 3#usize [ 2#usize, 0#usize, 1#usize ],
                          Array.make 3#usize [ 3#usize, 1#usize, 1#usize ],
                          Array.make 3#usize [ 1#usize, i4, 2#usize ],
                          Array.make 3#usize [ 1#usize, 4#usize, wide ]
                          ]),
                      first := first1,
                      layout
                    })
          else
            let coins ← 4#usize * quartets
            let wide ← lift (UScalar.cast_fromBool .Usize (comb = 128#usize))
            let i2 ← chain - 1#usize
            let i3 ← 2#usize * wide
            let i4 ← 3#usize + i3
            let first := Array.repeat 5#usize 0#usize
            let «at» ← core.num.Usize.div_ceil coins moulin_mpc.layout.SLOTS
            let (first1, at1) ←
              place.Placement.new_loop2
                { start := 0#usize, «end» := place.KINDS } coins
                (Array.make 5#usize [
                  Array.make 3#usize [ 1#usize, 1#usize, i2 ],
                  Array.make 3#usize [ 2#usize, 0#usize, 1#usize ],
                  Array.make 3#usize [ 3#usize, 1#usize, 1#usize ],
                  Array.make 3#usize [ 1#usize, i4, 2#usize ],
                  Array.make 3#usize [ 1#usize, 4#usize, wide ]
                  ]) first «at»
            let i5 ← Array.index_usize place.CAPS 0#usize
            if at1 > i5
            then ok none
            else
              let (pairs, opened) ←
                place.Placement.new_loop3
                  { start := 0#usize, «end» := place.KINDS } coins
                  (Array.make 5#usize [
                    Array.make 3#usize [ 1#usize, 1#usize, i2 ],
                    Array.make 3#usize [ 2#usize, 0#usize, 1#usize ],
                    Array.make 3#usize [ 3#usize, 1#usize, 1#usize ],
                    Array.make 3#usize [ 1#usize, i4, 2#usize ],
                    Array.make 3#usize [ 1#usize, 4#usize, wide ]
                    ]) first1 (alloc.vec.Vec.new (Array Std.Usize 2#usize))
                  (alloc.vec.Vec.new (Std.Usize × (core.ops.range.Range
                  Std.Usize)))
              let i6 := alloc.vec.Vec.len pairs
              let i7 ← Array.index_usize place.CAPS 1#usize
              if i6 > i7
              then ok none
              else
                let s := alloc.vec.Vec.deref pairs
                let s1 := alloc.vec.Vec.deref opened
                let layout ←
                  moulin_mpc.layout.Layout.new at1 s s1 place.TOSSES 0#usize
                let i8 ← 6#usize + wide
                ok (some
                  {
                    coins,
                    chain,
                    index := i8,
                    shape :=
                      (Array.make 5#usize [
                        Array.make 3#usize [ 1#usize, 1#usize, i2 ],
                        Array.make 3#usize [ 2#usize, 0#usize, 1#usize ],
                        Array.make 3#usize [ 3#usize, 1#usize, 1#usize ],
                        Array.make 3#usize [ 1#usize, i4, 2#usize ],
                        Array.make 3#usize [ 1#usize, 4#usize, wide ]
                        ]),
                    first := first1,
                    layout
                  })

/-- [glaze_joined::place::{glaze_joined::place::Placement}::layout]:
    Source: 'glaze/joined/src/place.rs' -/
def _root_.glaze_joined.place.Placement.impl.layout
  (self : place.Placement) : Result moulin_mpc.layout.Layout := do
  ok self.layout

end glaze_joined
