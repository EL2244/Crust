-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarnedGroups.Types
import Rust.RimeEarnedGroups.Funs.GroupsDescribe
import Rust.RimeEarnedGroups.Funs.GroupsPublic
import Rust.RimeEarnedGroups.Funs.GroupsRecord
import Rust.RimeEarnedGroups.Funs.GroupsStore
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::groups::deal::DEALT]
    Source: 'rime-earned/src/groups/deal.rs' -/
@[global_simps, irreducible] def _root_.rime_earned.groups.deal.DEALT : Std.U8 := 2#u8

/-- [rime_earned::groups::deal::CONTEXT]
    Source: 'rime-earned/src/groups/deal.rs' -/
@[global_simps, irreducible]
def _root_.rime_earned.groups.deal.CONTEXT : Slice Std.U8 :=
  Array.to_slice
    (Array.make 16#usize [
      114#u8, 105#u8, 109#u8, 101#u8, 45#u8, 101#u8, 97#u8, 114#u8, 110#u8,
      101#u8, 100#u8, 47#u8, 100#u8, 101#u8, 97#u8, 108#u8
      ])

/-- [rime_earned::groups::deal::draw]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.draw
  (N : Std.Usize) (key : Array Std.U8 64#usize) (kind : Std.U8) (set : Std.U32)
  :
  Result (capped.wipe.Wiped (Array Std.U8 N))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 9#usize [
        100#u8, 101#u8, 97#u8, 108#u8, 45#u8, 100#u8, 114#u8, 97#u8, 119#u8
        ]))
  let i ← groups.draw.hx s
  let s1 ← lift (Array.to_slice key)
  let i1 ← groups.draw.Input.part i s1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  let i2 ← groups.draw.Input.part i1 s2
  let a ← lift (core.num.U32.to_le_bytes set)
  let s3 ← lift (Array.to_slice a)
  let i3 ← groups.draw.Input.part i2 s3
  groups.draw.Input.secret N i3

/-- [rime_earned::groups::deal::seeded]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.seeded_loop0.body
  (key : Array Std.U8 64#usize) (groups1 : alloc.vec.Vec Std.U32)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some x =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) w x
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32)
        groups1 x
    let w1 ← groups.deal.draw 32#usize key 1#u8 i
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a1 := to_slice_mut_back s2
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::groups::deal::seeded]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.seeded_loop0
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 64#usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  (groups1 : alloc.vec.Vec Std.U32) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, w1) => groups.deal.seeded_loop0.body key groups1 iter1 w1)
    (iter, w)

/-- [rime_earned::groups::deal::seeded]: loop body 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.seeded_loop1.body
  (key : Array Std.U8 64#usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U8 32#usize)))) (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U8 32#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some j =>
    if j != i
    then
      let (a, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) w j
      let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
      let i1 ← 1#u32 <<< i
      let i2 ← 1#u32 <<< j
      let i3 ← lift (i1 ||| i2)
      let w1 ← groups.deal.draw 32#usize key 2#u8 i3
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w1 ()
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let a1 := to_slice_mut_back s2
      let v := index_mut_back a1
      ok (cont (iter1, v))
    else ok (cont (iter1, w))

/-- [rime_earned::groups::deal::seeded]: loop 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.seeded_loop1
  (iter : core.ops.range.Range Std.Usize) (key : Array Std.U8 64#usize)
  (i : Std.Usize)
  (w : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize)))
  := do
  loop
    (fun (iter1, w1) => groups.deal.seeded_loop1.body key i iter1 w1)
    (iter, w)

/-- [rime_earned::groups::deal::seeded]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.seeded
  («class» : groups.class.Class) (key : Array Std.U8 64#usize) (i : Std.Usize)
  :
  Result groups.store.Body
  := do
  let b ← groups.store.Body.blank «class»
  let i1 ← groups.class.Class.n «class»
  let i2 ← groups.class.Class.h «class»
  let groups1 ← groups.sets.holders i1 i2 i
  let i3 ← 1#u32 <<< i
  let w ← groups.deal.draw 32#usize key 1#u8 i3
  let i4 := alloc.vec.Vec.len groups1
  let w1 ←
    groups.deal.seeded_loop0 { start := 0#usize, «end» := i4 } key
      b.seeds.shared groups1
  let i5 ← groups.class.Class.n «class»
  let w2 ←
    groups.deal.seeded_loop1 { start := 0#usize, «end» := i5 } key i b.pairs
  ok { b with pairs := w2, seeds := { own := w, shared := w1 } }

/-- [rime_earned::groups::deal::add_part]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.add_part_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize))
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Array Std.I32
    256#usize)) × (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32
    256#usize)))) (Slice (Array Std.I32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize sum i
    let i2 ← Array.index_usize a i1
    let i3 ← p / 256#usize
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32
        256#usize)) x i3
    let i4 ← p % 256#usize
    let i5 ← Array.index_usize a1 i4
    let i6 ← lift (core.num.I32.wrapping_add i2 i5)
    let i7 ← p / 256#usize
    let i8 ← p % 256#usize
    let (a2, index_mut_back) ← Slice.index_mut_usize sum i7
    let a3 ← Array.update a2 i8 i6
    let s := index_mut_back a3
    ok (cont (iter1, s, x))

/-- [rime_earned::groups::deal::add_part]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.add_part_loop
  (iter : core.ops.range.Range Std.Usize)
  (sum : Slice (Array Std.I32 256#usize))
  (x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (Slice (Array Std.I32 256#usize))
  := do
  loop
    (fun (iter1, sum1, x1) => groups.deal.add_part_loop.body iter1 sum1 x1)
    (iter, sum, x)

/-- [rime_earned::groups::deal::add_part]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.add_part
  (source : groups.copies.Source) (key : Array Std.U8 64#usize) (i : Std.Usize)
  (b : groups.store.Body) (sum : Slice (Array Std.I32 256#usize)) :
  Result (Bool × (Slice (Array Std.I32 256#usize)))
  := do
  let i1 ← 1#u32 <<< i
  let w ← groups.deal.draw 64#usize key 3#u8 i1
  let o ← groups.copies.Source.part source i b.seeds w
  match o with
  | none => ok (false, sum)
  | some x =>
    let i2 := Slice.len sum
    let i3 ← 256#usize * i2
    let sum1 ←
      groups.deal.add_part_loop { start := 0#usize, «end» := i3 } sum x
    ok (true, sum1)

/-- [rime_earned::groups::deal::fill]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.fill_loop.body
  (iter : core.ops.range.Range Std.Usize) (d : groups.draw.Draw)
  (out : Slice (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × groups.draw.Draw ×
    (Slice (Array Std.U32 256#usize))) (groups.draw.Draw × (Slice (Array
    Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (d, out))
  | some p =>
    let (i, d1) ← groups.draw.Draw.below_prime d
    let i1 ← p / 256#usize
    let i2 ← p % 256#usize
    let (a, index_mut_back) ← Slice.index_mut_usize out i1
    let a1 ← Array.update a i2 i
    let s := index_mut_back a1
    ok (cont (iter1, d1, s))

/-- [rime_earned::groups::deal::fill]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.fill_loop
  (iter : core.ops.range.Range Std.Usize) (d : groups.draw.Draw)
  (out : Slice (Array Std.U32 256#usize)) :
  Result (groups.draw.Draw × (Slice (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, d1, out1) => groups.deal.fill_loop.body iter1 d1 out1)
    (iter, d, out)

/-- [rime_earned::groups::deal::fill]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.fill
  (d : groups.draw.Draw) (out : Slice (Array Std.U32 256#usize)) :
  Result (groups.draw.Draw × (Slice (Array Std.U32 256#usize)))
  := do
  let i := Slice.len out
  let i1 ← 256#usize * i
  groups.deal.fill_loop { start := 0#usize, «end» := i1 } d out

/-- [rime_earned::groups::deal::step_all]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.step_all_loop.body
  (next : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (bodies : Slice groups.store.Body) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    groups.store.Body)) (Slice groups.store.Body))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bodies)
  | some i =>
    let (b, index_mut_back) ← Slice.index_mut_usize bodies i
    let v := b.share
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut v)
    let s1 ← groups.shamir.step s i next
    let v1 := deref_mut_back s1
    let s2 := index_mut_back { b with share := v1 }
    ok (cont (iter1, s2))

/-- [rime_earned::groups::deal::step_all]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.step_all_loop
  (iter : core.ops.range.Range Std.Usize) (bodies : Slice groups.store.Body)
  (next : Slice (Array Std.U32 256#usize)) :
  Result (Slice groups.store.Body)
  := do
  loop
    (fun (iter1, bodies1) => groups.deal.step_all_loop.body next iter1 bodies1)
    (iter, bodies)

/-- [rime_earned::groups::deal::step_all]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.step_all
  (bodies : Slice groups.store.Body) (next : Slice (Array Std.U32 256#usize)) :
  Result (Slice groups.store.Body)
  := do
  let i := Slice.len bodies
  groups.deal.step_all_loop { start := 0#usize, «end» := i } bodies next

/-- [rime_earned::groups::deal::share_out]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.share_out_loop.body
  (iter : core.ops.range.Range Std.Usize) (bodies : Slice groups.store.Body)
  (d : groups.draw.Draw)
  (next : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice
    groups.store.Body) × groups.draw.Draw × (capped.wipe.Wiped (alloc.vec.Vec
    (Array Std.U32 256#usize)))) (Slice groups.store.Body))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bodies)
  | some _ =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut next)
    let (d1, s1) ← groups.deal.fill d s
    let v := deref_mut_back s1
    let s2 := alloc.vec.Vec.deref v
    let bodies1 ← groups.deal.step_all bodies s2
    ok (cont (iter1, bodies1, d1, v))

/-- [rime_earned::groups::deal::share_out]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.share_out_loop
  (iter : core.ops.range.Range Std.Usize) (bodies : Slice groups.store.Body)
  (d : groups.draw.Draw)
  (next : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (Slice groups.store.Body)
  := do
  loop
    (fun (iter1, bodies1, d1, next1) => groups.deal.share_out_loop.body iter1
      bodies1 d1 next1)
    (iter, bodies, d, next)

/-- [rime_earned::groups::deal::share_out]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.share_out
  (t : Std.Usize) (key : Array Std.U8 64#usize)
  (first : Slice (Array Std.U32 256#usize)) (bodies : Slice groups.store.Body)
  :
  Result (Slice groups.store.Body)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        100#u8, 101#u8, 97#u8, 108#u8, 45#u8, 115#u8, 104#u8, 97#u8, 114#u8,
        101#u8, 115#u8
        ]))
  let i ← groups.draw.hx s
  let s1 ← lift (Array.to_slice key)
  let i1 ← groups.draw.Input.part i s1
  let d ← groups.draw.Input.stream i1
  let a := Array.repeat 256#usize 0#u32
  let i2 := Slice.len first
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i2
  let next ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let bodies1 ←
    groups.deal.share_out_loop { start := 1#usize, «end» := t } bodies d next
  groups.deal.step_all bodies1 first

/-- [rime_earned::groups::deal::through]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.through_loop.body
  (bodies : Slice groups.store.Body) (x : Std.Usize)
  (set : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sum)
    let b ← Slice.index_usize bodies i
    let v := b.share
    let s1 := alloc.vec.Vec.deref v
    let s2 := alloc.vec.Vec.deref set
    let i1 ← groups.shamir.weight s2 i x
    let s3 ← groups.shamir.add_times s s1 i1
    let v1 := deref_mut_back s3
    ok (cont (iter1, v1))

/-- [rime_earned::groups::deal::through]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.through_loop
  (iter : core.ops.range.Range Std.Usize) (bodies : Slice groups.store.Body)
  (x : Std.Usize) (set : alloc.vec.Vec Std.Usize)
  (sum : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, sum1) => groups.deal.through_loop.body bodies x set iter1
      sum1)
    (iter, sum)

/-- [rime_earned::groups::deal::through]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.through
  (bodies : Slice groups.store.Body) (count : Std.Usize) (x : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let i ← groups.sets.all count
  let set ← groups.sets.members i
  let a := Array.repeat 256#usize 0#u32
  let b ← Slice.index_usize bodies 0#usize
  let v := b.share
  let i1 := alloc.vec.Vec.len v
  let v1 ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i1
  let sum ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v1
  groups.deal.through_loop { start := 0#usize, «end» := count } bodies x set
    sum

/-- [rime_earned::groups::deal::apart]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.apart_loop.body
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize)
  (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some c =>
    let i ← Array.index_usize a c
    let i1 ← Array.index_usize b c
    let i2 ← lift (i ^^^ i1)
    let d1 ← lift (d ||| i2)
    ok (cont (iter1, d1))

/-- [rime_earned::groups::deal::apart]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.apart_loop
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U32 256#usize)
  (b : Array Std.U32 256#usize) (d : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => groups.deal.apart_loop.body a b iter1 d1)
    (iter, d)

/-- [rime_earned::groups::deal::apart]:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[reducible]
def _root_.rime_earned.groups.deal.apart
  (a : Array Std.U32 256#usize) (b : Array Std.U32 256#usize) :
  Result Std.U32
  := do
  groups.deal.apart_loop { start := 0#usize, «end» := 256#usize } a b 0#u32

/-- [rime_earned::groups::deal::differ]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.differ_loop.body
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (d : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done d)
  | some l =>
    let a1 ← Slice.index_usize a l
    let a2 ← Slice.index_usize b l
    let i ← groups.deal.apart a1 a2
    let d1 ← lift (d ||| i)
    ok (cont (iter1, d1))

/-- [rime_earned::groups::deal::differ]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.differ_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 256#usize))
  (b : Slice (Array Std.U32 256#usize)) (d : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, d1) => groups.deal.differ_loop.body a b iter1 d1)
    (iter, d)

/-- [rime_earned::groups::deal::differ]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.differ
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize)) :
  Result Std.U32
  := do
  let i := Slice.len a
  groups.deal.differ_loop { start := 0#usize, «end» := i } a b 0#u32

/-- [rime_earned::groups::deal::meet]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.meet_loop.body
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (any : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done any)
  | some l =>
    let a1 ← Slice.index_usize a l
    let a2 ← Slice.index_usize b l
    let i ← groups.deal.apart a1 a2
    let i1 ← lift (core.num.U32.wrapping_sub i 1#u32)
    let i2 ← i1 >>> 31#i32
    let any1 ← lift (any ||| i2)
    ok (cont (iter1, any1))

/-- [rime_earned::groups::deal::meet]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.meet_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice (Array Std.U32 256#usize))
  (b : Slice (Array Std.U32 256#usize)) (any : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, any1) => groups.deal.meet_loop.body a b iter1 any1)
    (iter, any)

/-- [rime_earned::groups::deal::meet]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.meet
  (a : Slice (Array Std.U32 256#usize)) (b : Slice (Array Std.U32 256#usize)) :
  Result Std.U32
  := do
  let i := Slice.len a
  groups.deal.meet_loop { start := 0#usize, «end» := i } a b 0#u32

/-- [rime_earned::groups::deal::unfit]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.unfit_loop.body
  (share : Slice (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some l =>
    let a ← Slice.index_usize share l
    let i ← groups.store.unfit a
    let bad1 ← lift (bad ||| i)
    ok (cont (iter1, bad1))

/-- [rime_earned::groups::deal::unfit]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.unfit_loop
  (iter : core.ops.range.Range Std.Usize)
  (share : Slice (Array Std.U32 256#usize)) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => groups.deal.unfit_loop.body share iter1 bad1)
    (iter, bad)

/-- [rime_earned::groups::deal::unfit]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.unfit
  (share : Slice (Array Std.U32 256#usize)) : Result Std.U32 := do
  let i := Slice.len share
  groups.deal.unfit_loop { start := 0#usize, «end» := i } share 0#u32

/-- [rime_earned::groups::deal::adds_up]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.adds_up_loop0.body
  (t : Std.Usize) (bodies : Slice groups.store.Body)
  (iter : core.ops.range.Range Std.Usize) (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some i =>
    let i1 ← i + 1#usize
    let w ← groups.deal.through bodies t i1
    let s := alloc.vec.Vec.deref w
    let b ← Slice.index_usize bodies i
    let v := b.share
    let s1 := alloc.vec.Vec.deref v
    let i2 ← groups.deal.differ s s1
    let bad1 ← lift (bad ||| i2)
    ok (cont (iter1, bad1))

/-- [rime_earned::groups::deal::adds_up]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.adds_up_loop0
  (iter : core.ops.range.Range Std.Usize) (t : Std.Usize)
  (bodies : Slice groups.store.Body) (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => groups.deal.adds_up_loop0.body t bodies iter1 bad1)
    (iter, bad)

/-- [rime_earned::groups::deal::adds_up]: loop body 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.adds_up_loop1.body
  (bodies : Slice groups.store.Body) (iter : core.ops.range.Range Std.Usize)
  (bad : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U32) Std.U32)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bad)
  | some i =>
    let b ← Slice.index_usize bodies i
    let v := b.share
    let s := alloc.vec.Vec.deref v
    let i1 ← groups.deal.unfit s
    let bad1 ← lift (bad ||| i1)
    ok (cont (iter1, bad1))

/-- [rime_earned::groups::deal::adds_up]: loop 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.adds_up_loop1
  (iter : core.ops.range.Range Std.Usize) (bodies : Slice groups.store.Body)
  (bad : Std.U32) :
  Result Std.U32
  := do
  loop
    (fun (iter1, bad1) => groups.deal.adds_up_loop1.body bodies iter1 bad1)
    (iter, bad)

/-- [rime_earned::groups::deal::adds_up]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.adds_up
  (t : Std.Usize) (bodies : Slice groups.store.Body)
  (first : Slice (Array Std.U32 256#usize)) :
  Result Bool
  := do
  let w ← groups.deal.through bodies t 0#usize
  let s := alloc.vec.Vec.deref w
  let i ← groups.deal.differ s first
  let i1 ← t - 1#usize
  let w1 ← groups.deal.through bodies i1 0#usize
  let s1 := alloc.vec.Vec.deref w1
  let i2 ← groups.deal.meet s1 first
  let bad ← lift (i ||| i2)
  let i3 := Slice.len bodies
  let bad1 ← groups.deal.adds_up_loop0 { start := t, «end» := i3 } t bodies bad
  let i4 := Slice.len bodies
  let bad2 ←
    groups.deal.adds_up_loop1 { start := 0#usize, «end» := i4 } bodies bad1
  let i5 ← core.hint.black_box bad2
  ct.open core.core.marker.CopyBool (i5 = 0#u32)

/-- [rime_earned::groups::deal::residues]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.residues_loop.body
  (s : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some p =>
    let i ← p / 256#usize
    let i1 ← p % 256#usize
    let a ← Slice.index_usize s i
    let i2 ← Array.index_usize a i1
    let i3 ← lift (core.convert.num.FromI64I32.from i2)
    let i4 ← prime.reduce_signed i3
    let i5 ← p / 256#usize
    let (a1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) out i5
    let i6 ← p % 256#usize
    let a2 ← Array.update a1 i6 i4
    let v := index_mut_back a2
    ok (cont (iter1, v))

/-- [rime_earned::groups::deal::residues]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.residues_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice (Array Std.I32 256#usize))
  (out : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, out1) => groups.deal.residues_loop.body s iter1 out1)
    (iter, out)

/-- [rime_earned::groups::deal::residues]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.residues
  (s : Slice (Array Std.I32 256#usize)) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let a := Array.repeat 256#usize 0#u32
  let i := Slice.len s
  let v ←
    alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32) a
      i
  let out ←
    capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
      U32.Insts.ZeroizeDefaultIsZeroes))) v
  let i1 := Slice.len s
  let i2 ← 256#usize * i1
  groups.deal.residues_loop { start := 0#usize, «end» := i2 } s out

/-- [rime_earned::groups::deal::image]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.image_loop0.body
  (s : Slice (Array Std.I32 256#usize)) (iter : core.ops.range.Range Std.Usize)
  (lifted : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize)))) (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.U32 256#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lifted)
  | some r =>
    let a ← Slice.index_usize s r
    let a1 ← mldsa.ring.lifted a
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) lifted r
    let v := index_mut_back a1
    ok (cont (iter1, v))

/-- [rime_earned::groups::deal::image]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.image_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice (Array Std.I32 256#usize))
  (lifted : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))) :
  Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  loop
    (fun (iter1, lifted1) => groups.deal.image_loop0.body s iter1 lifted1)
    (iter, lifted)

/-- [rime_earned::groups::deal::image]: loop body 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.image_loop1.body
  (l : Std.Usize) (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize)
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v1)
  | some r =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U32 256#usize)) v1 r
    let i ← l + r
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let a2 ← mldsa.ring.add_assign a a1
    let v2 := index_mut_back a2
    ok (cont (iter1, v2))

/-- [rime_earned::groups::deal::image]: loop 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.image_loop1
  (iter : core.ops.range.Range Std.Usize) (l : Std.Usize)
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (v1 : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, v2) => groups.deal.image_loop1.body l v iter1 v2)
    (iter, v1)

/-- [rime_earned::groups::deal::image]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.image
  («class» : groups.class.Class) (rho : Array Std.U8 32#usize)
  (s : Slice (Array Std.I32 256#usize)) :
  Result (core.result.Result (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32
    256#usize))) Abort)
  := do
  let r ← group.matrix «class».row.set rho
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let l ← groups.class.Class.l «class»
    let a := Array.repeat 256#usize 0#u32
    let i := Slice.len s
    let v ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
        a i
    let lifted ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v
    let a1 := Array.repeat 256#usize 0#u32
    let i1 := Slice.len s
    let i2 ← i1 - l
    let v1 ←
      alloc.vec.from_elem (core.clone.CloneArray 256#usize core.clone.CloneU32)
        a1 i2
    let t ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket
        U32.Insts.ZeroizeDefaultIsZeroes))) v1
    let i3 := Slice.len s
    let lifted1 ←
      groups.deal.image_loop0 { start := 0#usize, «end» := i3 } s lifted
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice (Array
        Std.U32 256#usize)) lifted1 { «end» := l }
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut t)
    let s3 ← mldsa.ring.Matrix.times val s1 s2
    let i4 := Slice.len s
    let i5 ← i4 - l
    let v2 := deref_mut_back s3
    let v3 ←
      groups.deal.image_loop1 { start := 0#usize, «end» := i5 } l lifted1 v2
    ok (core.result.Result.Ok v3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize)))
      (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::deal::pad]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.pad
  (did : Array Std.U8 64#usize) (i : Std.Usize) (ct1 : Slice Std.U8)
  (shared : Array Std.U8 32#usize) (len : Std.Usize) :
  Result (capped.wipe.Wiped (alloc.vec.Vec Std.U8))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 10#usize [
        112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8, 45#u8, 112#u8, 97#u8,
        100#u8
        ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice did)
  let f1 ← frame.Framed.part f s1
  let i1 ← lift (UScalar.cast .U16 i)
  let f2 ← frame.Framed.word f1 i1
  let f3 ← frame.Framed.part f2 ct1
  let s2 ← lift (Array.to_slice shared)
  let f4 ← frame.Framed.part f3 s2
  frame.Framed.stream f4 len

/-- [rime_earned::groups::deal::signed]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.signed
  (did : Array Std.U8 64#usize) (i : Std.Usize) (ek : Slice Std.U8)
  (body : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ 112#u8, 97#u8, 114#u8, 99#u8, 101#u8, 108#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice did)
  let f1 ← frame.Framed.part f s1
  let i1 ← lift (UScalar.cast .U16 i)
  let f2 ← frame.Framed.word f1 i1
  let f3 ← frame.Framed.part f2 ek
  let f4 ← frame.Framed.part f3 body
  frame.Framed.public 64#usize f4

/-- [rime_earned::groups::deal::asked]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.asked
  (did : Array Std.U8 64#usize) (i : Std.Usize) (ek : Slice Std.U8) :
  Result (Array Std.U8 64#usize)
  := do
  let s ← lift (Array.to_slice (Array.make 3#usize [ 97#u8, 115#u8, 107#u8 ]))
  let f ← frame.h s
  let s1 ← lift (Array.to_slice did)
  let f1 ← frame.Framed.part f s1
  let i1 ← lift (UScalar.cast .U16 i)
  let f2 ← frame.Framed.word f1 i1
  let f3 ← frame.Framed.part f2 ek
  frame.Framed.public 64#usize f3

/-- [rime_earned::groups::deal::true_ask]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.true_ask
  (d : groups.describe.Description) (i : Std.Usize) (ask : Slice Std.U8) :
  Result Bool
  := do
  let i1 := Slice.len ask
  let i2 ← capped.ext.KEM + capped.ext.SIGNATURE
  if i1 = i2
  then
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) ask
        { «end» := capped.ext.KEM }
    let b ← capped.ext.kem_valid s
    if b
    then
      let s1 ← groups.describe.Description.identity d i
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) ask
          { «end» := capped.ext.KEM }
      let a ← groups.deal.asked d.did i s2
      let s3 ← lift (Array.to_slice a)
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) ask
          { start := capped.ext.KEM }
      capped.ext.verify s1 groups.deal.CONTEXT s3 s4
    else ok false
  else ok false

/-- [rime_earned::groups::deal::link_keys]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.link_keys_loop.body
  (d : groups.describe.Description) (asks : Slice (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U8)) × Bool) ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (out, good))
  | some i =>
    let good1 : Bool ←
      if good
      then
        do
        let v ← Slice.index_usize asks i
        let s := alloc.vec.Vec.deref v
        groups.deal.true_ask d i s
      else ok false
    if good1
    then
      let v ← Slice.index_usize asks i
      let s ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
          Std.U8) v { «end» := capped.ext.KEM }
      let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let out1 ← alloc.vec.Vec.push out v1
      ok (cont (iter1, out1, true))
    else ok (cont (iter1, out, false))

/-- [rime_earned::groups::deal::link_keys]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.link_keys_loop
  (iter : core.ops.range.Range Std.Usize) (d : groups.describe.Description)
  (asks : Slice (alloc.vec.Vec Std.U8))
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result ((alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, out1, good1) => groups.deal.link_keys_loop.body d asks iter1
      out1 good1)
    (iter, out, good)

/-- [rime_earned::groups::deal::link_keys]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.link_keys
  (d : groups.describe.Description) (asks : Slice (alloc.vec.Vec Std.U8)) :
  Result (core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8)) Abort)
  := do
  let i := Slice.len asks
  let (out, good) ←
    groups.deal.link_keys_loop { start := 0#usize, «end» := i } d asks
      (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
  if good
  then ok (core.result.Result.Ok out)
  else ok (core.result.Result.Err Abort.Malformed)

/-- [rime_earned::groups::deal::absorb]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.absorb_loop0.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v a
    let s ← lift (Array.to_slice a1)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [rime_earned::groups::deal::absorb]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.absorb_loop0
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.deal.absorb_loop0.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::deal::absorb]: loop body 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.absorb_loop1.body
  (v : alloc.vec.Vec (Array Std.U32 256#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some p =>
    let i ← p / 256#usize
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U32
        256#usize)) v i
    let i1 ← p % 256#usize
    let i2 ← Array.index_usize a i1
    let a1 ← lift (core.num.U32.to_le_bytes i2)
    let s ← lift (Array.to_slice a1)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [rime_earned::groups::deal::absorb]: loop 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.absorb_loop1
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (v : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.deal.absorb_loop1.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::deal::absorb]: loop body 2:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.absorb_loop2.body
  (v : alloc.vec.Vec (Array Std.U8 32#usize))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some a =>
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        32#usize)) v a
    let s ← lift (Array.to_slice a1)
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [rime_earned::groups::deal::absorb]: loop 2:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.absorb_loop2
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.deal.absorb_loop2.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::deal::absorb]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.absorb
  (x : mldsa.keccak.Xof) (b : groups.store.Body) :
  Result mldsa.keccak.Xof
  := do
  let a := b.seeds.own
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  let x1 ← mldsa.keccak.Xof.absorb x s
  let v := b.seeds.shared
  let i := alloc.vec.Vec.len v
  let x2 ← groups.deal.absorb_loop0 { start := 0#usize, «end» := i } x1 v
  let i1 := alloc.vec.Vec.len b.share
  let i2 ← 256#usize * i1
  let x3 ←
    groups.deal.absorb_loop1 { start := 0#usize, «end» := i2 } x2 b.share
  let i3 := alloc.vec.Vec.len b.pairs
  groups.deal.absorb_loop2 { start := 0#usize, «end» := i3 } x3 b.pairs

/-- [rime_earned::groups::deal::waiting]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.waiting_loop0.body
  (v : alloc.vec.Vec groups.store.Body) (iter : core.ops.range.Range Std.Usize)
  (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        groups.store.Body) v i
    let x1 ← groups.deal.absorb x b
    ok (cont (iter1, x1))

/-- [rime_earned::groups::deal::waiting]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.waiting_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec groups.store.Body)
  (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.deal.waiting_loop0.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::deal::waiting]: loop body 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.waiting_loop1.body
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (iter : core.ops.range.Range Std.Usize) (x : mldsa.keccak.Xof) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × mldsa.keccak.Xof)
    mldsa.keccak.Xof)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let v1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) v i
    let s := alloc.vec.Vec.deref v1
    let x1 ← mldsa.keccak.Xof.absorb x s
    ok (cont (iter1, x1))

/-- [rime_earned::groups::deal::waiting]: loop 1:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.waiting_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (x : mldsa.keccak.Xof) :
  Result mldsa.keccak.Xof
  := do
  loop
    (fun (iter1, x1) => groups.deal.waiting_loop1.body v iter1 x1)
    (iter, x)

/-- [rime_earned::groups::deal::waiting]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.waiting
  (d : groups.deal.Deal) :
  Result (capped.wipe.Wiped (Array Std.U8 32#usize))
  := do
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [ 103#u8, 117#u8, 97#u8, 114#u8, 100#u8 ]))
  let x ← groups.draw.hk s
  let i := alloc.vec.Vec.len d.bodies
  let x1 ←
    groups.deal.waiting_loop0 { start := 0#usize, «end» := i } d.bodies x
  let i1 := alloc.vec.Vec.len d.links
  let x2 ←
    groups.deal.waiting_loop1 { start := 0#usize, «end» := i1 } d.links x1
  let s1 ← lift (Array.to_slice d.d.did)
  let x3 ← mldsa.keccak.Xof.absorb x2 s1
  let s2 := alloc.vec.Vec.deref d.record.bytes
  let x4 ← mldsa.keccak.Xof.absorb x3 s2
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) d.key ()
  let x5 ← mldsa.keccak.Xof.absorb x4 s3
  let s4 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) d.signing ()
  let x6 ← mldsa.keccak.Xof.absorb x5 s4
  let s5 ← lift (Array.to_slice d.source.sid)
  let x7 ← mldsa.keccak.Xof.with x6 s5
  let s6 ← lift (Array.to_slice d.source.salt)
  let x8 ← mldsa.keccak.Xof.with x7 s6
  groups.public.secret 32#usize x8

/-- [rime_earned::groups::deal::guarded]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.guarded (d : groups.deal.Deal) : Result Bool := do
  let w ← groups.deal.waiting d
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) w ()
  let a := d.guard
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a ()
  capped.wipe.same s s1

/-- [rime_earned::groups::deal::deals]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.deals
  (d : groups.describe.Description) (seed : Array Std.U8 64#usize) :
  Result Bool
  := do
  let r ← groups.describe.dealer_key seed
  match r with
  | core.result.Result.Ok vk =>
    let s ← groups.describe.Description.dealer d
    let w ←
      capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) vk
    let s1 := alloc.vec.Vec.deref w
    capped.wipe.same s s1
  | core.result.Result.Err _ => ok false

/-- [rime_earned::groups::deal::for_deal]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.for_deal
  (description : Slice Std.U8) :
  Result (core.result.Result groups.describe.Description Abort)
  := do
  let r ← groups.describe.Description.read description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val.dealt
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.describe.Description (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::new]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.Deal.new_loop.body
  (r : params.Row) (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (a2 : Array Std.U8 64#usize) (source : groups.copies.Source)
  (iter : core.ops.range.Range Std.Usize)
  (bodies : alloc.vec.Vec groups.store.Body) (good : Bool)
  (s : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    groups.store.Body) × Bool × (capped.wipe.Wiped (alloc.vec.Vec (Array
    Std.I32 256#usize)))) ((alloc.vec.Vec groups.store.Body) × Bool ×
    (capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (bodies, good, s))
  | some i =>
    let b ← groups.deal.seeded { row := r, alpha := a, weights := a1 } a2 i
    let bodies1 ← alloc.vec.Vec.push bodies b
    let b1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        groups.store.Body) bodies1 i
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s)
    let (b2, s2) ← groups.deal.add_part source a2 i b1 s1
    let v := deref_mut_back s2
    ok (cont (iter1, bodies1, good && b2, v))

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::new]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.Deal.new_loop
  (iter : core.ops.range.Range Std.Usize) (r : params.Row)
  (a : Array Std.U64 9#usize)
  (a1 : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize)
  (a2 : Array Std.U8 64#usize) (source : groups.copies.Source)
  (bodies : alloc.vec.Vec groups.store.Body) (good : Bool)
  (s : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))) :
  Result ((alloc.vec.Vec groups.store.Body) × Bool × (capped.wipe.Wiped
    (alloc.vec.Vec (Array Std.I32 256#usize))))
  := do
  loop
    (fun (iter1, bodies1, good1, s1) => groups.deal.Deal.new_loop.body r a a1
      a2 source iter1 bodies1 good1 s1)
    (iter, bodies, good, s)

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::new]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Deal.new
  (seed : Array Std.U8 64#usize) (description : Slice Std.U8)
  (asks : Slice (alloc.vec.Vec Std.U8)) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result groups.deal.Deal Abort)
  := do
  let r ← groups.deal.for_deal description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← groups.deal.deals val seed
    if b
    then
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice fresh)
      let s1 ← lift (Array.to_slice a)
      let b1 ← capped.wipe.same s s1
      if b1
      then ok (core.result.Result.Err Abort.Refused)
      else
        let s2 ← lift (Array.to_slice fresh)
        let s3 ← lift (Array.to_slice seed)
        let b2 ← capped.wipe.same s2 s3
        if b2
        then ok (core.result.Result.Err Abort.Refused)
        else
          let i := Slice.len asks
          let i1 ← groups.class.Class.n val.class
          if i != i1
          then ok (core.result.Result.Err Abort.Refused)
          else
            let r1 ← groups.deal.link_keys val asks
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              let s4 ←
                lift (Array.to_slice
                  (Array.make 10#usize [
                    100#u8, 101#u8, 97#u8, 108#u8, 45#u8, 98#u8, 121#u8,
                    116#u8, 101#u8, 115#u8
                    ]))
              let f ← frame.h s4
              let s5 ← lift (Array.to_slice val.did)
              let f1 ← frame.Framed.part f s5
              let s6 ← lift (Array.to_slice seed)
              let f2 ← frame.Framed.part f1 s6
              let s7 ← lift (Array.to_slice fresh)
              let f3 ← frame.Framed.part f2 s7
              let bytes ← frame.Framed.secret 64#usize f3
              let s8 ←
                lift (Array.to_slice
                  (Array.make 4#usize [ 100#u8, 101#u8, 97#u8, 108#u8 ]))
              let i2 ← groups.draw.hx s8
              let s9 ← lift (Array.to_slice val.did)
              let i3 ← groups.draw.Input.part i2 s9
              let a1 ← groups.class.Class.digest val.class
              let s10 ← lift (Array.to_slice a1)
              let i4 ← groups.draw.Input.part i3 s10
              let s11 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) bytes ()
              let i5 ← groups.draw.Input.part i4 s11
              let key ← groups.draw.Input.secret 64#usize i5
              let names ← groups.deal.draw 160#usize key 0#u8 0#u32
              let s12 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) names ()
              ct.open_slice core.marker.CopyU8 s12
              let s13 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) names ()
              let sid ← pack.digest_at s13 0#usize
              let s14 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) names ()
              let salt ← pack.digest_at s14 64#usize
              let s15 ←
                core.array.Array.index (core.ops.index.IndexSlice
                  (core.slice.index.SliceIndexRangeFullSlice Std.U8)) names ()
              let w ← capped.wipe.cut 32#usize s15 128#usize
              let rho ← rows.matrix_seed val.class.row w
              let source ← groups.copies.Source.new val.class sid salt
              let a2 := Array.repeat 256#usize 0#i32
              let i6 ← groups.class.Class.polys val.class
              let v ←
                alloc.vec.from_elem (core.clone.CloneArray 256#usize
                  core.clone.CloneI32) a2 i6
              let s16 ←
                capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (Array.Insts.ZeroizeZeroize 256#usize
                  (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)))
                  v
              let i7 ← groups.class.Class.n val.class
              let (bodies, good, s17) ←
                groups.deal.Deal.new_loop { start := 0#usize, «end» := i7 }
                  val.class.row val.class.alpha val.class.weights key source
                  (alloc.vec.Vec.new groups.store.Body) true s16
              let i8 ← groups.class.Class.l val.class
              let s18 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice (Array Std.I32
                  256#usize)) s17 { «end» := i8 }
              let first ← groups.deal.residues s18
              let i9 ← groups.class.Class.t val.class
              let s19 := alloc.vec.Vec.deref first
              let (s20, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut bodies)
              let s21 ← groups.deal.share_out i9 key s19 s20
              if good
              then
                let i10 ← groups.class.Class.t val.class
                let bodies1 := deref_mut_back s21
                let s22 := alloc.vec.Vec.deref bodies1
                let s23 := alloc.vec.Vec.deref first
                let b3 ← groups.deal.adds_up i10 s22 s23
                if b3
                then
                  let s24 := alloc.vec.Vec.deref s17
                  let r2 ← groups.deal.image val.class rho s24
                  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                  match cf2 with
                  | core.ops.control_flow.ControlFlow.Continue val2 =>
                    let s25 := alloc.vec.Vec.deref val2
                    ct.open_slice (Array.Insts.CoreMarkerCopy 256#usize
                      core.marker.CopyU32) s25
                    let s26 := alloc.vec.Vec.deref val2
                    let r3 ← groups.record.Record.new val sid salt rho s26
                    match r3 with
                    | core.result.Result.Ok record =>
                      let signing ← groups.describe.identity_seed seed
                      let a3 := Array.repeat 32#usize 0#u8
                      let guard ←
                        capped.wipe.Wiped.new (Array.Insts.ZeroizeZeroize
                          32#usize (zeroize.Zeroize.Blanket
                          U8.Insts.ZeroizeDefaultIsZeroes)) a3
                      let w1 ←
                        groups.deal.waiting
                          {
                            d := val,
                            signing,
                            key := key,
                            links := val1,
                            source,
                            record,
                            bodies := bodies1,
                            guard
                          }
                      ok (core.result.Result.Ok
                        {
                          d := val,
                          signing,
                          key := key,
                          links := val1,
                          source,
                          record,
                          bodies := bodies1,
                          guard := w1
                        })
                    | core.result.Result.Err _ =>
                      ok (core.result.Result.Err Abort.Nobody)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      groups.deal.Deal (core.convert.FromSame Abort) residual
                else ok (core.result.Result.Err Abort.Nobody)
              else ok (core.result.Result.Err Abort.Nobody)
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                groups.deal.Deal (core.convert.FromSame Abort) residual
    else ok (core.result.Result.Err Abort.Fault)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.deal.Deal (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::drawn]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Deal.drawn
  (self : groups.deal.Deal) (i : Std.Usize) :
  Result (core.result.Result groups.deal.Drawn Abort)
  := do
  let b ← groups.deal.guarded self
  if b
  then
    let i1 := alloc.vec.Vec.len self.bodies
    if i >= i1
    then ok (core.result.Result.Err Abort.Refused)
    else
      let b1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          groups.store.Body) self.bodies i
      let o ← groups.rests.Source.drawn self.source i b1.seeds
      match o with
      | none => ok (core.result.Result.Err Abort.Nobody)
      | some digest =>
        ok (core.result.Result.Ok { sid := self.source.sid, i, digest })
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::owns]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Deal.owns
  (self : groups.deal.Deal) (x : groups.deal.Drawn) (i : Std.Usize) :
  Result Bool
  := do
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 x.sid
      self.source.sid
  if b
  then ok (x.i = i)
  else ok false

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::whole]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.Deal.whole_loop.body
  (d : groups.describe.Description)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : groups.copies.Source)
  (r : groups.record.Record) (v1 : alloc.vec.Vec groups.store.Body)
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (drawn : Slice groups.deal.Drawn) (iter : core.ops.range.Range Std.Usize)
  (fine : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fine)
  | some i =>
    let d1 ← Slice.index_usize drawn i
    let b ←
      groups.deal.Deal.owns
        {
          d,
          signing := w,
          key := w1,
          links := v,
          source := s,
          record := r,
          bodies := v1,
          guard := w2
        } d1 i
    ok (cont (iter1, fine && b))

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::whole]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.Deal.whole_loop
  (iter : core.ops.range.Range Std.Usize) (d : groups.describe.Description)
  (w : capped.wipe.Wiped (Array Std.U8 32#usize))
  (w1 : capped.wipe.Wiped (Array Std.U8 64#usize))
  (v : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (s : groups.copies.Source)
  (r : groups.record.Record) (v1 : alloc.vec.Vec groups.store.Body)
  (w2 : capped.wipe.Wiped (Array Std.U8 32#usize))
  (drawn : Slice groups.deal.Drawn) (fine : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fine1) => groups.deal.Deal.whole_loop.body d w w1 v s r v1 w2
      drawn iter1 fine1)
    (iter, fine)

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::whole]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Deal.whole
  (self : groups.deal.Deal) (drawn : Slice groups.deal.Drawn) :
  Result Bool
  := do
  let i := Slice.len drawn
  let i1 := alloc.vec.Vec.len self.bodies
  let i2 := Slice.len drawn
  groups.deal.Deal.whole_loop { start := 0#usize, «end» := i2 } self.d
    self.signing self.key self.links self.source self.record self.bodies
    self.guard drawn (i = i1)

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::parcel]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Deal.parcel
  (self : groups.deal.Deal) (i : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let b ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      groups.store.Body) self.bodies i
  let boxed ← groups.store.write self.record i b
  let v ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.links i
  let s := alloc.vec.Vec.deref v
  let a := self.key
  let i1 ← 1#u32 <<< i
  let w ← groups.deal.draw 32#usize a 4#u8 i1
  let (out, shared) ← capped.ext.encaps s w
  let s1 := alloc.vec.Vec.deref out
  let i2 := alloc.vec.Vec.len boxed
  let hide ← groups.deal.pad self.d.did i s1 shared i2
  let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut boxed)
  let s3 := alloc.vec.Vec.deref hide
  let s4 ← capped.wipe.xor s2 s3
  let v1 := deref_mut_back s4
  let s5 := alloc.vec.Vec.deref v1
  ct.open_slice core.marker.CopyU8 s5
  let s6 := alloc.vec.Vec.deref self.record.bytes
  let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
  let s7 := alloc.vec.Vec.deref v1
  let out2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out1 s7
  let i3 ← 1#u32 <<< i
  let rnd ← groups.deal.draw 32#usize a 5#u8 i3
  let a1 := self.signing
  let v2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
      Std.U8)) self.links i
  let s8 := alloc.vec.Vec.deref v2
  let s9 := alloc.vec.Vec.deref out2
  let a2 ← groups.deal.signed self.d.did i s8 s9
  let s10 ← lift (Array.to_slice a2)
  let o ← capped.ext.sign a1 groups.deal.CONTEXT s10 rnd
  match o with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some sig =>
    let s11 := alloc.vec.Vec.deref out2
    let s12 := alloc.vec.Vec.deref sig
    pack.join s11 s12

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::finish]: loop body 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop_body]
def _root_.rime_earned.groups.deal.Deal.finish_loop.body
  (drawn : alloc.vec.Vec groups.deal.Drawn)
  (iter : core.ops.range.Range Std.Usize) (self : groups.deal.Deal)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × groups.deal.Deal ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool) (groups.deal.Deal ×
    (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, parcels, good))
  | some i =>
    let (b, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        groups.store.Body) self.bodies i
    let a := b.drawn
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let d ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        groups.deal.Drawn) drawn i
    let a1 := d.digest
    let s1 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
    let a2 := to_slice_mut_back s2
    let v := index_mut_back { b with drawn := a2 }
    let v1 ← groups.deal.Deal.parcel { self with bodies := v } i
    let parcels1 ← alloc.vec.Vec.push parcels v1
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec
        Std.U8)) parcels1 i
    let b1 ← alloc.vec.Vec.is_empty Global v2
    ok (cont (iter1, { self with bodies := v }, parcels1, good && (¬ b1)))

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::finish]: loop 0:
    Source: 'rime-earned/src/groups/deal.rs' -/
@[rust_loop]
def _root_.rime_earned.groups.deal.Deal.finish_loop
  (iter : core.ops.range.Range Std.Usize) (self : groups.deal.Deal)
  (drawn : alloc.vec.Vec groups.deal.Drawn)
  (parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (good : Bool) :
  Result (groups.deal.Deal × (alloc.vec.Vec (alloc.vec.Vec Std.U8)) × Bool)
  := do
  loop
    (fun (iter1, self1, parcels1, good1) => groups.deal.Deal.finish_loop.body
      drawn iter1 self1 parcels1 good1)
    (iter, self, parcels, good)

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Deal}::finish]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Deal.finish
  (self : groups.deal.Deal) (drawn : alloc.vec.Vec groups.deal.Drawn) :
  Result (core.result.Result groups.deal.Dealt Abort)
  := do
  let b ← groups.deal.guarded self
  if b
  then
    let s := alloc.vec.Vec.deref drawn
    let b1 ← groups.deal.Deal.whole self s
    if b1
    then
      let i := alloc.vec.Vec.len drawn
      let (self1, parcels, good) ←
        groups.deal.Deal.finish_loop { start := 0#usize, «end» := i } self
          drawn (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) true
      if good
      then
        let a ← groups.record.Record.name self1.record
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 self1.record.bytes
        ok (core.result.Result.Ok { kid := a, record := v, parcels })
      else ok (core.result.Result.Err Abort.Nobody)
    else ok (core.result.Result.Err Abort.Refused)
  else ok (core.result.Result.Err Abort.Fault)

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Receiver}::start]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Receiver.start
  (seed : Array Std.U8 64#usize) (description : Slice Std.U8)
  (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (groups.deal.Receiver × (alloc.vec.Vec Std.U8))
    Abort)
  := do
  let r ← groups.deal.for_deal description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← groups.describe.Description.party_of val seed
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let a := Array.repeat 64#usize 0#u8
      let s ← lift (Array.to_slice fresh)
      let s1 ← lift (Array.to_slice a)
      let b ← capped.wipe.same s s1
      if b
      then ok (core.result.Result.Err Abort.Refused)
      else
        let s2 ← lift (Array.to_slice fresh)
        let s3 ← lift (Array.to_slice seed)
        let b1 ← capped.wipe.same s2 s3
        if b1
        then ok (core.result.Result.Err Abort.Refused)
        else
          let s4 ←
            lift (Array.to_slice
              (Array.make 4#usize [ 108#u8, 105#u8, 110#u8, 107#u8 ]))
          let f ← frame.h s4
          let s5 ← lift (Array.to_slice val.did)
          let f1 ← frame.Framed.part f s5
          let i ← lift (UScalar.cast .U16 val1)
          let f2 ← frame.Framed.word f1 i
          let s6 ← lift (Array.to_slice seed)
          let f3 ← frame.Framed.part f2 s6
          let s7 ← lift (Array.to_slice fresh)
          let f4 ← frame.Framed.part f3 s7
          let both ← frame.Framed.secret 96#usize f4
          let s8 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) both ()
          let dz ← capped.wipe.cut 64#usize s8 0#usize
          let ek ← capped.ext.kem_public dz
          let s9 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) both ()
          let rnd ← capped.wipe.cut 32#usize s9 64#usize
          let s10 := alloc.vec.Vec.deref ek
          ct.open_slice core.marker.CopyU8 s10
          let w ← groups.describe.identity_seed seed
          let s11 := alloc.vec.Vec.deref ek
          let a1 ← groups.deal.asked val.did val1 s11
          let s12 ← lift (Array.to_slice a1)
          let o ← capped.ext.sign w groups.deal.CONTEXT s12 rnd
          match o with
          | none => ok (core.result.Result.Err Abort.Nobody)
          | some sig =>
            let s13 := alloc.vec.Vec.deref ek
            let s14 := alloc.vec.Vec.deref sig
            let ask ← pack.join s13 s14
            ok (core.result.Result.Ok ({ d := val, i := val1, dz := dz, ek },
              ask))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (groups.deal.Receiver × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (groups.deal.Receiver × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      Abort) residual

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Receiver}::signed_by_dealer]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Receiver.signed_by_dealer
  (self : groups.deal.Receiver) (parcel : Slice Std.U8) : Result Bool := do
  let i ← groups.record.Record.len self.d.class
  let i1 ← capped.ext.KEM + i
  let i2 ← groups.store.size self.d.class
  let «end» ← i1 + i2
  let i3 := Slice.len parcel
  let i4 ← «end» + capped.ext.SIGNATURE
  if i3 = i4
  then
    let s ← groups.describe.Description.dealer self.d
    let s1 := alloc.vec.Vec.deref self.ek
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) parcel 
        { «end» }
    let a ← groups.deal.signed self.d.did self.i s1 s2
    let s3 ← lift (Array.to_slice a)
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) parcel
        { start := «end» }
    capped.ext.verify s groups.deal.CONTEXT s3 s4
  else ok false

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Receiver}::open]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Receiver.open
  (self : groups.deal.Receiver) (parcel : Slice Std.U8)
  (host_key : Array Std.U8 32#usize) :
  Result (core.result.Result groups.deal.Taken Abort)
  := do
  let i ← groups.record.Record.len self.d.class
  let «at» ← capped.ext.KEM + i
  let len ← groups.store.size self.d.class
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) parcel { start := capped.ext.KEM, «end» := «at» }
  let r ← groups.record.Record.read self.d s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a := self.dz
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) parcel
        { «end» := capped.ext.KEM }
    let shared ← capped.ext.decaps a s1
    let s2 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) parcel
        { «end» := capped.ext.KEM }
    let opened ← groups.deal.pad self.d.did self.i s2 shared len
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut opened)
    let i1 ← «at» + len
    let s4 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) parcel { start := «at», «end» := i1 }
    let s5 ← capped.wipe.xor s3 s4
    let s6 ← groups.record.Record.source val
    let v := deref_mut_back s5
    let s7 := alloc.vec.Vec.deref v
    let r1 ← groups.store.read val self.i s7
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← groups.store.draws s6 self.i val1
      if b
      then
        let i2 := alloc.vec.Vec.len val.bytes
        let i3 ← i2 + len
        let i4 ← i3 + groups.store.SEAL
        let v1 := alloc.vec.Vec.with_capacity Std.U8 i4
        let string ←
          capped.wipe.Wiped.new (alloc.vec.Vec.Insts.ZeroizeZeroize
            (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v1
        let s8 := alloc.vec.Vec.deref val.bytes
        let v2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 string s8
        let s9 := alloc.vec.Vec.deref v
        let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v2 s9
        let v4 ← groups.store.seal host_key groups.deal.DEALT v3
        let a1 ← groups.record.Record.name val
        let i5 ← lift (UScalar.cast .U16 self.i)
        ok (core.result.Result.Ok { kid := a1, i := i5, string := v4 })
      else ok (core.result.Result.Err Abort.Nobody)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        groups.deal.Taken (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.deal.Taken (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Receiver}::take]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Receiver.take
  (self : groups.deal.Receiver) (parcel : Slice Std.U8)
  (host_key : Array Std.U8 32#usize) :
  Result (core.result.Result groups.deal.Taken groups.deal.NotTaken)
  := do
  let a := Array.repeat 32#usize 0#u8
  let s ← lift (Array.to_slice host_key)
  let s1 ← lift (Array.to_slice a)
  let b ← capped.wipe.same s s1
  if b
  then
    ok (core.result.Result.Err (groups.deal.NotTaken.Stays self Abort.Refused))
  else
    let b1 ← groups.deal.Receiver.signed_by_dealer self parcel
    if b1
    then
      let r ← groups.deal.Receiver.open self parcel host_key
      match r with
      | core.result.Result.Ok x => ok (core.result.Result.Ok x)
      | core.result.Result.Err e =>
        ok (core.result.Result.Err (groups.deal.NotTaken.Ended e))
    else
      ok (core.result.Result.Err (groups.deal.NotTaken.Stays self
        Abort.Nobody))

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::NotTaken}::why]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.NotTaken.why (self : groups.deal.NotTaken) : Result Abort := do
  match self with
  | groups.deal.NotTaken.Stays _ e => ok e
  | groups.deal.NotTaken.Ended e => ok e

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Taken}::kid]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Taken.impl.kid
  (self : groups.deal.Taken) : Result (Array Std.U8 64#usize) := do
  ok self.kid

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Taken}::party]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Taken.party (self : groups.deal.Taken) : Result Std.U16 := do
  ok self.i

/-- [rime_earned::groups::deal::{rime_earned::groups::deal::Taken}::string]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.Taken.impl.string
  (self : groups.deal.Taken) : Result (Slice Std.U8) := do
  let v := self.string
  ok (alloc.vec.Vec.deref v)

/-- [rime_earned::groups::deal::named]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.named
  (d : groups.describe.Description) (kid : Array Std.U8 64#usize)
  (bytes : Slice Std.U8) :
  Result (core.result.Result groups.record.Record Abort)
  := do
  let r ← groups.record.Record.read d bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← groups.record.Record.name val
    let b ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a kid
    if b
    then ok (core.result.Result.Ok val)
    else ok (core.result.Result.Err Abort.Refused)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      groups.record.Record (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::deal::load]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.load
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize) (i : Std.U16)
  (string : Slice Std.U8) (host_key : Array Std.U8 32#usize) :
  Result (core.result.Result signer.Signer Abort)
  := do
  let r ← groups.deal.for_deal description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let «at» ← groups.record.Record.len val.class
    let i1 := Slice.len string
    let i2 ← groups.store.size val.class
    let i3 ← «at» + i2
    let i4 ← i3 + groups.store.SEAL
    if i1 != i4
    then ok (core.result.Result.Err Abort.Malformed)
    else
      let r1 ← groups.store.unseal host_key groups.deal.DEALT string
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) string
            { «end» := «at» }
        ct.open_slice core.marker.CopyU8 s
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) string
            { «end» := «at» }
        let r2 ← groups.deal.named val kid s1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let i5 ← lift (core.convert.num.FromUsizeU16.from i)
          let s2 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) string
              { start := «at», «end» := val1 }
          groups.store.load val2 kid i5 s2
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            signer.Signer (core.convert.FromSame Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          signer.Signer (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      signer.Signer (core.convert.FromSame Abort) residual

/-- [rime_earned::groups::deal::group]:
    Source: 'rime-earned/src/groups/deal.rs' -/
def _root_.rime_earned.groups.deal.group
  (description : Slice Std.U8) (kid : Array Std.U8 64#usize)
  (record : Slice Std.U8) :
  Result (core.result.Result group.Group Abort)
  := do
  let r ← groups.deal.for_deal description
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← groups.deal.named val kid record
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      groups.record.Record.group val1 kid
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        group.Group (core.convert.FromSame Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      group.Group (core.convert.FromSame Abort) residual

end rime_earned
