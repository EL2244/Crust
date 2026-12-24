import Rust.Std.Extra.VecDeque
import Rust.Std.Extra.Bytes
/-! # extend, collect into a set, and drain

The models on sets hold for types on which cmp, partial_cmp and all six operators agree and the order is total. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- All items that an iterator gives, behind acc. -/
def core.iter.gathered {I T : Type} (it : core.iter.traits.iterator.Iterator I T) (self : I) (acc : List T) :
    Result (List T) := do
  let (o, self) ← it.next self
  match o with
  | none => ok acc
  | some x => core.iter.gathered it self (acc ++ [x])
partial_fixpoint
/-- All items of a value that can be run through. -/
def core.iter.itemsOf {I T J : Type} (inst : core.iter.traits.collect.IntoIterator I T J) (x : I) : Result (List T) := do
  let it ← inst.into_iter x
  core.iter.gathered inst.iteratorInst it []
/-- Vec::extend fails where the length passes usize::MAX. Allocation succeeds. -/
def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend {T : Type} (_ : Type) {I J : Type}
    (inst : core.iter.traits.collect.IntoIterator I T J) (v : alloc.vec.Vec T) (x : I) : Result (alloc.vec.Vec T) := do
  let l ← core.iter.itemsOf inst x
  (if h : (v.val ++ l).length ≤ Usize.max then ok (.from _ h) else fail .panic : Result (alloc.vec.Vec T))
def alloc.collections.vec_deque.VecDeque.Insts.CoreIterTraitsCollectExtend.extend {T A I J : Type}
    (inst : core.iter.traits.collect.IntoIterator I T J) (d : alloc.collections.vec_deque.VecDeque T A) (x : I) :
    Result (alloc.collections.vec_deque.VecDeque T A) := do
  let l ← core.iter.itemsOf inst x
  ok ⟨d.items ++ l⟩
/-- The set after an insert of each item in turn. -/
def alloc.collections.btree.set.inserted {T A : Type} (c : core.clone.Clone A) (o : core.cmp.Ord T) :
    alloc.collections.btree.set.BTreeSet T A → List T → Result (alloc.collections.btree.set.BTreeSet T A)
  | t, [] => ok t
  | s, x :: l => do
    let (_, s) ← alloc.collections.btree.set.BTreeSet.insert c o s x
    alloc.collections.btree.set.inserted c o s l
def alloc.collections.btree.set.BTreeSet.Insts.CoreIterTraitsCollectExtend.extend {T A I J : Type} (o : core.cmp.Ord T)
    (c : core.clone.Clone A) (inst : core.iter.traits.collect.IntoIterator I T J)
    (s : alloc.collections.btree.set.BTreeSet T A) (x : I) : Result (alloc.collections.btree.set.BTreeSet T A) := do
  let l ← core.iter.itemsOf inst x
  alloc.collections.btree.set.inserted c o s l
/-- The list after each item has gone to its place, where it takes the place of an equal item. -/
def alloc.collections.btree.set.replaced {T : Type} (o : core.cmp.Ord T) : List T → List T → Result (List T)
  | s, [] => ok s
  | s, x :: l => do
    let (a, _, b) ← alloc.collections.btree.set.split (o.cmp x) s
    alloc.collections.btree.set.replaced o (a ++ x :: b) l
/-- collect into a set keeps the last of equal items. -/
def alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreIterTraitsCollectFromIterator.from_iter {T I J : Type}
    (o : core.cmp.Ord T) (inst : core.iter.traits.collect.IntoIterator I T J) (x : I) :
    Result (alloc.collections.btree.set.BTreeSet T Global) := do
  let l ← core.iter.itemsOf inst x
  let m ← alloc.collections.btree.set.replaced o [] l
  ok ⟨m⟩
/-- The items of a range, and the others. It panics if the range runs backwards or passes the end. -/
def alloc.drained {T R : Type} (inst : core.ops.range.RangeBounds R Usize) (l : List T) (r : R) :
    Result (List T × {m : List T // m.length ≤ l.length}) := do
  let i ← inst.start_bound r
  let j ← inst.end_bound r
  let a := bytes.bytes.Bytes.first i
  let b := bytes.bytes.Bytes.past l.length j
  (if h : a ≤ b ∧ b ≤ l.length then ok ((l.take b).drop a, ⟨l.take a ++ l.drop b, by simp; omega⟩) else fail .panic :
    Result (List T × {m : List T // m.length ≤ l.length}))
/-- vec::Drain: the items that are left. The vector has lost the whole range, however many of them are read (a
drain that is forgotten has no model). -/
structure alloc.vec.drain.Drain (T A : Type) where
  items : List T
def alloc.vec.Vec.drain {T : Type} (A : Type) {R : Type} (inst : core.ops.range.RangeBounds R Usize) (v : alloc.vec.Vec T)
    (r : R) : Result (alloc.vec.drain.Drain T A × alloc.vec.Vec T) := do
  let (l, m) ← alloc.drained inst v.val r
  ok (⟨l⟩, .from m.val (m.property.trans v.property))
def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next {T A : Type} (it : alloc.vec.drain.Drain T A) :
    Result (Option T × alloc.vec.drain.Drain T A) := ok (it.items.head?, ⟨it.items.tail⟩)
/-- vec_deque::Drain, the same for a queue. -/
structure alloc.collections.vec_deque.drain.Drain (T A : Type) where
  items : List T
def alloc.collections.vec_deque.VecDeque.drain {T A R : Type} (inst : core.ops.range.RangeBounds R Usize)
    (d : alloc.collections.vec_deque.VecDeque T A) (r : R) :
    Result (alloc.collections.vec_deque.drain.Drain T A × alloc.collections.vec_deque.VecDeque T A) := do
  let (l, m) ← alloc.drained inst d.items r
  ok (⟨l⟩, ⟨m.val⟩)
def alloc.collections.vec_deque.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next {T A : Type}
    (it : alloc.collections.vec_deque.drain.Drain T A) :
    Result (Option T × alloc.collections.vec_deque.drain.Drain T A) := ok (it.items.head?, ⟨it.items.tail⟩)
