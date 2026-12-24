import Rust.Std.Extra.IterMore
import Rust.Std.Extra.MapIter
import Rust.Std.Extra.VecDeque
/-! # Methods of Iterator that the iterators of maps, sets, queues and vectors override

max and min of an ordered collection are its last and first item. fold and count run through next. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.max {K V : Type}
    (_ : core.cmp.Ord (K × V)) (it : alloc.collections.btree.map.Iter K V) : Result (Option (K × V)) := ok it.items.getLast?
def alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.min {K V : Type}
    (_ : core.cmp.Ord (K × V)) (it : alloc.collections.btree.map.Iter K V) : Result (Option (K × V)) := ok it.items.head?
def alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.max {K V : Type}
    (_ : core.cmp.Ord K) (it : alloc.collections.btree.map.Keys K V) : Result (Option K) := ok it.items.getLast?
def alloc.collections.btree.map.Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.min {K V : Type}
    (_ : core.cmp.Ord K) (it : alloc.collections.btree.map.Keys K V) : Result (Option K) := ok it.items.head?
def alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.max {T : Type}
    (_ : core.cmp.Ord T) (it : alloc.collections.btree.set.Iter T) : Result (Option T) := ok it.items.getLast?
def alloc.collections.btree.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.min {T : Type}
    (_ : core.cmp.Ord T) (it : alloc.collections.btree.set.Iter T) : Result (Option T) := ok it.items.head?
def alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold {T B F : Type}
    (inst : core.ops.function.FnMut F (B × T) B) : alloc.collections.vec_deque.iter.Iter T → B → F → Result B :=
  core.iter.traits.iterator.Iterator.fold.default
    { next := alloc.collections.vec_deque.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next } inst
def alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold {T A B F : Type}
    (inst : core.ops.function.FnMut F (B × T) B) : alloc.collections.vec_deque.into_iter.IntoIter T A → B → F → Result B :=
  core.iter.traits.iterator.Iterator.fold.default
    { next := alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next } inst
def alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count {T A : Type} :
    alloc.collections.vec_deque.into_iter.IntoIter T A → Result Usize :=
  core.iter.traits.iterator.Iterator.count.default
    { next := alloc.collections.vec_deque.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next }
def alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.fold {T : Type} {B F : Type}
    (inst : core.ops.function.FnMut F (B × T) B) : alloc.vec.into_iter.IntoIter T → B → F → Result B :=
  core.iter.traits.iterator.Iterator.fold.default (core.iter.traits.iterator.IteratorVecIntoIter T) inst
def alloc.vec.into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.count {T : Type} :
    alloc.vec.into_iter.IntoIter T → Result Usize :=
  core.iter.traits.iterator.Iterator.count.default (core.iter.traits.iterator.IteratorVecIntoIter T)
