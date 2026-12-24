import Rust.Std.Extra.BTreeSet
/-! # VecDeque and its iterators

A queue is the list of its items, from the front to the back. The model of == holds for types on which == and != agree. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
namespace alloc.collections.vec_deque
structure VecDeque (T A : Type) where
  items : List T
structure iter.Iter (T : Type) where
  items : List T
structure iter_mut.IterMut (T : Type) where
  items : List T
structure into_iter.IntoIter (T A : Type) where
  items : List T
variable {T A : Type}
def VecDequeTGlobal.new (T : Type) : Result (VecDeque T Global) := ok ⟨[]⟩
/-- As for Vec, the model takes the allocation to succeed. -/
def VecDequeTGlobal.with_capacity (T : Type) (_ : Usize) : Result (VecDeque T Global) := ok ⟨[]⟩
def VecDequeTGlobal.Insts.CoreDefaultDefault.default (T : Type) : Result (VecDeque T Global) := ok ⟨[]⟩
/-- The number of items, which in memory fits a usize. -/
def VecDeque.len (d : VecDeque T A) : Result Usize := ok ⟨BitVec.ofNat _ d.items.length⟩
def VecDeque.is_empty (d : VecDeque T A) : Result Bool := ok d.items.isEmpty
def VecDeque.clear (_ : VecDeque T A) : Result (VecDeque T A) := ok ⟨[]⟩
def VecDeque.truncate (d : VecDeque T A) (n : Usize) : Result (VecDeque T A) := ok ⟨d.items.take n.val⟩
def VecDeque.push_back (d : VecDeque T A) (x : T) : Result (VecDeque T A) := ok ⟨d.items ++ [x]⟩
def VecDeque.push_front (d : VecDeque T A) (x : T) : Result (VecDeque T A) := ok ⟨x :: d.items⟩
def VecDeque.pop_front (d : VecDeque T A) : Result (Option T × VecDeque T A) := ok (d.items.head?, ⟨d.items.tail⟩)
def VecDeque.pop_back (d : VecDeque T A) : Result (Option T × VecDeque T A) := ok (d.items.getLast?, ⟨d.items.dropLast⟩)
def VecDeque.front (d : VecDeque T A) : Result (Option T) := ok d.items.head?
def VecDeque.back (d : VecDeque T A) : Result (Option T) := ok d.items.getLast?
def VecDeque.get (d : VecDeque T A) (i : Usize) : Result (Option T) := ok d.items[i.val]?
/-- The item at place i, if there is one, and how a new item goes back to that place. -/
def VecDeque.lend (d : VecDeque T A) (i : Nat) : Option T × (Option T → VecDeque T A) :=
  (d.items[i]?, fun y => match y with | some y => ⟨d.items.set i y⟩ | none => d)
def VecDeque.get_mut (d : VecDeque T A) (i : Usize) : Result (Option T × (Option T → VecDeque T A)) := ok (d.lend i.val)
def VecDeque.front_mut (d : VecDeque T A) : Result (Option T × (Option T → VecDeque T A)) := ok (d.lend 0)
def VecDeque.back_mut (d : VecDeque T A) : Result (Option T × (Option T → VecDeque T A)) :=
  ok (d.lend (d.items.length - 1))
/-- queue[i], which panics past the end. -/
def VecDeque.Insts.CoreOpsIndexIndexUsizeT.index (d : VecDeque T A) (i : Usize) : Result T :=
  match d.items[i.val]? with
  | some x => ok x
  | none => fail Error.panic
def VecDeque.Insts.CoreOpsIndexIndexMutUsizeT.index_mut (d : VecDeque T A) (i : Usize) :
    Result (T × (T → VecDeque T A)) :=
  match d.items[i.val]? with
  | some x => ok (x, fun y => ⟨d.items.set i.val y⟩)
  | none => fail Error.panic
/-- insert panics past the end. -/
def VecDeque.insert (d : VecDeque T A) (i : Usize) (x : T) : Result (VecDeque T A) :=
  if i.val ≤ d.items.length then ok ⟨d.items.take i.val ++ x :: d.items.drop i.val⟩ else fail .panic
def VecDeque.remove (d : VecDeque T A) (i : Usize) : Result (Option T × VecDeque T A) :=
  ok (d.items[i.val]?, ⟨d.items.eraseIdx i.val⟩)
def VecDeque.retain {F : Type} (inst : core.ops.function.FnMut F T Bool) (d : VecDeque T A) (f : F) :
    Result (VecDeque T A) := do
  let m ← alloc.kept inst d.items f
  ok ⟨m.val⟩
/-- Whether an item equals x. -/
def holds (inst : core.cmp.PartialEq T T) (x : T) : List T → Result Bool
  | [] => ok false
  | y :: l => do let b ← inst.eq y x; if b then ok true else holds inst x l
def VecDeque.contains (inst : core.cmp.PartialEq T T) (d : VecDeque T A) (x : T) : Result Bool := holds inst x d.items
def VecDeque.Insts.CoreCloneClone.clone (inst : core.clone.Clone T) (_ : core.clone.Clone A) (d : VecDeque T A) :
    Result (VecDeque T A) := do
  let l ← alloc.collections.cloned inst d.items
  ok ⟨l⟩
def VecDeque.Insts.CoreCmpPartialEqVecDeque.eq (inst : core.cmp.PartialEq T T) (d e : VecDeque T A) : Result Bool :=
  if d.items.length = e.items.length then core.cmp.listEq inst d.items e.items else ok false
def VecDeque.Insts.CoreFmtDebug.fmt (_ : core.fmt.Debug T) (_ : VecDeque T A) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def VecDeque.iter (d : VecDeque T A) : Result (iter.Iter T) := ok ⟨d.items⟩
def VecDeque.iter_mut (d : VecDeque T A) : Result (iter_mut.IterMut T × (iter_mut.IterMut T → VecDeque T A)) :=
  ok (⟨d.items⟩, fun it => ⟨it.items⟩)
def VecDeque.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter (d : VecDeque T A) :
    Result (into_iter.IntoIter T A) := ok ⟨d.items⟩
def iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next (it : iter.Iter T) :
    Result (Option T × iter.Iter T) := ok (it.items.head?, ⟨it.items.tail⟩)
def into_iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (it : into_iter.IntoIter T A) :
    Result (Option T × into_iter.IntoIter T A) := ok (it.items.head?, ⟨it.items.tail⟩)
/-- Each new item goes back to the front of the list that is left when the loop has ended. -/
def iter_mut.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.next : iter_mut.IterMut T →
    Result (Option T × iter_mut.IterMut T × (iter_mut.IterMut T → Option T → iter_mut.IterMut T))
  | ⟨[]⟩ => ok (none, ⟨[]⟩, fun it _ => it)
  | ⟨x :: rest⟩ => ok (some x, ⟨rest⟩, fun it y => ⟨y.getD x :: it.items⟩)
end alloc.collections.vec_deque
def SharedAVecDeque.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter {T A : Type}
    (d : alloc.collections.vec_deque.VecDeque T A) : Result (alloc.collections.vec_deque.iter.Iter T) := ok ⟨d.items⟩
