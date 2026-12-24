import Rust.Std.Extra.MapEnds
import Rust.Std.Extra.Keep
/-! # BTreeSet and its iterators

A set is the list of its items. The type does not hold their order, so a theorem on a set carries that they rise.
The models hold for types on which cmp, partial_cmp and all six operators agree and the order is total. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- A copy of each item of a list. -/
def alloc.collections.cloned {T : Type} (inst : core.clone.Clone T) : List T → Result (List T)
  | [] => ok []
  | x :: l => do
    let y ← inst.clone x
    let m ← alloc.collections.cloned inst l
    ok (y :: m)
namespace alloc.collections.btree.set
structure BTreeSet (T A : Type) where
  items : List T
structure Iter (T : Type) where
  items : List T
structure IntoIter (T A : Type) where
  items : List T
structure Range (T : Type) where
  items : List T
variable {T A Q : Type}
/-- The items below a value, the item equal to it and those above it, where cmp compares the value with an item. -/
def split (cmp : T → Result Ordering) : List T → Result (List T × Option T × List T)
  | [] => ok ([], none, [])
  | x :: l => do
    let c ← cmp x
    match c with
    | .lt => ok ([], none, x :: l)
    | .eq => ok ([], some x, l)
    | .gt => do let (a, y, b) ← split cmp l; ok (x :: a, y, b)
/-- split at a borrowed form of the value. -/
def BTreeSet.at (bo : core.borrow.Borrow T Q) (o : core.cmp.Ord Q) (s : BTreeSet T A) (q : Q) :=
  split (fun x => do let x ← bo.borrow x; o.cmp q x) s.items
def BTreeSetTGlobal.new (T : Type) : Result (BTreeSet T Global) := ok ⟨[]⟩
def BTreeSetTGlobal.Insts.CoreDefaultDefault.default (T : Type) : Result (BTreeSet T Global) := ok ⟨[]⟩
/-- The number of items, which in memory fits a usize. -/
def BTreeSet.len (_ : core.clone.Clone A) (s : BTreeSet T A) : Result Usize := ok ⟨BitVec.ofNat _ s.items.length⟩
def BTreeSet.is_empty (_ : core.clone.Clone A) (s : BTreeSet T A) : Result Bool := ok s.items.isEmpty
def BTreeSet.clear (_ _ : core.clone.Clone A) (_ : BTreeSet T A) : Result (BTreeSet T A) := ok ⟨[]⟩
def BTreeSet.contains (_ : core.clone.Clone A) (bo : core.borrow.Borrow T Q) (_ : core.cmp.Ord T) (o : core.cmp.Ord Q)
    (s : BTreeSet T A) (q : Q) : Result Bool := do let (_, y, _) ← s.at bo o q; ok y.isSome
def BTreeSet.get (_ : core.clone.Clone A) (bo : core.borrow.Borrow T Q) (_ : core.cmp.Ord T) (o : core.cmp.Ord Q)
    (s : BTreeSet T A) (q : Q) : Result (Option T) := do let (_, y, _) ← s.at bo o q; ok y
/-- insert: whether the value is new. An equal item that the set holds stays. -/
def BTreeSet.insert (_ : core.clone.Clone A) (o : core.cmp.Ord T) (s : BTreeSet T A) (x : T) :
    Result (Bool × BTreeSet T A) := do
  let (a, y, b) ← split (o.cmp x) s.items
  ok (y.isNone, ⟨a ++ y.getD x :: b⟩)
def BTreeSet.remove (_ : core.clone.Clone A) (bo : core.borrow.Borrow T Q) (_ : core.cmp.Ord T) (o : core.cmp.Ord Q)
    (s : BTreeSet T A) (q : Q) : Result (Bool × BTreeSet T A) := do
  let (a, y, b) ← s.at bo o q
  ok (y.isSome, ⟨a ++ b⟩)
def BTreeSet.first (_ : core.clone.Clone A) (_ : core.cmp.Ord T) (s : BTreeSet T A) : Result (Option T) :=
  ok s.items.head?
def BTreeSet.last (_ : core.clone.Clone A) (_ : core.cmp.Ord T) (s : BTreeSet T A) : Result (Option T) :=
  ok s.items.getLast?
def BTreeSet.pop_first (_ : core.clone.Clone A) (_ : core.cmp.Ord T) (s : BTreeSet T A) :
    Result (Option T × BTreeSet T A) := ok (s.items.head?, ⟨s.items.tail⟩)
def BTreeSet.pop_last (_ : core.clone.Clone A) (_ : core.cmp.Ord T) (s : BTreeSet T A) :
    Result (Option T × BTreeSet T A) := ok (s.items.getLast?, ⟨s.items.dropLast⟩)
def BTreeSet.retain {F : Type} (_ : core.clone.Clone A) (_ : core.cmp.Ord T) (inst : core.ops.function.FnMut F T Bool)
    (s : BTreeSet T A) (f : F) : Result (BTreeSet T A) := do
  let m ← alloc.kept inst s.items f
  ok ⟨m.val⟩
/-- Whether the list holds each of these items. -/
def holdsAll (o : core.cmp.Ord T) (l : List T) : List T → Result Bool
  | [] => ok true
  | x :: rest => do
    let (_, y, _) ← split (o.cmp x) l
    if y.isSome then holdsAll o l rest else ok false
def BTreeSet.is_subset (_ : core.clone.Clone A) (o : core.cmp.Ord T) (s t : BTreeSet T A) : Result Bool :=
  holdsAll o t.items s.items
/-- split_off: the items from the value on, and those below it, which stay. -/
def BTreeSet.split_off (_ : core.clone.Clone A) (o : core.cmp.Ord Q) (bo : core.borrow.Borrow T Q) (_ : core.cmp.Ord T)
    (_ : core.clone.Clone A) (s : BTreeSet T A) (q : Q) : Result (BTreeSet T A × BTreeSet T A) := do
  let (a, y, b) ← s.at bo o q
  ok (⟨y.toList ++ b⟩, ⟨a⟩)
/-- Each item of the second list goes to its place in the first. An equal item that the first holds stays. -/
def joined (o : core.cmp.Ord T) : List T → List T → Result (List T)
  | l, [] => ok l
  | l, x :: rest => do
    let (a, y, b) ← split (o.cmp x) l
    joined o (a ++ y.getD x :: b) rest
/-- append moves all items of the second set into the first. -/
def BTreeSet.append (_ : core.clone.Clone A) (o : core.cmp.Ord T) (_ : core.clone.Clone A) (s t : BTreeSet T A) :
    Result (BTreeSet T A × BTreeSet T A) := do
  let l ← joined o s.items t.items
  ok (⟨l⟩, ⟨[]⟩)
def BTreeSet.range {K R : Type} (_ : core.clone.Clone A) (o : core.cmp.Ord K) (bo : core.borrow.Borrow T K)
    (_ : core.cmp.Ord T) (inst : core.ops.range.RangeBounds R K) (s : BTreeSet T A) (r : R) : Result (Range T) := do
  let l ← alloc.collections.within o bo.borrow inst s.items r
  ok ⟨l⟩
def BTreeSet.Insts.CoreCloneClone.clone (inst : core.clone.Clone T) (_ : core.clone.Clone A) (s : BTreeSet T A) :
    Result (BTreeSet T A) := do
  let l ← alloc.collections.cloned inst s.items
  ok ⟨l⟩
def BTreeSet.Insts.CoreCmpPartialEqBTreeSet.eq (inst : core.cmp.PartialEq T T) (_ : core.clone.Clone A)
    (s t : BTreeSet T A) : Result Bool :=
  if s.items.length = t.items.length then core.cmp.listEq inst s.items t.items else ok false
def BTreeSet.Insts.CoreFmtDebug.fmt (_ : core.fmt.Debug T) (_ : core.clone.Clone A) (_ : BTreeSet T A)
    (f : core.fmt.Formatter) : Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def BTreeSet.iter (_ : core.clone.Clone A) (s : BTreeSet T A) : Result (Iter T) := ok ⟨s.items⟩
def BTreeSet.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter (_ : core.clone.Clone A) (s : BTreeSet T A) :
    Result (IntoIter T A) := ok ⟨s.items⟩
def Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.next (it : Iter T) :
    Result (Option T × Iter T) := ok (it.items.head?, ⟨it.items.tail⟩)
def Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back (it : Iter T) :
    Result (Option T × Iter T) := ok (it.items.getLast?, ⟨it.items.dropLast⟩)
def IntoIter.Insts.CoreIterTraitsIteratorIterator.next (_ : core.clone.Clone A) (it : IntoIter T A) :
    Result (Option T × IntoIter T A) := ok (it.items.head?, ⟨it.items.tail⟩)
def Range.Insts.CoreIterTraitsIteratorIteratorSharedAT.next (it : Range T) :
    Result (Option T × Range T) := ok (it.items.head?, ⟨it.items.tail⟩)
def Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back (it : Range T) :
    Result (Option T × Range T) := ok (it.items.getLast?, ⟨it.items.dropLast⟩)
end alloc.collections.btree.set
def SharedABTreeSet.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter {T A : Type} (_ : core.clone.Clone A)
    (s : alloc.collections.btree.set.BTreeSet T A) : Result (alloc.collections.btree.set.Iter T) := ok ⟨s.items⟩
