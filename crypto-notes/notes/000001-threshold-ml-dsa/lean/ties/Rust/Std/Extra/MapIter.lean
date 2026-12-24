import Rust.Std.Models
/-! # The iterators of BTreeMap

Each is the list of the items that it has not yet given. An iterator over mutable values takes each new value back to
the front of the list that is left when the loop has ended. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
namespace alloc.collections.btree.map
structure Keys (K V : Type) where
  items : List K
structure Values (K V : Type) where
  items : List V
structure IntoIter (K V A : Type) where
  items : List (K × V)
structure IntoKeys (K V A : Type) where
  items : List K
structure IntoValues (K V A : Type) where
  items : List V
structure IterMut (K V : Type) where
  items : List (K × V)
structure ValuesMut (K V : Type) where
  items : List (K × V)
variable {K V A : Type}
def BTreeMap.keys (_ : core.clone.Clone A) (m : BTreeMap K V A) : Result (Keys K V) := ok ⟨m.items.map (·.1)⟩
def BTreeMap.values (_ : core.clone.Clone A) (m : BTreeMap K V A) : Result (Values K V) := ok ⟨m.items.map (·.2)⟩
def BTreeMap.into_keys (_ : core.clone.Clone A) (m : BTreeMap K V A) : Result (IntoKeys K V A) := ok ⟨m.items.map (·.1)⟩
def BTreeMap.into_values (_ : core.clone.Clone A) (m : BTreeMap K V A) : Result (IntoValues K V A) :=
  ok ⟨m.items.map (·.2)⟩
def BTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter.into_iter (_ : core.clone.Clone A) (m : BTreeMap K V A) :
    Result (IntoIter K V A) := ok ⟨m.items⟩
def BTreeMap.iter_mut (_ : core.clone.Clone A) (m : BTreeMap K V A) :
    Result (IterMut K V × (IterMut K V → BTreeMap K V A)) := ok (⟨m.items⟩, fun it => ⟨it.items⟩)
def BTreeMap.values_mut (_ : core.clone.Clone A) (m : BTreeMap K V A) :
    Result (ValuesMut K V × (ValuesMut K V → BTreeMap K V A)) := ok (⟨m.items⟩, fun it => ⟨it.items⟩)
def Keys.Insts.CoreIterTraitsIteratorIteratorSharedAK.next (it : Keys K V) :
    Result (Option K × Keys K V) := ok (it.items.head?, ⟨it.items.tail⟩)
def Keys.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedK.next_back (it : Keys K V) :
    Result (Option K × Keys K V) := ok (it.items.getLast?, ⟨it.items.dropLast⟩)
def Values.Insts.CoreIterTraitsIteratorIteratorSharedAV.next (it : Values K V) :
    Result (Option V × Values K V) := ok (it.items.head?, ⟨it.items.tail⟩)
def Values.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedV.next_back (it : Values K V) :
    Result (Option V × Values K V) := ok (it.items.getLast?, ⟨it.items.dropLast⟩)
def Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back (it : Iter K V) :
    Result (Option (K × V) × Iter K V) := ok (it.items.getLast?, ⟨it.items.dropLast⟩)
def IntoIter.Insts.CoreIterTraitsIteratorIteratorPair.next (_ : core.clone.Clone A) (it : IntoIter K V A) :
    Result (Option (K × V) × IntoIter K V A) := ok (it.items.head?, ⟨it.items.tail⟩)
def IntoKeys.Insts.CoreIterTraitsIteratorIterator.next (_ : core.clone.Clone A) (it : IntoKeys K V A) :
    Result (Option K × IntoKeys K V A) := ok (it.items.head?, ⟨it.items.tail⟩)
def IntoValues.Insts.CoreIterTraitsIteratorIterator.next (_ : core.clone.Clone A) (it : IntoValues K V A) :
    Result (Option V × IntoValues K V A) := ok (it.items.head?, ⟨it.items.tail⟩)
def IterMut.Insts.CoreIterTraitsIteratorIteratorPairSharedAKMutAV.next :
    IterMut K V → Result (Option (K × V) × IterMut K V × (IterMut K V → Option (K × V) → IterMut K V))
  | ⟨[]⟩ => ok (none, ⟨[]⟩, fun it _ => it)
  | ⟨x :: rest⟩ => ok (some x, ⟨rest⟩, fun it y => ⟨(x.1, (y.getD x).2) :: it.items⟩)
def ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next :
    ValuesMut K V → Result (Option V × ValuesMut K V × (ValuesMut K V → Option V → ValuesMut K V))
  | ⟨[]⟩ => ok (none, ⟨[]⟩, fun it _ => it)
  | ⟨x :: rest⟩ => ok (some x.2, ⟨rest⟩, fun it y => ⟨(x.1, y.getD x.2) :: it.items⟩)
end alloc.collections.btree.map
def SharedABTreeMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter {K V A : Type}
    (_ : core.clone.Clone A) (m : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.Iter K V) := ok ⟨m.items⟩
