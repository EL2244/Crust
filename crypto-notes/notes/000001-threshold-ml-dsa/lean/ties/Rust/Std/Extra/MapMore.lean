import Rust.Std.Models
/-! # len, Clone, == and Debug of BTreeMap -/
open Aeneas Aeneas.Std Result
/-- BTreeMap::len: the number of entries. A map in memory has fewer than 2^64. -/
def alloc.collections.btree.map.BTreeMap.len {K V A : Type} (_ : core.clone.Clone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) : Result Usize := ok ⟨BitVec.ofNat _ m.items.length⟩
/-- A copy of each key and value of a list of entries. -/
def alloc.collections.btree.map.cloneItems {K V : Type} (k : core.clone.Clone K) (v : core.clone.Clone V) :
    List (K × V) → Result (List (K × V))
  | [] => ok []
  | (x, y) :: rest => do
    let x ← k.clone x
    let y ← v.clone y
    let rest ← alloc.collections.btree.map.cloneItems k v rest
    ok ((x, y) :: rest)
/-- BTreeMap's clone copies each key and value. -/
def alloc.collections.btree.map.BTreeMap.Insts.CoreCloneClone.clone {K V A : Type} (k : core.clone.Clone K)
    (v : core.clone.Clone V) (_ : core.clone.Clone A) (m : alloc.collections.btree.map.BTreeMap K V A) :
    Result (alloc.collections.btree.map.BTreeMap K V A) := do
  let items ← alloc.collections.btree.map.cloneItems k v m.items
  ok ⟨items⟩
/-- == on maps compares the entries in order. -/
def alloc.collections.btree.map.BTreeMap.Insts.CoreCmpPartialEqBTreeMap.eq {K V A : Type} (k : core.cmp.PartialEq K K)
    (v : core.cmp.PartialEq V V) (_ : core.clone.Clone A) (a b : alloc.collections.btree.map.BTreeMap K V A) : Result Bool :=
  core.cmp.listEq ⟨Pair.Insts.CoreCmpPartialEqPair.eq k v, Pair.Insts.CoreCmpPartialEqPair.ne k v⟩ a.items b.items
/-- Debug on a map writes nothing that the code reads. -/
def alloc.collections.btree.map.BTreeMap.Insts.CoreFmtDebug.fmt {K V A : Type} (_ : core.fmt.Debug K) (_ : core.fmt.Debug V)
    (_ : core.clone.Clone A) (_ : alloc.collections.btree.map.BTreeMap K V A) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
