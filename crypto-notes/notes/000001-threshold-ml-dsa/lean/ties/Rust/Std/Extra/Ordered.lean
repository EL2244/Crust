import Rust.Std.Extra.SortUnstable
/-! # Commonware's ordered::Set and ordered::Map

A set is a vector whose items rise, and a map is a set of keys with a vector of as many values. The types here do not
hold the order or the lengths, so a theorem carries them. Rust searches by halves, which on rising items finds the
place that a search from the front finds. The models hold for types on which cmp,
partial_cmp and all six operators agree and the order is total. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
inductive commonware_utils.ordered.Error where
  | DuplicateKey : commonware_utils.ordered.Error
  | DuplicateValue : commonware_utils.ordered.Error
namespace commonware_utils.ordered
structure Set (T : Type) where
  items : alloc.vec.Vec T
structure Map (K V : Type) where
  names : Set K
  cells : alloc.vec.Vec V
variable {T K V : Type}
/-- The place of the first item that equals x, counted from i. -/
def placeOf (o : core.cmp.Ord T) (x : T) : List T → Nat → Result (Option Usize)
  | [], _ => ok none
  | y :: l, i => do
    let c ← o.cmp y x
    if c = .eq then ok (some ⟨BitVec.ofNat _ i⟩) else placeOf o x l (i + 1)
/-- Whether two neighbours are equal. -/
def repeats (eq : T → T → Result Bool) : List T → Result Bool
  | x :: y :: l => do let b ← eq y x; if b then ok true else repeats eq (y :: l)
  | _ => ok false
def Set.Insts.CoreDefaultDefault.default (T : Type) : Result (Set T) := ok ⟨alloc.vec.Vec.new T⟩
def Set.len (s : Set T) : Result Usize := ok s.items.len
def Set.is_empty (s : Set T) : Result Bool := ok s.items.val.isEmpty
def Set.get (s : Set T) (i : Usize) : Result (Option T) := ok s.items.val[i.val]?
def Set.position (o : core.cmp.Ord T) (s : Set T) (x : T) : Result (Option Usize) := placeOf o x s.items.val 0
def Set.iter (s : Set T) : Result (core.slice.iter.Iter T) := ok ⟨s.items.slice, 0⟩
def Set.Insts.CoreConvertAsRefSlice.as_ref (s : Set T) : Result (Slice T) := ok s.items.slice
/-- set[i], which panics past the end. -/
def Set.Insts.CoreOpsIndexIndexUsizeT.index (s : Set T) (i : Usize) : Result T := s.items.index_usize i
def Set.Insts.CoreCloneClone.clone (inst : core.clone.Clone T) (s : Set T) : Result (Set T) := do
  let v ← alloc.vec.CloneVec.clone inst s.items
  ok ⟨v⟩
def Set.Insts.CoreCmpPartialEqSet.eq (inst : core.cmp.PartialEq T T) (s t : Set T) : Result Bool :=
  if s.items.val.length = t.items.val.length then core.cmp.listEq inst s.items.val t.items.val else ok false
def Set.Insts.CoreCmpEq.assert_fields_are_eq (_ : core.cmp.Eq T) (_ : Set T) : Result Unit := ok ()
/-- The items in order, or an error if two are equal. -/
def Set.Insts.CoreConvertTryFromVecError.try_from (o : core.cmp.Ord T) (v : alloc.vec.Vec T) :
    Result (core.result.Result (Set T) Error) := do
  let m ← core.slice.sorted o v.val
  let twice ← repeats o.eqInst.partialEqInst.eq m.val
  ok (if twice then .Err .DuplicateKey else .Ok ⟨.from m.val (by rw [m.property]; exact v.property)⟩)
def Map.Insts.CoreDefaultDefault.default (K V : Type) : Result (Map K V) :=
  ok ⟨⟨alloc.vec.Vec.new K⟩, alloc.vec.Vec.new V⟩
def Map.from_parts (keys : Set K) (values : alloc.vec.Vec V) : Result (Option (Map K V)) :=
  ok (if keys.items.val.length = values.val.length then some ⟨keys, values⟩ else none)
def Map.len (m : Map K V) : Result Usize := m.names.len
def Map.is_empty (m : Map K V) : Result Bool := m.names.is_empty
def Map.get (m : Map K V) (i : Usize) : Result (Option K) := m.names.get i
def Map.position (o : core.cmp.Ord K) (m : Map K V) (k : K) : Result (Option Usize) := m.names.position o k
def Map.keys (m : Map K V) : Result (Set K) := ok m.names
def Map.into_keys (m : Map K V) : Result (Set K) := ok m.names
def Map.Insts.CoreOpsDerefDerefSet.deref (m : Map K V) : Result (Set K) := ok m.names
def Map.Insts.CoreConvertAsRefSlice.as_ref (m : Map K V) : Result (Slice K) := ok m.names.items.slice
def Map.iter (m : Map K V) : Result (core.slice.iter.Iter K) := m.names.iter
def Map.value (m : Map K V) (i : Usize) : Result (Option V) := ok m.cells.val[i.val]?
def Map.get_value (o : core.cmp.Ord K) (m : Map K V) (k : K) : Result (Option V) := do
  let i ← m.names.position o k
  ok (i.bind fun i => m.cells.val[i.val]?)
/-- get_value_mut: the value, and how a new value goes back to its place. -/
def Map.get_value_mut (o : core.cmp.Ord K) (m : Map K V) (k : K) : Result (Option V × (Option V → Map K V)) := do
  let i ← m.names.position o k
  ok (i.bind fun i => m.cells.val[i.val]?, fun y => match i, y with
    | some i, some y => ⟨m.names, m.cells.set i y⟩
    | _, _ => m)
def Map.values (m : Map K V) : Result (Slice V) := ok m.cells.slice
def Map.values_mut (m : Map K V) : Result (Slice V × (Slice V → Map K V)) := ok (m.cells.slice, fun s => ⟨m.names, ⟨s⟩⟩)
/-- The values of f on each pair, in order. -/
def mapped {U F : Type} (inst : core.ops.function.FnMut F T U) : (l : List T) → F → Result {m : List U // m.length = l.length}
  | [], _ => ok ⟨[], rfl⟩
  | x :: l, f => do
    let (y, f) ← inst.call_mut f x
    let m ← mapped inst l f
    ok ⟨y :: m.val, by simp [m.property]⟩
def Map.map_values {U F : Type} (c : core.clone.Clone K) (inst : core.ops.function.FnMut F (K × V) U) (m : Map K V)
    (f : F) : Result (Map K U) := do
  let l ← mapped inst (m.names.items.val.zip m.cells.val) f
  let keys ← Set.Insts.CoreCloneClone.clone c m.names
  ok ⟨keys, .from l.val (by rw [l.property, List.length_zip]; exact (Nat.min_le_right ..).trans m.cells.property)⟩
def Map.Insts.CoreCloneClone.clone (k : core.clone.Clone K) (v : core.clone.Clone V) (m : Map K V) :
    Result (Map K V) := do
  let keys ← Set.Insts.CoreCloneClone.clone k m.names
  let values ← alloc.vec.CloneVec.clone v m.cells
  ok ⟨keys, values⟩
def Map.Insts.CoreCmpPartialEqMap.eq (k : core.cmp.PartialEq K K) (v : core.cmp.PartialEq V V) (m n : Map K V) :
    Result Bool := do
  let same ← Set.Insts.CoreCmpPartialEqSet.eq k m.names n.names
  if same ∧ m.cells.val.length = n.cells.val.length then core.cmp.listEq v m.cells.val n.cells.val else ok false
def Map.Insts.CoreCmpEq.assert_fields_are_eq (_ : core.cmp.Eq K) (_ : core.cmp.Eq V) (_ : Map K V) : Result Unit := ok ()
/-- The pairs in the order of their keys, or an error if two keys are equal. -/
def Map.Insts.CoreConvertTryFromVecPairError.try_from (o : core.cmp.Ord K) (v : alloc.vec.Vec (K × V)) :
    Result (core.result.Result (Map K V) Error) := do
  let same : core.cmp.PartialEq (K × V) (K × V) := { eq := fun x y => o.eqInst.partialEqInst.eq x.1 y.1 }
  let m ← core.slice.sorted
    { eqInst := { partialEqInst := same }, cmp := fun x y => o.cmp x.1 y.1
      partialOrdInst := { partialEqInst := same, partial_cmp := fun x y => o.partialOrdInst.partial_cmp x.1 y.1 } } v.val
  let twice ← repeats same.eq m.val
  ok (if twice then .Err .DuplicateKey
    else .Ok ⟨⟨.from (m.val.map (·.1)) (by rw [List.length_map, m.property]; exact v.property)⟩,
      .from (m.val.map (·.2)) (by rw [List.length_map, m.property]; exact v.property)⟩)
def Set.Insts.CoreFmtDebug.fmt (_ : core.fmt.Debug T) (_ : Set T) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
def Map.Insts.CoreFmtDebug.fmt (_ : core.fmt.Debug K) (_ : core.fmt.Debug V) (_ : Map K V) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
end commonware_utils.ordered
def alloc.vec.Vec.Insts.CoreConvertFromSet.from {T : Type} (s : commonware_utils.ordered.Set T) :
    Result (alloc.vec.Vec T) := ok s.items
