import Rust.Std.Models
import Rust.Std.Extra.Bounds
/-! # More of BTreeMap: its ends, its entries, ranges, splits and joins

The models hold for types on which cmp, partial_cmp and all six operators agree and the order is total. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
/-- The items from the first one on which p is false. -/
def alloc.collections.dropped {T : Type} (p : T → Result Bool) : List T → Result (List T)
  | [] => ok []
  | x :: l => do let b ← p x; if b then alloc.collections.dropped p l else ok (x :: l)
/-- The items before the first one on which p is false. -/
def alloc.collections.taken {T : Type} (p : T → Result Bool) : List T → Result (List T)
  | [] => ok []
  | x :: l => do let b ← p x; if b then do let m ← alloc.collections.taken p l; ok (x :: m) else ok []
/-- Whether a key lies before the start of a range, or at it if it is excluded. -/
def alloc.collections.before {T : Type} (o : core.cmp.Ord T) : core.ops.range.Bound T → T → Result Bool
  | .Included a, k => do let c ← o.cmp k a; ok (c = .lt)
  | .Excluded a, k => do let c ← o.cmp k a; ok (c ≠ .gt)
  | .Unbounded, _ => ok false
/-- Whether a key lies before the end of a range, or at it if it is included. -/
def alloc.collections.upTo {T : Type} (o : core.cmp.Ord T) : core.ops.range.Bound T → T → Result Bool
  | .Included b, k => do let c ← o.cmp k b; ok (c ≠ .gt)
  | .Excluded b, k => do let c ← o.cmp k b; ok (c = .lt)
  | .Unbounded, _ => ok true
/-- Whether a range runs backwards, or leaves out the same key at both ends. -/
def alloc.collections.backwards {T : Type} (o : core.cmp.Ord T) :
    core.ops.range.Bound T → core.ops.range.Bound T → Result Bool
  | .Excluded a, .Excluded b => do let c ← o.cmp a b; ok (c ≠ .lt)
  | .Included a, .Included b | .Included a, .Excluded b | .Excluded a, .Included b => do
    let c ← o.cmp a b; ok (c = .gt)
  | _, _ => ok false
/-- The items whose keys lie in a range. It panics on a range that runs backwards. Rust skips this test on some empty
collections, where the model fails and Rust does not. -/
def alloc.collections.within {I T R : Type} (o : core.cmp.Ord T) (key : I → Result T)
    (inst : core.ops.range.RangeBounds R T) (l : List I) (r : R) : Result (List I) := do
  let a ← inst.start_bound r
  let b ← inst.end_bound r
  let wrong ← alloc.collections.backwards o a b
  if wrong then fail .panic else
  let l ← alloc.collections.dropped (fun x => do let k ← key x; alloc.collections.before o a k) l
  alloc.collections.taken (fun x => do let k ← key x; alloc.collections.upTo o b k) l
/-- btree_map::Range: the entries that are left. -/
structure alloc.collections.btree.map.Range (K V : Type) where
  items : List (K × V)
namespace alloc.collections.btree.map
variable {K V A Q : Type}
def BTreeMap.first_key_value (_ : core.clone.Clone A) (_ : core.cmp.Ord K) (m : BTreeMap K V A) :
    Result (Option (K × V)) := ok m.items.head?
def BTreeMap.last_key_value (_ : core.clone.Clone A) (_ : core.cmp.Ord K) (m : BTreeMap K V A) :
    Result (Option (K × V)) := ok m.items.getLast?
def BTreeMap.pop_first (_ : core.clone.Clone A) (_ : core.cmp.Ord K) (m : BTreeMap K V A) :
    Result (Option (K × V) × BTreeMap K V A) := ok (m.items.head?, ⟨m.items.tail⟩)
def BTreeMap.pop_last (_ : core.clone.Clone A) (_ : core.cmp.Ord K) (m : BTreeMap K V A) :
    Result (Option (K × V) × BTreeMap K V A) := ok (m.items.getLast?, ⟨m.items.dropLast⟩)
def BTreeMap.get_key_value (_ : core.clone.Clone A) (bo : core.borrow.Borrow K Q) (_ : core.cmp.Ord K)
    (o : core.cmp.Ord Q) (m : BTreeMap K V A) (q : Q) : Result (Option (K × V)) := do
  let (_, held, _) ← m.at bo o q
  ok held
def BTreeMap.remove_entry (_ : core.clone.Clone A) (bo : core.borrow.Borrow K Q) (_ : core.cmp.Ord K)
    (o : core.cmp.Ord Q) (m : BTreeMap K V A) (q : Q) : Result (Option (K × V) × BTreeMap K V A) := do
  let (a, y, b) ← m.at bo o q
  ok (y, ⟨a ++ b⟩)
/-- or_insert_with calls f only if the entry is empty. -/
def entry.Entry.or_insert_with {F : Type} (_ : core.cmp.Ord K) (_ : core.clone.Clone A)
    (inst : core.ops.function.FnOnce F Unit V) (e : entry.Entry K V A) (f : F) : Result (V × (V → entry.Entry K V A)) := do
  let v ← match e.value with
    | some v => ok v
    | none => inst.call_once f ()
  ok (v, fun v => ⟨e.key, some v⟩)
def entry.Entry.or_default (_ : core.cmp.Ord K) (d : core.default.Default V) (_ : core.clone.Clone A)
    (e : entry.Entry K V A) : Result (V × (V → entry.Entry K V A)) := do
  let v ← match e.value with
    | some v => ok v
    | none => d.default
  ok (v, fun v => ⟨e.key, some v⟩)
/-- split_off: the entries from the key on, and those below it, which stay. -/
def BTreeMap.split_off (_ : core.clone.Clone A) (o : core.cmp.Ord Q) (bo : core.borrow.Borrow K Q) (_ : core.cmp.Ord K)
    (_ : core.clone.Clone A) (m : BTreeMap K V A) (q : Q) : Result (BTreeMap K V A × BTreeMap K V A) := do
  let (a, y, b) ← m.at bo o q
  ok (⟨y.toList ++ b⟩, ⟨a⟩)
/-- Each entry of the second list goes to its place in the first. Where the first holds its key, the held key stays and
the value is replaced. -/
def joined (o : core.cmp.Ord K) : List (K × V) → List (K × V) → Result (List (K × V))
  | l, [] => ok l
  | l, x :: rest => do
    let (a, y, b) ← split (o.cmp x.1) l
    joined o (a ++ ((y.getD x).1, x.2) :: b) rest
/-- append moves all entries of the second map into the first. -/
def BTreeMap.append (_ : core.clone.Clone A) (o : core.cmp.Ord K) (_ : core.clone.Clone A) (m n : BTreeMap K V A) :
    Result (BTreeMap K V A × BTreeMap K V A) := do
  let l ← joined o m.items n.items
  ok (⟨l⟩, ⟨[]⟩)
def BTreeMap.range {T R : Type} (_ : core.clone.Clone A) (o : core.cmp.Ord T) (bo : core.borrow.Borrow K T)
    (_ : core.cmp.Ord K) (inst : core.ops.range.RangeBounds R T) (m : BTreeMap K V A) (r : R) : Result (Range K V) := do
  let l ← alloc.collections.within o (fun x : K × V => bo.borrow x.1) inst m.items r
  ok ⟨l⟩
def Range.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next (it : Range K V) :
    Result (Option (K × V) × Range K V) := ok (it.items.head?, ⟨it.items.tail⟩)
def Range.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorPairSharedKSharedV.next_back (it : Range K V) :
    Result (Option (K × V) × Range K V) := ok (it.items.getLast?, ⟨it.items.dropLast⟩)
end alloc.collections.btree.map
