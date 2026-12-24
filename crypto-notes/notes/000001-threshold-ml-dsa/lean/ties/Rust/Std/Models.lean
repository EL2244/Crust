import Rust.Std.Types
/-! # Models of the Rust functions that Aeneas's library lacks

Each definition stands for a function of Rust's standard library, or of the crates zeroize, subtle and ct, under the name
that Aeneas gives it. The models are trusted, as Rust.Std.Types says. Code is read with checks on overflow, so a model
fails where such a build panics. A method that a type overrides for speed is modelled by the trait's own method on next,
since the library documents one behaviour for both. Orders on lists, arrays and pairs are those of a dictionary. -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-- A string literal as its UTF-8 bytes. It takes the place of Aeneas's toStr, whose bound on the length unpatched Aeneas checks by
compiled code. No literal is long enough for the cut to act. -/
def Rust.toStr (s : String) : Str :=
  Slice.from (((s.toList.flatMap String.utf8EncodeChar).map fun b => (⟨b.toBitVec⟩ : U8)).take Usize.max)
    (by rw [List.length_take]; exact Nat.min_le_left ..)

/-! ## bool, Option and Result -/
/-- bool::then_some. -/
def core.bool.Bool.then_some {T : Type} (b : Bool) (x : T) : Result (Option T) := ok (if b then some x else none)
/-- bool::then: it calls f only on true. -/
def core.bool.Bool.then {T F : Type} (inst : core.ops.function.FnOnce F Unit T) (b : Bool) (f : F) : Result (Option T) :=
  if b then do let x ← inst.call_once f (); ok (some x) else ok none
/-- The operator ? on an Option: it goes on with the value, or leaves with None. -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option core.convert.Infallible) T)
  | some x => ok (.Continue x)
  | none => ok (.Break none)
/-- The None with which ? leaves. -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual (T : Type)
    (_ : Option core.convert.Infallible) : Result (Option T) := ok none
/-- Result::is_ok_and. -/
def core.result.Result.is_ok_and {T E F : Type} (inst : core.ops.function.FnOnce F T Bool) :
    core.result.Result T E → F → Result Bool
  | .Ok x, f => inst.call_once f x
  | .Err _, _ => ok false
/-- Result::unwrap_or. -/
def core.result.Result.unwrap_or {T E : Type} : core.result.Result T E → T → Result T
  | .Ok x, _ => ok x
  | .Err _, d => ok d

/-! ## Numbers and ranges -/
/-- u8::try_from(usize). -/
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (i : Usize) :
    Result (core.result.Result U8 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U8 i
/-- RangeInclusive::contains. The end is left out once the range has been run through as an iterator. -/
def core.ops.range.RangeInclusive.contains {Idx U : Type} (_ : core.cmp.PartialOrd Idx Idx)
    (below : core.cmp.PartialOrd Idx U) (above : core.cmp.PartialOrd U Idx) (r : core.ops.range.RangeInclusive Idx) (x : U) :
    Result Bool := do
  let b ← below.le r.start x
  if b then (if r.exhausted then above.lt x r.«end» else above.le x r.«end») else ok false

/-! ## Iterators -/
/-- Iterator::all: it stops at the first item on which f is false. -/
def core.iter.traits.iterator.Iterator.all.default {Self F Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item) (inst : core.ops.function.FnMut F Item Bool) (self : Self) (f : F) :
    Result (Bool × Self) := do
  let (o, self) ← it.next self
  match o with
  | none => ok (true, self)
  | some x =>
    let (b, f) ← inst.call_mut f x
    if b then core.iter.traits.iterator.Iterator.all.default it inst self f else ok (false, self)
partial_fixpoint
/-- Iterator::any: it stops at the first item on which f is true. -/
def core.iter.traits.iterator.Iterator.any.default {Self F Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item) (inst : core.ops.function.FnMut F Item Bool) (self : Self) (f : F) :
    Result (Bool × Self) := do
  let (o, self) ← it.next self
  match o with
  | none => ok (false, self)
  | some x =>
    let (b, f) ← inst.call_mut f x
    if b then ok (true, self) else core.iter.traits.iterator.Iterator.any.default it inst self f
partial_fixpoint
/-- Iterator::map: it calls nothing until next. -/
def core.iter.traits.iterator.Iterator.map.default {Self B F Item : Type}
    (_ : core.iter.traits.iterator.Iterator Self Item) (_ : core.ops.function.FnMut F Item B) (self : Self) (f : F) :
    Result (core.iter.adapters.map.Map Self F) := ok ⟨self, f⟩
/-- next of a Map. -/
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {B I F Item : Type}
    (it : core.iter.traits.iterator.Iterator I Item) (inst : core.ops.function.FnMut F Item B)
    (self : core.iter.adapters.map.Map I F) : Result (Option B × core.iter.adapters.map.Map I F) := do
  let (o, iter) ← it.next self.iter
  match o with
  | none => ok (none, ⟨iter, self.f⟩)
  | some x =>
    let (y, f) ← inst.call_mut self.f x
    ok (some y, ⟨iter, f⟩)
/-- all on a slice's iterator. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T F : Type}
    (inst : core.ops.function.FnMut F T Bool) : core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T) :=
  core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter T) inst
/-- any on a slice's iterator. -/
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T F : Type}
    (inst : core.ops.function.FnMut F T Bool) : core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T) :=
  core.iter.traits.iterator.Iterator.any.default (core.iter.traits.iterator.IteratorSliceIter T) inst
/-- into_iter of an array by value. -/
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Usize} (a : Std.Array T N) :
    Result (core.array.iter.IntoIter T N) := ok ⟨a.val⟩
/-- next of an array's iterator. -/
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Usize} :
    core.array.iter.IntoIter T N → Result (Option T × core.array.iter.IntoIter T N)
  | ⟨[]⟩ => ok (none, ⟨[]⟩)
  | ⟨x :: rest⟩ => ok (some x, ⟨rest⟩)
/-- next of Windows. -/
def core.slice.iter.Windows.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next {T : Type} :
    core.slice.iter.Windows T → Result (Option (Slice T) × core.slice.iter.Windows T)
  | ⟨[]⟩ => ok (none, ⟨[]⟩)
  | ⟨x :: rest⟩ => ok (some x, ⟨rest⟩)
/-- next of Chunks. -/
def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next {T : Type} :
    core.slice.iter.Chunks T → Result (Option (Slice T) × core.slice.iter.Chunks T)
  | ⟨[]⟩ => ok (none, ⟨[]⟩)
  | ⟨x :: rest⟩ => ok (some x, ⟨rest⟩)

/-! ## Slices -/
/-- The n items of s from place a, or fewer at its end. -/
def Slice.part {T : Type} (s : Slice T) (a n : Nat) : Slice T :=
  .from ((s.val.drop a).take n) (by have := s.property; simp only [List.length_take, List.length_drop]; omega)
/-- The N items of s from place a, as an array. -/
def Slice.arrayAt {T : Type} (s : Slice T) (N : Usize) (a : Nat) (h : a + N.val ≤ s.val.length) : Std.Array T N :=
  .from ((s.val.drop a).take N.val) (by simp only [List.length_take, List.length_drop]; omega)
/-- windows(n): each run of n items, in order. It panics at n = 0. -/
def core.slice.Slice.windows {T : Type} (s : Slice T) (n : Usize) : Result (core.slice.iter.Windows T) :=
  if n.val = 0 then fail .panic else ok ⟨(List.range (s.val.length + 1 - n.val)).map fun a => Slice.part s a n.val⟩
/-- chunks(n): pieces of n items, the last one shorter if n does not divide the length. It panics at n = 0. -/
def core.slice.Slice.chunks {T : Type} (s : Slice T) (n : Usize) : Result (core.slice.iter.Chunks T) :=
  if n.val = 0 then fail .panic
  else ok ⟨(List.range ((s.val.length + n.val - 1) / n.val)).map fun j => Slice.part s (n.val * j) n.val⟩
/-- split_first_chunk::<N>: the first N items and the rest, or None on a shorter slice. -/
def core.slice.Slice.split_first_chunk {T : Type} (N : Usize) (s : Slice T) : Result (Option (Std.Array T N × Slice T)) :=
  if h : 0 + N.val ≤ s.val.length then ok (some (Slice.arrayAt s N 0 h, Slice.part s N.val s.val.length)) else ok none
/-- as_chunks::<N>: the whole pieces of N items as arrays, and the rest. It panics at N = 0. -/
def core.slice.Slice.as_chunks {T : Type} (N : Usize) (s : Slice T) : Result (Slice (Std.Array T N) × Slice T) :=
  let m := s.val.length / N.val
  let piece (j : Fin m) := Slice.arrayAt s N (N.val * j.val)
    (le_trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ j.isLt) (Nat.mul_div_le _ _))
  if N.val = 0 then fail .panic else ok (.from (List.ofFn piece)
    (by rw [List.length_ofFn]; exact le_trans (Nat.div_le_self _ _) s.property), Slice.part s (N.val * m) s.val.length)

/-! ## Arrays, sums and bits -/
/-- The calls of from_fn from place i on, for n more places. -/
def core.array.fromFnFrom {T F : Type} (inst : core.ops.function.FnMut F Usize T) :
    (n i : Nat) → i + n ≤ Usize.max → F → Result {l : List T // l.length = n}
  | 0, _, _, _ => ok ⟨[], rfl⟩
  | n + 1, i, h, f => do
    let (x, f) ← inst.call_mut f (Usize.ofNatCore i (by simp only [Usize.max, Usize.numBits] at h; omega))
    let l ← core.array.fromFnFrom inst n (i + 1) (by omega) f
    ok ⟨x :: l.val, by simp [l.property]⟩
/-- array::from_fn: it calls f on 0, 1, .. , N - 1, in this order. -/
def core.array.from_fn {T F : Type} (N : Usize) (inst : core.ops.function.FnMut F Usize T) (f : F) :
    Result (Std.Array T N) := do
  let l ← core.array.fromFnFrom inst N.val 0 (by scalar_tac) f
  ok (.from l.val l.property)
/-- Option::map_or. -/
def core.option.Option.map_or {T U F : Type} (inst : core.ops.function.FnOnce F T U) : Option T → U → F → Result U
  | some x, _, f => inst.call_once f x
  | none, d, _ => ok d
/-- The sum of acc and the items that are left, with the test of overflow at each step. A crate built with no such test
wraps there, so a theorem must show that the sum returns. -/
def core.iter.traits.accum.sumFrom {T I : Type} [HAdd T T (Result T)] (it : core.iter.traits.iterator.Iterator I T)
    (self : I) (acc : T) : Result T := do
  let (o, self) ← it.next self
  match o with
  | none => ok acc
  | some x =>
    let acc ← acc + x
    core.iter.traits.accum.sumFrom it self acc
partial_fixpoint
/-- Iterator::sum: it hands the iterator to the result's Sum. -/
def core.iter.traits.iterator.Iterator.sum.default {Self S Item : Type} (it : core.iter.traits.iterator.Iterator Self Item)
    (inst : core.iter.traits.accum.Sum S Item) (self : Self) : Result S := inst.sum it self
/-- The sum of i64 values. -/
def I64.Insts.CoreIterTraitsAccumSumI64.sum {I : Type} (it : core.iter.traits.iterator.Iterator I I64) (self : I) :
    Result I64 := core.iter.traits.accum.sumFrom it self 0#i64
/-- u8::reverse_bits. -/
def core.num.U8.reverse_bits (x : U8) : Result U8 := ok ⟨x.bv.reverse⟩

/-- The sum of u128 values. -/
def U128.Insts.CoreIterTraitsAccumSumU128.sum {I : Type} (it : core.iter.traits.iterator.Iterator I U128) (self : I) :
    Result U128 := core.iter.traits.accum.sumFrom it self 0#u128
/-- The sum of u64 values given by reference. -/
def U64.Insts.CoreIterTraitsAccumSumSharedAU64.sum {I : Type} (it : core.iter.traits.iterator.Iterator I U64) (self : I) :
    Result U64 := core.iter.traits.accum.sumFrom it self 0#u64
/-- i32::abs, with the test of overflow at the least value. -/
def core.num.I32.abs (x : I32) : Result I32 := if x.val < 0 then -. x else ok x
/-- u32::wrapping_neg. -/
def core.num.U32.wrapping_neg (x : U32) : Result U32 := ok ⟨-x.bv⟩
/-- The quotient, rounded up. It panics on a divisor of zero, and never overflows. -/
def Rust.roundUp {ty : UScalarTy} (x y : UScalar ty) : Result (UScalar ty) :=
  if y.val = 0 then fail .divisionByZero else ok ⟨BitVec.ofNat _ ((x.val + y.val - 1) / y.val)⟩
/-- u128::div_ceil. -/
def core.num.U128.div_ceil (x y : U128) : Result U128 := Rust.roundUp x y
/-- hint::black_box gives its argument. -/
def core.hint.black_box {T : Type} (x : T) : Result T := ok x

/-! ## The crate zeroize

A clearing writes each value's default, so a value that is read after its clearing is read as cleared. The
translation runs no drop, so no theorem shows that memory is cleared. -/
/-- zeroize on a type whose default is its cleared value. -/
def zeroize.Zeroize.Blanket.zeroize {Z : Type} (inst : zeroize.DefaultIsZeroes Z) (_ : Z) : Result Z :=
  inst.coredefaultDefaultInst.default
/-- The clearing of each item of a list, in order. -/
def zeroize.each {Z : Type} (f : Z → Result Z) : (l : List Z) → Result {m : List Z // m.length = l.length}
  | [] => ok ⟨[], rfl⟩
  | x :: l => do
    let y ← f x
    let m ← zeroize.each f l
    ok ⟨y :: m.val, by simp [m.property]⟩
/-- zeroize on an array clears each item. -/
def Array.Insts.ZeroizeZeroize.zeroize {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) (a : Std.Array Z N) :
    Result (Std.Array Z N) := do
  let m ← zeroize.each inst.zeroize a.val
  ok (.from m.val (m.property.trans a.property))
/-- zeroize on a slice writes the default at each place. -/
def Slice.Insts.ZeroizeZeroize.zeroize {Z : Type} (inst : zeroize.DefaultIsZeroes Z) (s : Slice Z) : Result (Slice Z) := do
  let m ← zeroize.each (zeroize.Zeroize.Blanket.zeroize inst) s.val
  ok (.from m.val (by rw [m.property]; exact s.property))
/-- zeroize on a Vec clears each item and then empties it. -/
def alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize {Z : Type} (inst : zeroize.Zeroize Z) (v : alloc.vec.Vec Z) :
    Result (alloc.vec.Vec Z) := do
  let _ ← zeroize.each inst.zeroize v.val
  ok (alloc.vec.Vec.new Z)
/-- Zeroizing::new. -/
def zeroize.Zeroizing.new {Z : Type} (_ : zeroize.Zeroize Z) (x : Z) : Result (zeroize.Zeroizing Z) := ok ⟨x⟩
/-- Deref of Zeroizing. -/
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type} (_ : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    Result Z := ok x.val
/-- DerefMut of Zeroizing: the value, and how a new value goes back. -/
def zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut {Z : Type} (_ : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    Result (Z × (Z → zeroize.Zeroizing Z)) := ok (x.val, fun y => ⟨y⟩)

/-! ## More of Option, Result, numbers, iterators and slices -/
/-- Option::is_some_and. -/
def core.option.Option.is_some_and {T F : Type} (inst : core.ops.function.FnOnce F T Bool) : Option T → F → Result Bool
  | some x, f => inst.call_once f x
  | none, _ => ok false
/-- Option::as_ref. -/
def core.option.Option.as_ref {T : Type} (o : Option T) : Result (Option T) := ok o
/-- Option::filter. -/
def core.option.Option.filter {T P : Type} (inst : core.ops.function.FnOnce P T Bool) : Option T → P → Result (Option T)
  | some x, p => do let b ← inst.call_once p x; ok (if b then some x else none)
  | none, _ => ok none
/-- Result::ok. -/
def core.result.Result.ok {T E : Type} : core.result.Result T E → Result (Option T)
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none
/-- usize::try_from(u32). -/
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (i : U32) :
    Result (core.result.Result Usize core.num.error.TryFromIntError) := core.num.tryFromUScalar .Usize i
/-- u32::try_from(u128). -/
def U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from (i : U128) :
    Result (core.result.Result U32 core.num.error.TryFromIntError) := core.num.tryFromUScalar .U32 i
/-- The text of a failed conversion, which only a panic prints. -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt (_ : core.num.error.TryFromIntError) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
/-- != on pairs. -/
def Pair.Insts.CoreCmpPartialEqPair.ne {U T : Type} (a : core.cmp.PartialEq U U) (b : core.cmp.PartialEq T T) (x y : U × T) :
    Result Bool := do
  let c ← a.ne x.1 y.1
  if c then ok true else b.ne x.2 y.2
/-- Iterator::filter: it calls nothing until next. -/
def core.iter.traits.iterator.Iterator.filter.default {Self P Item : Type}
    (_ : core.iter.traits.iterator.Iterator Self Item) (_ : core.ops.function.FnMut P Item Bool) (self : Self) (p : P) :
    Result (core.iter.adapters.filter.Filter Self P) := ok ⟨self, p⟩
/-- next of a Filter: the next item on which the test is true. -/
def core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next {I P Item : Type}
    (it : core.iter.traits.iterator.Iterator I Item) (inst : core.ops.function.FnMut P Item Bool)
    (self : core.iter.adapters.filter.Filter I P) : Result (Option Item × core.iter.adapters.filter.Filter I P) := do
  let (o, iter) ← it.next self.iter
  match o with
  | none => ok (none, ⟨iter, self.pred⟩)
  | some x =>
    let (b, p) ← inst.call_mut self.pred x
    if b then ok (some x, ⟨iter, p⟩)
    else core.iter.adapters.filter.Filter.Insts.CoreIterTraitsIteratorIterator.next it inst ⟨iter, p⟩
partial_fixpoint
/-- first of a slice. -/
def core.slice.Slice.first {T : Type} (s : Slice T) : Result (Option T) := ok s.val.head?
/-- last of a slice. -/
def core.slice.Slice.last {T : Type} (s : Slice T) : Result (Option T) := ok s.val.getLast?
/-- as_flattened: the arrays end to end. -/
def core.slice.SliceArray.as_flattened {T : Type} {N : Usize} (s : Slice (Std.Array T N)) : Result (Slice T) :=
  if h : (s.val.flatMap (·.val)).length ≤ Usize.max then ok (.from _ h) else fail .panic
/-- Vec::is_empty. -/
def alloc.vec.Vec.is_empty {T : Type} (_ : Type) (v : alloc.vec.Vec T) : Result Bool := ok v.val.isEmpty
/-- The test that two lists have one length and equal items, for a lawful equality. -/
def core.cmp.listEq {T U : Type} (inst : core.cmp.PartialEq T U) : List T → List U → Result Bool
  | [], [] => ok true
  | x :: a, y :: b => do
    let c ← inst.eq x y
    if c then core.cmp.listEq inst a b else ok false
  | _, _ => ok false
/-- == between a Vec and a slice. -/
def alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq {T U : Type} (_ : Type) (inst : core.cmp.PartialEq T U)
    (v : alloc.vec.Vec T) (s : Slice U) : Result Bool :=
  if v.val.length = s.val.length then core.cmp.listEq inst v.val s.val else ok false
/-- The order of a dictionary on lists. -/
def core.cmp.listCmp {T : Type} (cmp : T → T → Result (Option Ordering)) : List T → List T → Result (Option Ordering)
  | [], [] => ok (some .eq)
  | [], _ :: _ => ok (some .lt)
  | _ :: _, [] => ok (some .gt)
  | x :: a, y :: b => do let c ← cmp x y; if c = some .eq then core.cmp.listCmp cmp a b else ok c
/-- partial_cmp of two Vecs. -/
def alloc.vec.Vec.Insts.CoreCmpPartialOrdVec.partial_cmp {T : Type} (_ _ : Type) (inst : core.cmp.PartialOrd T T)
    (a b : alloc.vec.Vec T) : Result (Option Ordering) := core.cmp.listCmp inst.partial_cmp a.val b.val
/-- cmp of two Vecs. -/
def alloc.vec.Vec.Insts.CoreCmpOrd.cmp {T : Type} (_ : Type) (inst : core.cmp.Ord T) (a b : alloc.vec.Vec T) :
    Result Ordering := do
  let c ← core.cmp.listCmp (fun x y => do let c ← inst.cmp x y; ok (some c)) a.val b.val
  ok (c.getD .eq)

/-! ## BTreeMap and Arc -/
/-- Borrow of a value as itself. -/
def core.borrow.Borrow.Blanket.borrow {T : Type} (x : T) : Result T := ok x
namespace alloc.collections.btree.map
variable {K V A Q : Type}
/-- The entries below a key, the entry at it and those above it, where cmp compares the key with an entry's. -/
def split (cmp : K → Result Ordering) : List (K × V) → Result (List (K × V) × Option (K × V) × List (K × V))
  | [] => ok ([], none, [])
  | x :: l => do
    let c ← cmp x.1
    match c with
    | .lt => ok ([], none, x :: l)
    | .eq => ok ([], some x, l)
    | .gt => do let (a, y, b) ← split cmp l; ok (x :: a, y, b)
/-- split at a borrowed form of the key. -/
def BTreeMap.at (bo : core.borrow.Borrow K Q) (o : core.cmp.Ord Q) (m : BTreeMap K V A) (q : Q) :=
  split (fun k => do let k ← bo.borrow k; o.cmp q k) m.items
def BTreeMapKVGlobal.new (K V : Type) : Result (BTreeMap K V Global) := ok ⟨[]⟩
def BTreeMap.clear (_ : core.clone.Clone A) (_ : BTreeMap K V A) : Result (BTreeMap K V A) := ok ⟨[]⟩
def BTreeMap.get (_ : core.clone.Clone A) (bo : core.borrow.Borrow K Q) (_ : core.cmp.Ord K) (o : core.cmp.Ord Q)
    (m : BTreeMap K V A) (q : Q) : Result (Option V) := do let (_, y, _) ← m.at bo o q; ok (y.map (·.2))
def BTreeMap.contains_key (_ : core.clone.Clone A) (bo : core.borrow.Borrow K Q) (_ : core.cmp.Ord K) (o : core.cmp.Ord Q)
    (m : BTreeMap K V A) (q : Q) : Result Bool := do let (_, y, _) ← m.at bo o q; ok y.isSome
/-- map[key], which panics if the map lacks the key. -/
def BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index {K Q V A : Type} (_ : core.clone.Clone A) (bo : core.borrow.Borrow K Q)
    (_ : core.cmp.Ord K) (o : core.cmp.Ord Q) (m : BTreeMap K V A) (q : Q) : Result V := do
  let (_, y, _) ← m.at bo o q
  match y with
  | some x => ok x.2
  | none => fail .panic
/-- get_mut: the value, and how a new value goes back to its place. -/
def BTreeMap.get_mut (_ : core.clone.Clone A) (bo : core.borrow.Borrow K Q) (_ : core.cmp.Ord K) (o : core.cmp.Ord Q)
    (m : BTreeMap K V A) (q : Q) : Result (Option V × (Option V → BTreeMap K V A)) := do
  let (a, y, b) ← m.at bo o q
  ok (y.map (·.2), fun v => match y, v with | some x, some v => ⟨a ++ (x.1, v) :: b⟩ | _, _ => m)
/-- insert: it gives the old value, and keeps the old key if there was one. -/
def BTreeMap.insert (_ : core.clone.Clone A) (o : core.cmp.Ord K) (m : BTreeMap K V A) (k : K) (v : V) :
    Result (Option V × BTreeMap K V A) := do
  let (a, y, b) ← split (o.cmp k) m.items
  ok (y.map (·.2), ⟨a ++ ((y.map (·.1)).getD k, v) :: b⟩)
def BTreeMap.remove (_ : core.clone.Clone A) (bo : core.borrow.Borrow K Q) (_ : core.cmp.Ord K) (o : core.cmp.Ord Q)
    (m : BTreeMap K V A) (q : Q) : Result (Option V × BTreeMap K V A) := do
  let (a, y, b) ← m.at bo o q
  ok (y.map (·.2), ⟨a ++ b⟩)
/-- entry: the key's entry, and the map once the entry holds what was left in it. -/
def BTreeMap.entry (_ : core.clone.Clone A) (o : core.cmp.Ord K) (m : BTreeMap K V A) (k : K) :
    Result (entry.Entry K V A × (entry.Entry K V A → BTreeMap K V A)) := do
  let (a, y, b) ← split (o.cmp k) m.items
  ok (⟨(y.map (·.1)).getD k, y.map (·.2)⟩, fun e => ⟨a ++ (e.value.map (e.key, ·)).toList ++ b⟩)
/-- or_insert: the value held or else d, and the entry with what is left there. -/
def entry.Entry.or_insert (_ : core.cmp.Ord K) (_ : core.clone.Clone A) (e : entry.Entry K V A) (d : V) :
    Result (V × (V → entry.Entry K V A)) := ok (e.value.getD d, fun v => ⟨e.key, some v⟩)
def BTreeMap.iter (_ : core.clone.Clone A) (m : BTreeMap K V A) : Result (Iter K V) := ok ⟨m.items⟩
def Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next : Iter K V → Result (Option (K × V) × Iter K V)
  | ⟨[]⟩ => ok (none, ⟨[]⟩)
  | ⟨x :: rest⟩ => ok (some x, ⟨rest⟩)
end alloc.collections.btree.map
def alloc.sync.Arc.new {T : Type} (x : T) : Result (alloc.sync.Arc T) := ok ⟨x⟩
/-- A clone of an Arc points to the same value. -/
def alloc.sync.Arc.Insts.CoreCloneClone.clone {T A : Type} (_ : core.alloc.AllocatorClone A) (x : alloc.sync.Arc T) :
    Result (alloc.sync.Arc T) := ok x
def alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref {T : Type} (_ : Type) (x : alloc.sync.Arc T) : Result T := ok x.val

/-! ## Duration -/
namespace core.time.Duration
def Insts.CoreCmpPartialEqDuration.eq (a b : core.time.Duration) : Result Bool := ok (a.nanos = b.nanos)
def Insts.CoreCmpEq.assert_fields_are_eq (_ : core.time.Duration) : Result Unit := ok ()
def Insts.CoreCmpPartialOrdDuration.partial_cmp (a b : core.time.Duration) : Result (Option Ordering) :=
  ok (some (compare a.nanos b.nanos))
def Insts.CoreCmpOrd.cmp (a b : core.time.Duration) : Result Ordering := ok (compare a.nanos b.nanos)
def is_zero (a : core.time.Duration) : Result Bool := ok (a.nanos = 0)
def as_nanos (a : core.time.Duration) : Result U128 := ok ⟨BitVec.ofNat 128 a.nanos⟩
def checked_sub (a b : core.time.Duration) : Result (Option core.time.Duration) :=
  ok (if b.nanos ≤ a.nanos then some ⟨a.nanos - b.nanos, Nat.lt_of_le_of_lt (Nat.sub_le _ _) a.fits⟩ else none)
/-- A result that does not fit panics. -/
def ofNanos (n : Nat) : Result core.time.Duration := if h : n < 2 ^ 64 * 10 ^ 9 then ok ⟨n, h⟩ else fail .panic
def Insts.CoreOpsArithAddAssignDuration.add_assign (a b : core.time.Duration) := ofNanos (a.nanos + b.nanos)
def Insts.CoreOpsArithMulU32Duration.mul (a : core.time.Duration) (n : U32) := ofNanos (a.nanos * n.val)
end core.time.Duration

/-! ## The crate subtle -/
def subtle.Choice.Insts.CoreConvertFromU8.from (x : U8) : Result subtle.Choice := ok ⟨x⟩
def U8.Insts.SubtleConstantTimeEq.ct_eq (a b : U8) : Result subtle.Choice := ok ⟨if a = b then 1#u8 else 0#u8⟩
/-- The and of acc and the choices on each pair of items. -/
def subtle.allEq {T : Type} (inst : subtle.ConstantTimeEq T) : List (T × T) → U8 → Result subtle.Choice
  | [], acc => ok ⟨acc⟩
  | x :: l, acc => do let c ← inst.ct_eq x.1 x.2; subtle.allEq inst l (acc &&& c.val)
/-- ct_eq on slices: 0 on unequal lengths, and else the and of the choices on all pairs. -/
def Slice.Insts.SubtleConstantTimeEq.ct_eq {T : Type} (inst : subtle.ConstantTimeEq T) (a b : Slice T) :
    Result subtle.Choice := if a.val.length = b.val.length then subtle.allEq inst (a.val.zip b.val) 1#u8 else ok ⟨0#u8⟩
/-- conditional_assign on u16: the other value at the choice 1, and the old value at 0. -/
def U16.Insts.SubtleConditionallySelectable.conditional_assign (a b : U16) (c : subtle.Choice) : Result U16 :=
  ok (if c.val = 0#u8 then a else b)

/-! ## More of numbers, vectors, defaults, orders and slices -/
/-- usize::div_ceil. -/
def core.num.Usize.div_ceil (x y : Usize) : Result Usize := Rust.roundUp x y
/-- bool::from(Choice). -/
def Bool.Insts.CoreConvertFromChoice.from (c : subtle.Choice) : Result Bool := ok (c.val != 0#u8)
/-- Vec::pop: the last item, if there is one, and the vector without it. -/
def alloc.vec.Vec.pop {T : Type} (_ : Type) (v : alloc.vec.Vec T) : Result (Option T × alloc.vec.Vec T) :=
  ok (v.val.getLast?, .from v.val.dropLast (by have := v.property; rw [List.length_dropLast]; omega))
/-- str::as_bytes. -/
def core.str.Str.as_bytes (s : Str) : Result (Slice U8) := ok s
/-- i64::rem_euclid: the rest that is not negative. It panics on a divisor of zero, and on the least value over -1. -/
def core.num.I64.rem_euclid (x y : I64) : Result I64 :=
  if y.val = 0 ∨ (x.val = I64.min ∧ y.val = -1) then fail .panic else IScalar.tryMk .I64 (x.val % y.val)
/-- Option::clone. -/
def core.option.Option.Insts.CoreCloneClone.clone {T : Type} (inst : core.clone.Clone T) : Option T → Result (Option T)
  | none => ok none
  | some x => do let y ← inst.clone x; ok (some y)
/-- cmp of two arrays, in the order of a dictionary. -/
def Array.Insts.CoreCmpOrd.cmp {T : Type} {N : Usize} (inst : core.cmp.Ord T) (a b : Std.Array T N) : Result Ordering := do
  let c ← core.cmp.listCmp (fun x y => do let c ← inst.cmp x y; ok (some c)) a.val b.val
  ok (c.getD .eq)
/-- Vec::reserve changes no item. It fails where the length asked for passes usize::MAX.
Allocation succeeds. -/
def alloc.vec.Vec.reserve {T : Type} (_ : Type) (v : alloc.vec.Vec T) (n : Usize) : Result (alloc.vec.Vec T) :=
  if v.val.length + n.val ≤ Usize.max then ok v else fail .panic
/-- Vec::truncate: the first n items. -/
def alloc.vec.Vec.truncate {T : Type} (_ : Type) (v : alloc.vec.Vec T) (n : Usize) : Result (alloc.vec.Vec T) :=
  ok (.from (v.val.take n.val) (by have := v.property; rw [List.length_take]; omega))
/-- u128::count_ones: the number of set bits. -/
def core.num.U128.count_ones (x : U128) : Result U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range 128).filter x.val.testBit).length⟩
/-- u128::trailing_zeros: the place of the lowest set bit, or 128 if none is set. -/
def core.num.U128.trailing_zeros (x : U128) : Result U32 := ok ⟨.ofNat 32 ((List.range 128).findIdx x.val.testBit)⟩
/-- u64::trailing_zeros, the same on 64 bits. -/
def core.num.U64.trailing_zeros (x : U64) : Result U32 := ok ⟨.ofNat 32 ((List.range 64).findIdx x.val.testBit)⟩
/-- u64::count_ones, the same on 64 bits. -/
def core.num.U64.count_ones (x : U64) : Result U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range 64).filter x.val.testBit).length⟩
/-- usize::ilog2: the place of the highest set bit. It panics on 0. -/
def core.num.Usize.ilog2 (x : Usize) : Result U32 :=
  if x.val = 0 then fail .panic else ok ⟨BitVec.ofNat 32 x.val.log2⟩
/-- usize::wrapping_neg: the value that adds to x to give 0, modulo the width. -/
def core.num.Usize.wrapping_neg (x : Usize) : Result Usize := ok ⟨-x.bv⟩
/-- usize::next_power_of_two: the least power of two at or above x, and 1 for 0. It panics if that passes usize::MAX. -/
def core.num.Usize.next_power_of_two (x : Usize) : Result Usize :=
  let p := if x.val ≤ 1 then 1 else 2 ^ ((x.val - 1).log2 + 1)
  if p ≤ Usize.max then ok ⟨BitVec.ofNat _ p⟩ else fail .panic
/-- u32::div_ceil. -/
def core.num.U32.div_ceil (x y : U32) : Result U32 := Rust.roundUp x y
/-- The default of a pair: the default of each part, in order. -/
def Pair.Insts.CoreDefaultDefault.default {U T : Type} (u : core.default.Default U) (t : core.default.Default T) :
    Result (U × T) := do
  let a ← u.default
  let b ← t.default
  ok (a, b)
/-- The default of an Arc: a new Arc on the default of its value. -/
def alloc.sync.Arc.Insts.CoreDefaultDefault.default {T : Type} (t : core.default.Default T) :
    Result (alloc.sync.Arc T) := do
  let a ← t.default
  ok ⟨a⟩
/-- Option::default: none. -/
def core.option.Option.Insts.CoreDefaultDefault.default (T : Type) : Result (Option T) := ok none
/-- Vec::default: the empty vector. -/
def alloc.vec.Vec.Insts.CoreDefaultDefault.default (T : Type) : Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)
/-- mem::take: the value that stood, and the default that now stands in its place. -/
def core.mem.take {T : Type} (inst : core.default.Default T) (x : T) : Result (T × T) := do
  let d ← inst.default
  ok (x, d)
/-- == on pairs: the first parts are compared, and the second only if the first are equal. -/
def Pair.Insts.CoreCmpPartialEqPair.eq {U T : Type} (i : core.cmp.PartialEq U U) (j : core.cmp.PartialEq T T)
    (x y : U × T) : Result Bool := do
  let a ← i.eq x.1 y.1
  if a then j.eq x.2 y.2 else ok false
/-- partial_cmp of two arrays, in the order of a dictionary. -/
def Array.Insts.CoreCmpPartialOrdArray.partial_cmp {T : Type} {N : Usize} (i : core.cmp.PartialOrd T T)
    (a b : Std.Array T N) : Result (Option Ordering) :=
  core.cmp.listCmp i.partial_cmp a.val b.val
/-- < on two arrays: partial_cmp says less. -/
def Array.Insts.CoreCmpPartialOrdArray.lt {T : Type} {N : Usize} (i : core.cmp.PartialOrd T T)
    (a b : Std.Array T N) : Result Bool :=
  core.cmp.PartialOrd.lt_body (Array.Insts.CoreCmpPartialOrdArray.partial_cmp i) a b
/-- partial_cmp of two pairs: the first parts decide unless they are equal. -/
def Pair.Insts.CoreCmpPartialOrdPair.partial_cmp {U T : Type} (i : core.cmp.PartialOrd U U)
    (j : core.cmp.PartialOrd T T) (x y : U × T) : Result (Option Ordering) := do
  let a ← i.partial_cmp x.1 y.1
  if a = some .eq then j.partial_cmp x.2 y.2 else ok a
/-- < on two pairs: partial_cmp says less. -/
def Pair.Insts.CoreCmpPartialOrdPair.lt {U T : Type} (i : core.cmp.PartialOrd U U) (j : core.cmp.PartialOrd T T)
    (x y : U × T) : Result Bool :=
  core.cmp.PartialOrd.lt_body (Pair.Insts.CoreCmpPartialOrdPair.partial_cmp i j) x y
/-- cmp of two pairs: the first parts decide unless they are equal. -/
def Pair.Insts.CoreCmpOrd.cmp {U T : Type} (i : core.cmp.Ord U) (j : core.cmp.Ord T) (x y : U × T) :
    Result Ordering := do
  let a ← i.cmp x.1 y.1
  if a = .eq then j.cmp x.2 y.2 else ok a
/-- BTreeMap::default: the map with no entry. -/
def alloc.collections.btree.map.BTreeMapKVGlobal.Insts.CoreDefaultDefault.default (K V : Type) :
    Result (alloc.collections.btree.map.BTreeMap K V Global) :=
  ok ⟨[]⟩
/-- mem::drop takes no step that another value can see. This holds of drops that clear or free memory alone. -/
def core.mem.drop {T : Type} (_ : T) : Result Unit := ok ()
/-- == between an array and a slice: one length and equal items. -/
def Array.Insts.CoreCmpPartialEqShared0Slice.eq {T U : Type} {N : Usize} (inst : core.cmp.PartialEq T U)
    (a : Std.Array T N) (s : Slice U) : Result Bool :=
  if a.val.length = s.val.length then core.cmp.listEq inst a.val s.val else ok false
/-- == on options: both none, or both some with equal values. -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type} (inst : core.cmp.PartialEq T T) :
    Option T → Option T → Result Bool
  | none, none => ok true
  | some x, some y => inst.eq x y
  | _, _ => ok false
/-- Result::is_err: whether the result is an error. -/
def core.result.Result.is_err {T E : Type} (r : core.result.Result T E) : Result Bool :=
  match r with
  | .Ok _ => .ok false
  | .Err _ => .ok true
/-- i64::from(u32): the same number, which always fits. -/
def I64.Insts.CoreConvertFromU32.from (x : U32) : Result I64 :=
  ok (IScalar.ofInt x.val (by scalar_tac))
/-- i64::pow: the power, or a failure where it leaves the range of i64, as a build with checks on overflow does. -/
def core.num.I64.pow (x : I64) (e : U32) : Result I64 :=
  if h : -2 ^ 63 ≤ x.val ^ e.val ∧ x.val ^ e.val < 2 ^ 63 then ok (IScalar.ofInt (x.val ^ e.val) (by scalar_tac))
  else fail .integerOverflow
/-- u64::wrapping_neg. -/
def core.num.U64.wrapping_neg (x : U64) : Result U64 := ok ⟨-x.bv⟩
/-- Result::map. -/
def core.result.Result.map {T E U F : Type} (inst : core.ops.function.FnOnce F T U) :
    core.result.Result T E → F → Result (core.result.Result U E)
  | .Ok x, f => do let y ← inst.call_once f x; Aeneas.Std.Result.ok (.Ok y)
  | .Err e, _ => Aeneas.Std.Result.ok (.Err e)
/-- Iterator::filter_map. -/
def core.iter.traits.iterator.Iterator.filter_map.default {Self B F Item : Type}
    (_ : core.iter.traits.iterator.Iterator Self Item) (_ : core.ops.function.FnMut F Item (Option B)) (self : Self) (f : F) :
    Result (core.iter.adapters.filter_map.FilterMap Self F) := ok ⟨self, f⟩
/-- next of a FilterMap: the next value that the function gives. -/
def core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next {B I F Item : Type}
    (it : core.iter.traits.iterator.Iterator I Item) (inst : core.ops.function.FnMut F Item (Option B))
    (self : core.iter.adapters.filter_map.FilterMap I F) :
    Result (Option B × core.iter.adapters.filter_map.FilterMap I F) := do
  let (o, iter) ← it.next self.iter
  match o with
  | none => ok (none, ⟨iter, self.f⟩)
  | some x =>
    let (y, f) ← inst.call_mut self.f x
    match y with
    | some v => ok (some v, ⟨iter, f⟩)
    | none => core.iter.adapters.filter_map.FilterMap.Insts.CoreIterTraitsIteratorIterator.next it inst ⟨iter, f⟩
partial_fixpoint
/-- <= on two arrays, by partial_cmp. -/
def Array.Insts.CoreCmpPartialOrdArray.le {T : Type} {N : Usize} (inst : core.cmp.PartialOrd T T)
    (a b : Std.Array T N) : Result Bool := do
  let c ← Array.Insts.CoreCmpPartialOrdArray.partial_cmp inst a b
  ok (decide (c = some .lt ∨ c = some .eq))
/-- > on two arrays, by partial_cmp. -/
def Array.Insts.CoreCmpPartialOrdArray.gt {T : Type} {N : Usize} (inst : core.cmp.PartialOrd T T)
    (a b : Std.Array T N) : Result Bool := do
  let c ← Array.Insts.CoreCmpPartialOrdArray.partial_cmp inst a b
  ok (decide (c = some .gt))
/-- >= on two arrays, by partial_cmp. -/
def Array.Insts.CoreCmpPartialOrdArray.ge {T : Type} {N : Usize} (inst : core.cmp.PartialOrd T T)
    (a b : Std.Array T N) : Result Bool := do
  let c ← Array.Insts.CoreCmpPartialOrdArray.partial_cmp inst a b
  ok (decide (c = some .gt ∨ c = some .eq))
def core.mem.maybe_uninit.MaybeUninit.zeroed (T : Type) : Result (core.mem.maybe_uninit.MaybeUninit T) := ok ⟨⟩
/-- & on two choices. -/
def subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand (a b : subtle.Choice) : Result subtle.Choice := ok ⟨a.val &&& b.val⟩
/-- BTreeMap::is_empty. -/
def alloc.collections.btree.map.BTreeMap.is_empty {K V A : Type} (_ : core.clone.Clone A)
    (m : alloc.collections.btree.map.BTreeMap K V A) : Result Bool := ok m.items.isEmpty
/-- Option::map. -/
def core.option.Option.map {T U F : Type} (inst : core.ops.function.FnOnce F T U) : Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => do let y ← inst.call_once f x; ok (some y)
/-- The sum of usize values. -/
def Usize.Insts.CoreIterTraitsAccumSumUsize.sum {I : Type} (it : core.iter.traits.iterator.Iterator I Usize) (self : I) :
    Result Usize := core.iter.traits.accum.sumFrom it self 0#usize
/-- The sum of u16 values. -/
def U16.Insts.CoreIterTraitsAccumSumU16.sum {I : Type} (it : core.iter.traits.iterator.Iterator I U16) (self : I) :
    Result U16 := core.iter.traits.accum.sumFrom it self 0#u16
/-- The sum of i32 values given by reference. -/
def I32.Insts.CoreIterTraitsAccumSumSharedAI32.sum {I : Type} (it : core.iter.traits.iterator.Iterator I I32) (self : I) :
    Result I32 := core.iter.traits.accum.sumFrom it self 0#i32
/-- i32::wrapping_neg. -/
def core.num.I32.wrapping_neg (x : I32) : Result I32 := ok ⟨-x.bv⟩
/-- u16::trailing_zeros: the place of the lowest set bit, or 16 if none is set. -/
def core.num.U16.trailing_zeros (x : U16) : Result U32 := ok ⟨.ofNat 32 ((List.range 16).findIdx (x.bv.getLsbD ·))⟩
/-- i32::rem_euclid: the rest that is not negative. It panics on a divisor of zero, and on the least value over -1. -/
def core.num.I32.rem_euclid (x y : I32) : Result I32 :=
  if y.val = 0 ∨ (x.val = -2147483648 ∧ y.val = -1) then fail .panic else ok ⟨.ofInt 32 (x.val % y.val)⟩

/-! ## Formatting, which only derive(Debug) and panics call

A model writes no text: it hands the formatter back as it was. -/
/-- Debug of an Option. -/
def core.option.Option.Insts.CoreFmtDebug.fmt {T : Type} (_ : core.fmt.Debug T) (_ : Option T) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)
/-- The Debug text of a variant of an enum with no fields. -/
def core.fmt.Formatter.debug_c_like_enum_write_str (f : core.fmt.Formatter) (_ : Str) (_ : Slice Usize) (_ : Usize) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

/-! ## Absolute values as unsigned words -/
/-- i32::unsigned_abs, which never overflows. -/
def core.num.I32.unsigned_abs (x : I32) : Result U32 := ok ⟨BitVec.ofNat 32 x.val.natAbs⟩
/-- i64::unsigned_abs, which never overflows. -/
def core.num.I64.unsigned_abs (x : I64) : Result U64 := ok ⟨BitVec.ofNat 64 x.val.natAbs⟩

/-! ## Marks for the test of constant time, and the clearing of the stack -/
/-- ct::open gives its argument. The mark is read by a test tool alone. -/
def ct.open {T : Type} (_ : core.marker.Copy T) (x : T) : Result T := ok x
/-- ct::open_slice changes no value. -/
def ct.open_slice {T : Type} (_ : core.marker.Copy T) (_ : Slice T) : Result Unit := ok ()
/-- ct::secret gives its argument. -/
def ct.secret {T : Type} (_ : core.marker.Copy T) (x : T) : Result T := ok x
/-- zeroize_stack changes no live value. -/
def zeroize.stack.zeroize_stack (_ : Usize) : Result Unit := ok ()
