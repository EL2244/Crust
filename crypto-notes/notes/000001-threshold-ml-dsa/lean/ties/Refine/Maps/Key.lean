import Rust.Std.Spec
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.Cow
import Rust.Std.Extra.OptionCmp
import Rust.Std.Extra.Orders
import Rust.Std.Extra.SliceCmp
/-! # Keys of maps and sets

A type of keys is read in a linear order by an injective function key. Cmp says that a Rust instance of Ord compares
in this order, Lends that an instance of Borrow keeps the key, and Same and Copies that == is equality and that clone
gives its argument. They are classes, so that step finds them.

The lemmas reach no key whose order skips a field, since key is injective. Cmp binds cmp alone, which is what the models
read. Rust also reads the six operators where it sorts, collects, compares or tests a range, so a tie names its key types and
shows or states that these agree there. -/
open Aeneas Aeneas.Std Result
namespace Refine.Maps

/-- The keys K are read as values of κ. -/
class Keyed (K : Type) (κ : outParam Type) where
  key : K → κ
  inj : Function.Injective key
export Keyed (key)

variable {K Q κ L μ : Type}

theorem key_inj [Keyed K κ] {a b : K} : key a = key b ↔ a = b := Keyed.inj.eq_iff

instance {ty} : Keyed (UScalar ty) ℕ := ⟨UScalar.val, fun _ _ h => UScalar.eq_of_val_eq h⟩
instance : Keyed Bool ℕ := ⟨Bool.toNat, by intro a b; cases a <;> cases b <;> simp⟩
instance [Keyed K κ] : Keyed (Slice K) (List κ) :=
  ⟨fun s => s.val.map key, fun _ _ h => Slice.ext _ _ (List.map_injective_iff.2 Keyed.inj h)⟩
instance [Keyed K κ] : Keyed (alloc.vec.Vec K) (List κ) :=
  ⟨fun s => s.val.map key, fun _ _ h => alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 Keyed.inj h)⟩
instance [Keyed K κ] {N} : Keyed (Array K N) (List κ) :=
  ⟨fun s => s.val.map key, fun _ _ h => Std.Array.ext _ _ (List.map_injective_iff.2 Keyed.inj h)⟩
instance [Keyed K κ] [Keyed L μ] : Keyed (K × L) (κ ×ₗ μ) :=
  ⟨fun p => toLex (key p.1, key p.2), fun a b h => by
    have := toLex.injective h
    exact Prod.ext (Keyed.inj (congrArg Prod.fst this)) (Keyed.inj (congrArg Prod.snd this))⟩
instance [Keyed K κ] : Keyed (Option K) (WithBot κ) := ⟨fun o => o.map key, Option.map_injective Keyed.inj⟩
instance [Keyed K κ] : Keyed (alloc.sync.Arc K) κ :=
  ⟨fun a => key a.val, fun ⟨_⟩ ⟨_⟩ h => congrArg _ (Keyed.inj h)⟩
instance : Keyed core.time.Duration ℕ := ⟨(·.nanos), fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl⟩

@[simp] theorem key_scalar {ty} (x : UScalar ty) : key x = x.val := rfl
@[simp] theorem key_time (x : core.time.Duration) : key x = x.nanos := rfl
theorem key_slice [Keyed K κ] (s : Slice K) : key s = s.val.map key := rfl
theorem key_vec [Keyed K κ] (s : alloc.vec.Vec K) : key s = s.val.map key := rfl
theorem key_array [Keyed K κ] {N} (s : Array K N) : key s = s.val.map key := rfl
theorem key_pair [Keyed K κ] [Keyed L μ] (p : K × L) : key p = toLex (key p.1, key p.2) := rfl
theorem key_arc [Keyed K κ] (a : alloc.sync.Arc K) : key a = key a.val := rfl

/-- The result of a comparison in a linear order. -/
def rank [LinearOrder κ] (a b : κ) : Ordering := if a < b then .lt else if a = b then .eq else .gt
theorem rank_lt [LinearOrder κ] {a b : κ} (h : a < b) : rank a b = .lt := by simp [rank, h]
@[simp] theorem rank_self [LinearOrder κ] (a : κ) : rank a a = .eq := by simp [rank]
theorem rank_gt [LinearOrder κ] {a b : κ} (h : b < a) : rank a b = .gt := by simp [rank, not_lt_of_gt h, ne_of_gt h]
@[simp] theorem rank_eq_lt [LinearOrder κ] {a b : κ} : rank a b = .lt ↔ a < b := by
  rcases lt_trichotomy a b with h | h | h <;> simp [rank, h, not_lt_of_gt, ne_of_gt]
@[simp] theorem rank_eq_eq [LinearOrder κ] {a b : κ} : rank a b = .eq ↔ a = b := by
  rcases lt_trichotomy a b with h | h | h <;> simp [rank, h, not_lt_of_gt, ne_of_gt, ne_of_lt]
@[simp] theorem rank_eq_gt [LinearOrder κ] {a b : κ} : rank a b = .gt ↔ b < a := by
  rcases lt_trichotomy a b with h | h | h <;> simp [rank, h, not_lt_of_gt, ne_of_gt]
theorem compare_nat (a b : ℕ) : compare a b = rank a b := by
  rcases lt_trichotomy a b with h | h | h
  · rw [rank_lt h, Nat.compare_eq_lt.2 h]
  · simp [h]
  · rw [rank_gt h, Nat.compare_eq_gt.2 h]

/-- The instance o compares keys in the order of κ. -/
class Cmp [Keyed K κ] [LinearOrder κ] (o : core.cmp.Ord K) : Prop where
  cmp : ∀ a b, o.cmp a b = ok (rank (key a) (key b))
/-- The same for partial_cmp. -/
class PCmp [Keyed K κ] [LinearOrder κ] (o : core.cmp.PartialOrd K K) : Prop where
  cmp : ∀ a b, o.partial_cmp a b = ok (some (rank (key a) (key b)))
/-- The borrowed form of a key has the same key. -/
class Lends [Keyed K κ] [Keyed Q κ] (bo : core.borrow.Borrow K Q) : Prop where
  borrow : ∀ x, ∃ q, bo.borrow x = ok q ∧ key q = key x
/-- == is equality. -/
class Same (i : core.cmp.PartialEq K K) : Prop where
  eq : ∀ a b, ∃ c, i.eq a b = ok c ∧ (c = true ↔ a = b)
/-- clone gives its argument. -/
class Copies (i : core.clone.Clone K) : Prop where
  clone : ∀ a, i.clone a = ok a

theorem cmp_eq [Keyed K κ] [LinearOrder κ] (o : core.cmp.Ord K) [Cmp o] (a b : K) :
    o.cmp a b = ok (rank (key a) (key b)) := Cmp.cmp a b
theorem partial_cmp_eq [Keyed K κ] [LinearOrder κ] (o : core.cmp.PartialOrd K K) [PCmp o] (a b : K) :
    o.partial_cmp a b = ok (some (rank (key a) (key b))) := PCmp.cmp a b
theorem borrow_eq [Keyed K κ] [Keyed Q κ] (bo : core.borrow.Borrow K Q) [Lends bo] (x : K) :
    ∃ q, bo.borrow x = ok q ∧ key q = key x := Lends.borrow x
theorem clone_eq (i : core.clone.Clone K) [Copies i] (a : K) : i.clone a = ok a := Copies.clone a
theorem Same.dec [DecidableEq K] (i : core.cmp.PartialEq K K) [h : Same i] (a b : K) : i.eq a b = ok (decide (a = b)) := by
  obtain ⟨c, e, hc⟩ := h.eq a b
  rw [e]; congr 1; cases c <;> simp_all

instance : Cmp core.cmp.OrdU8 := ⟨fun _ _ => congrArg ok (compare_nat _ _)⟩
instance : Cmp core.cmp.OrdU16 := ⟨fun _ _ => congrArg ok (compare_nat _ _)⟩
instance : Cmp core.cmp.OrdU32 := ⟨fun _ _ => congrArg ok (compare_nat _ _)⟩
instance : Cmp core.cmp.OrdU64 := ⟨fun _ _ => congrArg ok (compare_nat _ _)⟩
instance : Cmp core.cmp.OrdU128 := ⟨fun _ _ => congrArg ok (compare_nat _ _)⟩
instance : Cmp core.cmp.OrdUsize := ⟨fun _ _ => congrArg ok (compare_nat _ _)⟩
instance : PCmp core.cmp.PartialOrdU8 := ⟨fun _ _ => congrArg (fun c => ok (some c)) (compare_nat _ _)⟩
instance : PCmp core.cmp.PartialOrdU16 := ⟨fun _ _ => congrArg (fun c => ok (some c)) (compare_nat _ _)⟩
instance : PCmp core.cmp.PartialOrdU32 := ⟨fun _ _ => congrArg (fun c => ok (some c)) (compare_nat _ _)⟩
instance : PCmp core.cmp.PartialOrdU64 := ⟨fun _ _ => congrArg (fun c => ok (some c)) (compare_nat _ _)⟩
instance : PCmp core.cmp.PartialOrdU128 := ⟨fun _ _ => congrArg (fun c => ok (some c)) (compare_nat _ _)⟩
instance : PCmp core.cmp.PartialOrdUsize := ⟨fun _ _ => congrArg (fun c => ok (some c)) (compare_nat _ _)⟩
instance : Same core.cmp.PartialEqU8 := ⟨fun a b => ⟨decide (a = b), rfl, by simp⟩⟩
instance : Same core.cmp.PartialEqU16 := ⟨fun a b => ⟨decide (a = b), rfl, by simp⟩⟩
instance : Same core.cmp.PartialEqU32 := ⟨fun a b => ⟨decide (a = b), rfl, by simp⟩⟩
instance : Same core.cmp.PartialEqU64 := ⟨fun a b => ⟨decide (a = b), rfl, by simp⟩⟩
instance : Same core.cmp.PartialEqU128 := ⟨fun a b => ⟨decide (a = b), rfl, by simp⟩⟩
instance : Same core.cmp.PartialEqUsize := ⟨fun a b => ⟨decide (a = b), rfl, by simp⟩⟩
instance : Copies core.clone.CloneU8 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneU16 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneU32 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneU64 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneU128 := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneUsize := ⟨fun _ => rfl⟩
instance : Copies core.clone.CloneBool := ⟨fun _ => rfl⟩

instance [Keyed K κ] : Lends (⟨core.borrow.Borrow.Blanket.borrow⟩ : core.borrow.Borrow K K) := ⟨fun x => ⟨x, rfl, rfl⟩⟩
instance [Keyed K κ] : Lends (⟨Shared0T.Insts.CoreBorrowBorrow.borrow⟩ : core.borrow.Borrow K K) :=
  ⟨fun x => ⟨x, rfl, rfl⟩⟩
instance : Lends (⟨bytes.bytes.Bytes.Insts.CoreBorrowBorrowSliceU8.borrow⟩ : core.borrow.Borrow (Slice U8) (Slice U8)) :=
  ⟨fun x => ⟨x, rfl, rfl⟩⟩
instance [Keyed K κ] {A} :
    Lends (⟨alloc.vec.Vec.Insts.CoreBorrowBorrowSlice.borrow A⟩ : core.borrow.Borrow (alloc.vec.Vec K) (Slice K)) :=
  ⟨fun x => ⟨x.slice, rfl, rfl⟩⟩
instance [Keyed K κ] {N} :
    Lends (⟨Array.Insts.CoreBorrowBorrowSlice.borrow⟩ : core.borrow.Borrow (Array K N) (Slice K)) :=
  ⟨fun x => ⟨x.to_slice, rfl, by simp [key_slice, key_array]⟩⟩

/-! ## The comparisons of lists, pairs, options and bytes

A crate's own instance of Ord on such a type meets Cmp by one of these equations. -/
variable [Keyed K κ] [LinearOrder κ]

theorem rank_cons (x y : κ) (a b : List κ) : rank (x :: a) (y :: b) = (rank x y).then (rank a b) := by
  rcases lt_trichotomy x y with h | h | h
  · rw [rank_lt h]; exact rank_lt (List.Lex.rel h)
  · subst h
    rw [rank_self, Ordering.eq_then]
    rcases lt_trichotomy a b with h | h | h
    · rw [rank_lt h]; exact rank_lt (List.Lex.cons h)
    · subst h; simp
    · rw [rank_gt h]; exact rank_gt (List.Lex.cons h)
  · rw [rank_gt h]; exact rank_gt (List.Lex.rel h)
theorem rank_nil_cons (y : κ) (b : List κ) : rank [] (y :: b) = .lt := rank_lt List.Lex.nil
theorem rank_cons_nil (y : κ) (b : List κ) : rank (y :: b) [] = .gt := rank_gt List.Lex.nil

theorem listCmp_eq (f : K → K → Result (Option Ordering)) (h : ∀ a b, f a b = ok (some (rank (key a) (key b)))) :
    ∀ a b : List K, core.cmp.listCmp f a b = ok (some (rank (a.map key) (b.map key)))
  | [], [] => by simp [core.cmp.listCmp]
  | [], _ :: _ => by simp [core.cmp.listCmp, rank_nil_cons]
  | _ :: _, [] => by simp [core.cmp.listCmp, rank_cons_nil]
  | x :: a, y :: b => by
    rw [core.cmp.listCmp, h, List.map_cons, List.map_cons, rank_cons]
    cases e : rank (key x) (key y) <;> simp [listCmp_eq f h a b]

theorem slice_cmp (o : core.cmp.Ord K) [Cmp o] (a b : Slice K) :
    Slice.Insts.CoreCmpOrd.cmp o a b = ok (rank (key a) (key b)) := by
  rw [Slice.Insts.CoreCmpOrd.cmp, listCmp_eq _ (fun x y => by simp [cmp_eq o])]; simp [key_slice]
theorem vec_cmp (A) (o : core.cmp.Ord K) [Cmp o] (a b : alloc.vec.Vec K) :
    alloc.vec.Vec.Insts.CoreCmpOrd.cmp A o a b = ok (rank (key a) (key b)) := by
  rw [alloc.vec.Vec.Insts.CoreCmpOrd.cmp, listCmp_eq _ (fun x y => by simp [cmp_eq o])]; simp [key_vec]
theorem array_cmp {N} (o : core.cmp.Ord K) [Cmp o] (a b : Array K N) :
    Array.Insts.CoreCmpOrd.cmp o a b = ok (rank (key a) (key b)) := by
  rw [Array.Insts.CoreCmpOrd.cmp, listCmp_eq _ (fun x y => by simp [cmp_eq o])]; simp [key_array]
theorem arc_cmp (A) (o : core.cmp.Ord K) [Cmp o] (a b : alloc.sync.Arc K) :
    alloc.sync.Arc.Insts.CoreCmpOrd.cmp A o a b = ok (rank (key a) (key b)) := cmp_eq o a.val b.val
theorem rank_lex [LinearOrder μ] (a c : κ) (b d : μ) :
    rank (toLex (a, b)) (toLex (c, d)) = (rank a c).then (rank b d) := by
  rcases lt_trichotomy a c with h | h | h
  · rw [rank_lt h]; exact rank_lt (Prod.Lex.left _ _ h)
  · subst h
    rw [rank_self, Ordering.eq_then]
    rcases lt_trichotomy b d with h | h | h
    · rw [rank_lt h]; exact rank_lt (Prod.Lex.right _ h)
    · subst h; simp
    · rw [rank_gt h]; exact rank_gt (Prod.Lex.right _ h)
  · rw [rank_gt h]; exact rank_gt (Prod.Lex.left _ _ h)
theorem pair_cmp [Keyed L μ] [LinearOrder μ] (i : core.cmp.Ord K) (j : core.cmp.Ord L) [Cmp i] [Cmp j] (a b : K × L) :
    Pair.Insts.CoreCmpOrd.cmp i j a b = ok (rank (key a) (key b)) := by
  rw [Pair.Insts.CoreCmpOrd.cmp, cmp_eq i, key_pair, key_pair, rank_lex]
  cases e : rank (key a.1) (key b.1) <;> simp [cmp_eq j]
theorem triple_cmp {M ν} [Keyed L μ] [LinearOrder μ] [Keyed M ν] [LinearOrder ν] (i : core.cmp.Ord K) (j : core.cmp.Ord L)
    (k : core.cmp.Ord M) [Cmp i] [Cmp j] [Cmp k] (a b : K × L × M) :
    TupleVUT.Insts.CoreCmpOrd.cmp i j k a b = ok (rank (key a) (key b)) := by
  rw [TupleVUT.Insts.CoreCmpOrd.cmp, cmp_eq i, key_pair a, key_pair b, rank_lex]
  cases e : rank (key a.1) (key b.1) <;> simp [pair_cmp j k]
theorem rank_some (x y : κ) : rank (x : WithBot κ) (y : WithBot κ) = rank x y := by simp [rank]
theorem option_cmp (o : core.cmp.Ord K) [Cmp o] (a b : Option K) :
    core.option.Option.Insts.CoreCmpOrd.cmp o a b = ok (rank (key a) (key b)) := by
  cases a <;> cases b <;> rw [core.option.Option.Insts.CoreCmpOrd.cmp]
  · simp
  · exact congrArg ok (rank_lt (WithBot.bot_lt_coe _)).symm
  · exact congrArg ok (rank_gt (WithBot.bot_lt_coe _)).symm
  · rw [cmp_eq o]; exact congrArg ok (rank_some _ _).symm
theorem bool_cmp (a b : Bool) : Bool.Insts.CoreCmpOrd.cmp a b = ok (rank (key a) (key b)) :=
  congrArg ok (compare_nat _ _)
theorem time_cmp (a b : core.time.Duration) :
    core.time.Duration.Insts.CoreCmpOrd.cmp a b = ok (rank (key a) (key b)) := congrArg ok (compare_nat _ _)
theorem order_eq : ∀ a b : List U8, bytes.order a b = rank (a.map key) (b.map key)
  | [], [] => by simp [bytes.order]
  | [], _ :: _ => by simp [bytes.order, rank_nil_cons]
  | _ :: _, [] => by simp [bytes.order, rank_cons_nil]
  | x :: a, y :: b => by rw [bytes.order, List.map_cons, List.map_cons, rank_cons, order_eq a b, compare_nat]; rfl
theorem bytes_cmp (a b : bytes.bytes.Bytes) :
    bytes.bytes.Bytes.Insts.CoreCmpOrd.cmp a b = ok (rank (key a) (key b)) := by
  rw [bytes.bytes.Bytes.Insts.CoreCmpOrd.cmp, order_eq]; rfl

end Refine.Maps
