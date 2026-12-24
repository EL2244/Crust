import Refine.RimeWider.Proof.Keygen.Lengths
/-! # Places, whole arrays and lists of the other parties -/
noncomputable section
namespace Refine.RimeWider.Early
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (vec_index slice_index vec_range slice_range)

theorem array_full {N : Usize} (z : Array U8 N) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) z () = ok z.to_slice := rfl
theorem array_full_mut {N : Usize} (z : Array U8 N) : core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) z () = ok (z.to_slice, z.from_slice) := by
  simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice.index_mut]
theorem from_slice_val {N : Usize} (z : Array U8 N) (s : Slice U8) (h : s.val.length = N.val) : (z.from_slice s).val = s.val := by
  simp [Array.from_slice, h]
/-- The place j - 1 of party j. -/
theorem less_one {β : Type} (j : U16) (h : 1 ≤ j.val) {f : Usize → Result β} {P : β → Prop}
    (k : ∀ a : Usize, a.val = j.val - 1 → f a ⦃ P ⦄) :
    (do let i ← lift (core.convert.num.FromUsizeU16.from j); let a ← i - 1#usize; f a) ⦃ P ⦄ := by
  have e : (core.convert.num.FromUsizeU16.from j).val = j.val := by simp
  simp only [lift, bind_tc_ok]
  refine spec_bind (Usize.sub_spec (by rw [e]; simpa using h)) fun a ha => k a ?_
  have := ha.1; rw [e] at this; simpa using this
theorem cast_then {β : Type} (x : U32) {f : Usize → Result β} {P : β → Prop} (k : ∀ a : Usize, a.val = x.val → f a ⦃ P ⦄) :
    (do let a ← lift (UScalar.cast .Usize x); f a) ⦃ P ⦄ := by
  simp only [lift, bind_tc_ok]; exact k _ (by simp)
theorem cast32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by simp
theorem bytes_part (l : List U8) (a n : ℕ) : bytes ((l.drop a).take n) = part (bytes l) a n := by
  rw [bytes_take, bytes_drop]; rfl

/-! ## Lists -/
theorem nats_get {ty : UScalarTy} {v : List (UScalar ty)} {l : List ℕ} (h : nats v = l) {a : ℕ} (ha : a < l.length) :
    (v[a]!).val = l[a] := by
  subst h
  have : a < v.length := by simpa using ha
  simp [nats, getElem!_pos v a this]
theorem map_idxOf {α β : Type} [Inhabited β] {v : List β} {g : β → α} {l : List ℕ} {f : ℕ → α} (h : v.map g = l.map f) {j : ℕ}
    (hj : j ∈ l) : l.idxOf j < v.length ∧ g v[l.idxOf j]! = f j := by
  have hl : v.length = l.length := by simpa using congrArg List.length h
  have hi := List.idxOf_lt_length_of_mem hj
  have k := congrArg (·[l.idxOf j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (show l.idxOf j < v.length by omega),
    Option.map_some, Option.some.injEq, List.getElem_idxOf] at k
  exact ⟨by omega, by rw [getElem!_pos v _ (by omega), k]⟩
theorem idxOf_range (s n i : ℕ) (h : s ≤ i ∧ i < s + n) : (List.range' s n).idxOf i = i - s := by
  have k := (List.nodup_range' (s := s) (n := n)).idxOf_getElem (i - s) (by simp; omega)
  rwa [List.getElem_range', Nat.one_mul, show s + (i - s) = i by omega] at k
/-- The place of i among the parties other than j. -/
theorem idxOf_others {ρ : Row} {i j : ℕ} (hi : i ∈ ρ.parties) (hj : j ∈ ρ.parties) (h : i ≠ j) :
    (ρ.parties.erase j).idxOf i = (if i < j then i else i - 1) - 1 := by
  have ⟨a1, a2⟩ := mem_parties.1 hi
  have ⟨b1, b2⟩ := mem_parties.1 hj
  have e : ρ.parties = List.range' 1 (j - 1) ++ j :: List.range' (j + 1) (ρ.N - j) := by
    rw [← List.range'_succ, Row.parties]
    conv_rhs => rw [show j = 1 + (j - 1) by omega]
    rw [show 1 + (j - 1) - 1 = j - 1 by omega, List.range'_append_1]; congr 1; omega
  rw [e, List.erase_append_right _ (by simp; omega), List.erase_cons_head]
  split_ifs with c
  · rw [List.idxOf_append_of_mem (by simp; omega), idxOf_range _ _ _ (by omega)]
  · rw [List.idxOf_append_of_notMem (by simp; omega), idxOf_range _ _ _ (by omega), List.length_range']; omega
theorem flatMap_erase {β : Type} (f : ℕ → List β) {a : ℕ} (h : f a = []) : ∀ l : List ℕ, (l.erase a).flatMap f = l.flatMap f
  | [] => rfl
  | b :: l => by
    by_cases c : b = a
    · subst c; rw [List.erase_cons_head, List.flatMap_cons, h, List.nil_append]
    · rw [List.erase_cons_tail (by simpa using c), List.flatMap_cons, List.flatMap_cons, flatMap_erase f h l]
theorem flatMap_take_succ {β : Type} (f : ℕ → List β) (l : List ℕ) {a : ℕ} (h : a < l.length) :
    (l.take (a + 1)).flatMap f = (l.take a).flatMap f ++ f l[a] := by
  rw [List.take_succ_eq_append_getElem h, List.flatMap_append, List.flatMap_singleton]

/-! ## Places -/
theorem held_few {φ : Fns} {ρ : Row} (hρ : ρ ∈ rows) (i : ℕ) : (ρ.held φ i).length ≤ 735471 :=
  (held_length hρ i).trans (tame hρ).counts.1
/-- The row of places of party j, read at a piece that j holds. -/
theorem place_at {φ : Fns} {s : keygen.Setup} {d : Description} (h : IsSetup φ s d) {j : ℕ} (hj : j ∈ d.ρ.parties) {m : ℕ}
    (hm : m ∈ d.ρ.held φ j) : j - 1 < s.places.val.length ∧ m < (s.places.val[j - 1]!).val.length ∧
      ((s.places.val[j - 1]!).val[m]!).val = (d.ρ.held φ j).idxOf m ∧ (d.ρ.held φ j).idxOf m < (d.ρ.held φ j).length := by
  have ⟨a1, a2⟩ := mem_parties.1 hj
  have ⟨p1, p2⟩ := h.places
  have ⟨p3, p4⟩ := p2 j hj
  exact ⟨by omega, by rw [p3]; exact (mem_holding.1 hm).1, p4 m hm, List.idxOf_lt_length_of_mem hm⟩
theorem xorBytes_length (a b : Bytes) : (Rime.xorBytes a b).length = min a.length b.length := by simp [Rime.xorBytes]
end Refine.RimeWider.Early
