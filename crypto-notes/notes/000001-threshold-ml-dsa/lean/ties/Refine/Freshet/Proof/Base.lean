import Refine.Freshet.Statement.Claims
import Refine.RangeKeys.Proof.Reads
import Refine.RangeKeys.Proof.Share
import Refine.RangeKeys.Proof.Pack
import Refine.RangeKeys.Proof.Wire
import Refine.RangeKeys.Proof.Label
import Refine.QuorumLock.Proof.Hash
/-! # Sizes, numbers and elements -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}

theorem max_eq (h : Wide) : Usize.max = 2 ^ 64 - 1 := by
  unfold Wide at h
  rcases Usize.bounds_eq with e | e <;> rw [e] at h ⊢ <;> scalar_tac
/-- The sizes of a setting, as numbers. -/
theorem Spec.Setting.Ok.sizes (h : s.Ok) : 1 ≤ s.f ∧ s.f ≤ 42 ∧ 3 * s.f + 1 ≤ s.n ∧ s.n ≤ 3 * s.f + 3 ∧ s.t + s.f = s.n ∧
    2 ≤ s.slots ∧ s.slots ≤ 5 ∧ s.slots ≤ s.f + 1 ∧ s.degree + 1 = s.f + s.slots ∧ s.degree + 1 ≤ s.t ∧ 1 ≤ s.groups ∧
    s.groups ≤ 3 ∧ 5 ≤ s.slots * s.groups ∧ s.span ≤ 1024 ∧ (s.bits = 13 ∨ s.bits = 14) := by
  obtain ⟨h1, h2⟩ := h
  have hf : s.f = (s.n - 1) / 3 := rfl
  have ht : s.t = s.n - s.f := rfl
  have hd : s.degree = s.f + s.slots - 1 := rfl
  have hs : s.span ≤ 1024 := by unfold Setting.span; split_ifs <;> omega
  have hb : s.bits = 13 ∨ s.bits = 14 := by unfold Setting.bits; split_ifs <;> omega
  have hg : (4 ≤ s.f ∧ s.slots = 5 ∧ s.groups = 1) ∨ (s.f = 1 ∧ s.slots = 2 ∧ s.groups = 3) ∨
      (s.f < 4 ∧ s.f ≠ 1 ∧ s.slots = 3 ∧ s.groups = 2) := by
    unfold Setting.groups Setting.slots; split_ifs <;> omega
  rcases hg with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, a', b, c⟩ <;> rw [b, c] <;> omega
theorem mem_parties {i : ℕ} : i ∈ s.parties ↔ 1 ≤ i ∧ i ≤ s.n := Refine.RangeKeys.mem_upto
@[simp] theorem be_length (n k : ℕ) : (be n k).length = n := by simp [be]
theorem u16_to_be (a : U16) : bytes (core.num.U16.to_be_bytes a).val = be 2 a.val := by
  rw [be, ← u16_to_le]
  simp [core.num.U16.to_le_bytes, core.num.U16.to_be_bytes, BitVec.toBEBytes, bytes]
theorem u32_to_be (a : U32) : bytes (core.num.U32.to_be_bytes a).val = be 4 a.val := by
  rw [be, ← u32_to_le]
  simp [core.num.U32.to_le_bytes, core.num.U32.to_be_bytes, BitVec.toBEBytes, bytes]
theorem u64_to_be (a : U64) : bytes (core.num.U64.to_be_bytes a).val = be 8 a.val := by
  rw [be, ← u64_to_le]
  simp [core.num.U64.to_le_bytes, core.num.U64.to_be_bytes, BitVec.toBEBytes, bytes]
theorem numberAt_lt (b : Bytes) (a n : ℕ) : numberAt b a n < 256 ^ n :=
  (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by simp))
/-- A number cast to a byte. -/
theorem byte_cast (i : Usize) : [byte (UScalar.cast .U8 i)] = le 1 i.val := by
  rw [Refine.RangeKeys.byte_cast8]; simp [le]

variable [Lock]
theorem enc_elem {a : Elem} (h : Reduced a) : enc (elem U a) = elemBytes [a] := by
  have e := (Lock.onto (elem U a)).choose_spec
  rw [enc, Refine.QuorumLock.elem_inj Lock.root e.1 h e.2]
@[simp] theorem enc_length (y : F) : (enc y).length = 26 := by simp [enc, Refine.QuorumLock.elemBytes_length]
@[simp] theorem encs_length (l : List F) : (encs l).length = 26 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [encs, List.flatMap_cons, List.length_append, enc_length, List.length_cons] at ih ⊢; omega
theorem encs_elems {l : List Elem} (h : ∀ a ∈ l, Reduced a) : encs (elems l) = elemBytes l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have e := ih fun b hb => h b (by simp [hb])
    simp only [encs, elems, List.map_cons, List.flatMap_cons] at e ⊢
    rw [e, enc_elem (h a (by simp)), ← Refine.QuorumLock.elemBytes_append]; rfl
/-- Each list of field elements has its words. -/
theorem elems_onto (l : List F) : ∃ m : List Elem, (∀ a ∈ m, Reduced a) ∧ elems m = l := by
  refine ⟨l.map fun y => (Lock.onto y).choose, ?_, ?_⟩
  · intro a ha
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 ha
    exact (Lock.onto y).choose_spec.1
  · rw [elems, List.map_map]
    exact (List.map_congr_left fun y _ => (Lock.onto y).choose_spec.2).trans (List.map_id' l)
theorem encs_injective : Function.Injective (encs : List F → Bytes) := by
  intro l m h
  obtain ⟨a, ha, rfl⟩ := elems_onto l
  obtain ⟨b, hb, rfl⟩ := elems_onto m
  rw [encs_elems ha, encs_elems hb] at h
  rw [Refine.QuorumLock.elemBytes_inj (fun c hc => (ha c hc).limbs) (fun c hc => (hb c hc).limbs) h]
@[simp] theorem elems_length (l : List Elem) : (elems l).length = l.length := List.length_map _
theorem elems_get (l : List Elem) {k : ℕ} (h : k < l.length) : (elems l)[k]! = elem U l[k]! := by
  simp [elems, h]
theorem readElems_ok {b : Bytes} {a n : ℕ} {l : List F} : readElems b a n = .ok l ↔ l.length = n ∧ encs l = cut b a (26 * n) := by
  unfold readElems
  split_ifs with h
  · have e := h.choose_spec
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · rw [← Except.ok.inj h']; exact e
    · rw [encs_injective (e.2.trans h'.2.symm)]
  · exact ⟨nofun, fun h' => (h ⟨l, h'⟩).elim⟩
/-- The reader of the quorum lock's crate, in the terms of this specification. -/
theorem read_elems (b : Slice U8) (a n : Usize) (h : a.val + 26 * n.val ≤ b.val.length) :
    quorum_lock.field.decode b a n ⦃ r => match r with
      | some l => readElems (bytes b.val) a.val n.val = .ok (elems l.val) ∧ AllReduced l.val n.val
      | none => readElems (bytes b.val) a.val n.val = .error .Malformed ⦄ := by
  refine spec_mono (Refine.QuorumLock.decode_spec b a n h) fun r hr => ?_
  have e : bytes ((b.val.drop a.val).take (26 * n.val)) = cut (bytes b.val) a.val (26 * n.val) :=
    Refine.RangeKeys.bytes_cut _ _ _
  rw [e] at hr
  cases r with
  | some l =>
    obtain ⟨h1, h2⟩ := (hr l.val).1 rfl
    exact ⟨readElems_ok.2 ⟨by rw [elems_length, h1.1], by rw [encs_elems h1.2, h2]⟩, h1⟩
  | none =>
    refine dif_neg fun ⟨l, h1, h2⟩ => ?_
    obtain ⟨m, hm, rfl⟩ := elems_onto l
    exact nomatch (hr m).2 ⟨⟨by rw [← h1, elems_length], hm⟩, by rw [← encs_elems hm, h2]⟩
/-- Values mod q read in the lock's field. -/
def inF (a : Fq) : F := a.val
theorem inF_cast (n : ℕ) : inF (n : Fq) = (n : F) := by
  rw [inF, ZMod.val_natCast]
  exact Lock.root.cast (Nat.mod_modEq _ _)
theorem inF_add (a b : Fq) : inF (a + b) = inF a + inF b := by
  rw [inF, inF, inF, ZMod.val_add, ← Nat.cast_add]
  exact Lock.root.cast (Nat.mod_modEq _ _)
theorem inF_mul (a b : Fq) : inF (a * b) = inF a * inF b := by
  rw [inF, inF, inF, ZMod.val_mul, ← Nat.cast_mul]
  exact Lock.root.cast (Nat.mod_modEq _ _)
omit [Lock] in
/-- At a point of the base, one weight is 1 and the others are 0. -/
theorem lagrange_at {B : List ℕ} (hB : s.Rising B) (hs : s.Ok) {k j : ℕ} (hk : k < B.length) (hj : j < B.length) :
    (lagrange (points B) B[k]!)[j]! = if j = k then 1 else 0 := by
  have hp : ∀ i < B.length, (points B)[i]! = (B[i]! : Fq) := fun i hi => by simp [points, hi]
  have hl : (points B).length = B.length := List.length_map _
  have hq : ∀ i < B.length, B[i]! < q := fun i hi => by
    have := (hB.2 _ (Refine.QuorumLock.get_mem hi)).2
    have := hs.2
    rw [Refine.RangeKeys.q_val]; omega
  rw [lagrange, hl, Refine.RangeKeys.range_map_get _ hj]
  split_ifs with e
  · subst e
    rw [hp j hj]
    refine mul_inv_cancel₀ (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
    rw [Finset.mem_range] at h2
    rw [hp i h2, sub_ne_zero, Ne, Refine.RangeKeys.cast_inj (hq j hj) (hq i h2), getElem!_pos B j hj, getElem!_pos B i h2,
      List.Nodup.getElem_inj_iff (hB.1.imp ne_of_lt)]
    exact h1.symm
  · rw [Finset.prod_eq_zero (i := k) (Finset.mem_erase.2 ⟨Ne.symm e, Finset.mem_range.2 hk⟩) (by rw [hp k hk, sub_self]), zero_mul]
/-- At a point of the base, the weights pick the value at that point. -/
theorem carry_at (v : List F) {B : List ℕ} (hB : s.Rising B) (hs : s.Ok) {k : ℕ} (hk : k < B.length) :
    carry v (lagrange (points B) B[k]!) = v[k]! := by
  have hl : (lagrange (points B) B[k]!).length = B.length := by simp [points]
  rw [carry, hl, Finset.sum_eq_single k]
  · rw [lagrange_at hB hs hk hk, if_pos rfl, ZMod.val_one, Nat.cast_one, mul_one]
  · intro j hj e
    rw [lagrange_at hB hs hk (Finset.mem_range.1 hj), if_neg e, ZMod.val_zero, Nat.cast_zero, mul_zero]
  · exact fun h => (h (Finset.mem_range.2 hk)).elim

end Refine.Freshet
