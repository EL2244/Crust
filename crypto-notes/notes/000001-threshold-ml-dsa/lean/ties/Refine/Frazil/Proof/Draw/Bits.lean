import Refine.SeedEngine.Proof.Keys.Terms
import Rust.Std.Extra.TrailingZeros
import Rust.Std.Spec
/-! # Products over all subsets -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Proof Classical

/-- The product of f over the bits of S under n. -/
def bitsProd {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → R) (S : ℕ) : R := ∏ u ∈ Finset.range n, if S.testBit u then f u else 1
theorem bitsProd_zero {R : Type} [CommMonoid R] (n : ℕ) (f : ℕ → R) : bitsProd n f 0 = 1 := by simp [bitsProd]
theorem bitsProd_split {R : Type} [CommMonoid R] (a b : ℕ) (f : ℕ → R) (S : ℕ) :
    bitsProd (a + b) f S = bitsProd a f (S % 2 ^ a) * bitsProd b (fun u => f (a + u)) (S / 2 ^ a) := by
  rw [bitsProd, Finset.prod_range_add, bitsProd, bitsProd]
  congr 1
  · exact Finset.prod_congr rfl fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [Finset.mem_range.1 hu]
  · exact Finset.prod_congr rfl fun u _ => by rw [Nat.testBit_div_two_pow, Nat.add_comm]
theorem phi_bitsProd {R : Type} [CommRing R] (x : ℕ → R) (a : R) {n U : ℕ} (j : ℕ) (hn : n ≤ 32) (hU : U < 2 ^ n) :
    phi x a U j = bitsProd n (fun u => phi x a (2 ^ u) j) U := by
  rw [bitsProd, ← Finset.prod_filter, phi]
  have e : members U = (Finset.range n).filter fun u => U.testBit u := by
    ext u
    simp only [mem_members, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
    by_contra c
    have := Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt c)))
    simp [this] at h
  rw [e]
  refine Finset.prod_congr rfl fun u hu => ?_
  rw [phi, members_two_pow (by have := (Finset.mem_filter.1 hu).1; simp at this; omega), Finset.prod_singleton]
/-- t is the lowest bit of S. -/
def Lowest (S t : ℕ) : Prop := S.testBit t = true ∧ ∀ j < t, S.testBit j = false
theorem Lowest.clear {S t : ℕ} (h : Lowest S t) (j : ℕ) : (S &&& (S - 1)).testBit j = (S.testBit j && decide (j ≠ t)) := by
  have e : S % 2 ^ (t + 1) = 2 ^ t := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases lt_trichotomy i t with c | rfl | c
    · simp [h.2 i c, c.ne']
    · simp [h.1]
    · simp [show ¬ i < t + 1 by omega, c.ne]
  have p : 0 < 2 ^ t := Nat.two_pow_pos t
  have e1 : S - 1 = 2 ^ (t + 1) * (S / 2 ^ (t + 1)) + (2 ^ t - 1) := by have := Nat.div_add_mod S (2 ^ (t + 1)); omega
  rw [Nat.testBit_and, e1, Nat.testBit_two_pow_mul_add _ (by rw [pow_succ]; omega)]
  rcases lt_trichotomy j t with c | rfl | c
  · simp [h.2 j c]
  · simp
  · rw [if_neg (by omega), Nat.testBit_div_two_pow, show j - (t + 1) + (t + 1) = j by omega]; simp [c.ne']
theorem Lowest.prod {R : Type} [CommMonoid R] {S t n : ℕ} (h : Lowest S t) (ht : t < n) (f : ℕ → R) :
    bitsProd n f S = bitsProd n f (S &&& (S - 1)) * f t := by
  have m := Finset.mem_range.2 ht
  rw [bitsProd, bitsProd, ← Finset.mul_prod_erase _ _ m, ← Finset.mul_prod_erase _ _ m, h.clear, h.1]
  simp only [ne_eq, not_true, decide_false, Bool.and_false, Bool.false_eq_true, if_false, if_true, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun u hu => by rw [h.clear]; simp [Finset.ne_of_mem_erase hu]
theorem lowest_spec (x : Usize) {n : ℕ} (h0 : 0 < x.val) (hx : x.val < 2 ^ n) (hn : n ≤ 32) :
    core.num.Usize.trailing_zeros x ⦃ r => Lowest x.val r.val ∧ r.val < n ⦄ := by
  have hb : 32 ≤ System.Platform.numBits ∧ System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with e | e <;> omega
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0.ne'
  have up : ∀ j, x.val.testBit j = true → j < n := fun j hj => by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt c)))] at hj
    exact absurd hj (by simp)
  have hl : (List.range System.Platform.numBits).findIdx x.val.testBit < (List.range System.Platform.numBits).length :=
    List.findIdx_lt_length_of_exists ⟨i, List.mem_range.2 (by have := up i hi; omega), hi⟩
  have h1 := List.findIdx_getElem (w := hl)
  rw [List.getElem_range] at h1
  rw [core.num.Usize.trailing_zeros, spec_ok, u32_mk_val _ (by simp at hl; omega)]
  refine ⟨⟨h1, fun j hj => ?_⟩, up _ h1⟩
  simpa using List.not_of_lt_findIdx hj

theorem table_shl (i : Usize) (h : i.val < 32) : (1#usize <<< i : Result Usize) ⦃ r => r.val = 2 ^ i.val ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
  rw [Usize.size, Usize.numBits]
  exact Nat.pow_lt_pow_right (by norm_num) (by simp only [UScalarTy.numBits]; omega)
theorem table_set {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (v : α) (h : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split
  · subst j; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]

theorem fromElem_spec {T : Type} (inst : core.clone.Clone T) (x : T) (hc : inst.clone x = ok x) (n : Usize) :
    alloc.vec.from_elem inst x n ⦃ r => r.val = List.replicate n.val x ⦄ :=
  spec_mono (alloc.vec.from_elem_spec inst x n hc) fun _ h => h.1
theorem cloneArray {T : Type} {N : Usize} (inst : core.clone.Clone T) (h : ∀ x, inst.clone x = ok x) (a : Array T N) :
    core.array.CloneArray.clone inst a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun x _ => h x)
  exact e
theorem cell_spec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val _ h]
theorem at_spec {T : Type} [Inhabited T] {N : Usize} (a : Array T N) (i : Usize) (h : i.val < N.val) :
    Array.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun _ e => by rw [e, getElem!_pos]
theorem cast_set (U : U32) : (UScalar.cast .Usize U).val = U.val := by scalar_tac
/-- The weight of a set is the product of the parts for its low and its high members. -/
theorem phi_halves {R : Type} [CommRing R] (x : ℕ → R) (a : R) {n h U : ℕ} (j : ℕ) (hn : n ≤ 32) (hh : h ≤ n) (hU : U < 2 ^ n) :
    phi x a U j = bitsProd (h - 0) (fun u => phi x a (2 ^ (0 + u)) j) (U % 2 ^ h) *
      bitsProd (n - h) (fun u => phi x a (2 ^ (h + u)) j) (U / 2 ^ h) := by
  rw [phi_bitsProd x a j hn hU, show n = h + (n - h) by omega, bitsProd_split]
  simp
theorem high_lt {n h U : ℕ} (hh : h ≤ n) (hU : U < 2 ^ n) : U / 2 ^ h < 2 ^ (n - h) := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h), ← pow_add, show n - h + h = n by omega]; exact hU
/-- The number of the point of a slot. -/
theorem slot_val (t : seed_engine.keys.Terms) (s : Usize) (h : Valid t) (hs : s.val < t.slots.val) :
    seed_engine.keys.Terms.slot t s ⦃ r => r.val = if s.val = 0 then 0 else t.n.val + s.val ⦄ := by
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := h
  unfold seed_engine.keys.Terms.slot
  split
  · subst s; simp
  · have : s.val ≠ 0 := by scalar_tac
    step as ⟨i, hi⟩
    rw [UScalar.cast_val_eq, hi, if_neg this]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 8; omega)

end Refine.Frazil.Draw
