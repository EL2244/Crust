import Lang.LogicDef
/-! Lemmas on arrays, bounds, bits and signed words. -/
namespace Threshold.Lang
variable {a b : Vec} {i j v o n k L : Nat}

@[simp] theorem size_wr : (wr a i v).size = a.size := by simp [wr]
@[simp] theorem size_zeros : (zeros n).size = n := by simp [zeros]
theorem rd_eq : rd a i = a[i]?.getD 0 := by simp [rd, Array.getD_eq_getD_getElem?]
theorem rd_wr : rd (wr a i v) j = if j = i ∧ i < a.size then v else rd a j := by
  simp only [rd_eq, wr, Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases h' : i < a.size <;> simp [h']
  · have : ¬ j = i := fun e => h e.symm
    simp [h, this]
theorem size_fold (f g : Nat → Nat) (l : List Nat) (a : Vec) : (l.foldl (fun a i => wr a (f i) (g i)) a).size = a.size := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [List.foldl_cons, ih]
@[simp] theorem size_splice : (splice a o b).size = a.size := size_fold _ _ _ _
theorem size_slice (h : o + n ≤ a.size) : (slice a o n).size = n := by simp [slice]; omega
theorem rd_wr_same (h : i < a.size) : rd (wr a i v) i = v := by simp [rd_wr, h]
theorem rd_wr_ne (h : j ≠ i) : rd (wr a i v) j = rd a j := by simp [rd_wr, h]
@[simp] theorem rd_zeros : rd (zeros n) i = 0 := by
  simp only [rd_eq, zeros, Array.getElem?_replicate]; split <;> rfl
theorem rd_of_le (h : a.size ≤ i) : rd a i = 0 := by simp [rd_eq, Array.getElem?_eq_none h]
theorem rd_slice : rd (slice a o n) j = if j < n then rd a (o + j) else 0 := by
  simp only [rd_eq, slice, Array.getElem?_extract]
  by_cases h : j < n
  · simp only [h, if_true]
    split
    · rfl
    · rw [Array.getElem?_eq_none (by omega)]
  · simp only [h, if_false]
    rw [if_neg (by omega)]; rfl
theorem rd_fold (g : Nat → Nat) (m : Nat) : rd ((List.range m).foldl (fun a i => wr a (o + i) (g i)) a) j =
    if o ≤ j ∧ j < o + m ∧ j < a.size then g (j - o) else rd a j := by
  induction m with
  | zero => rw [if_neg (by omega)]; rfl
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, rd_wr, size_fold, ih]
    by_cases h : j = o + m
    · subst h
      by_cases h' : o + m < a.size
      · rw [if_pos ⟨rfl, h'⟩, if_pos (by omega), Nat.add_sub_cancel_left]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (fun e => h e.1)]
      by_cases h' : o ≤ j ∧ j < o + m ∧ j < a.size
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]
theorem rd_splice : rd (splice a o b) j = if o ≤ j ∧ j < o + b.size ∧ j < a.size then rd b (j - o) else rd a j :=
  rd_fold _ _
theorem rd_of_lt (h : i < a.size) : rd a i = a[i] := by simp [rd_eq, Array.getElem?_eq_getElem h]
theorem vec_ext (h : a.size = b.size) (h' : ∀ i, i < a.size → rd a i = rd b i) : a = b := by
  apply Array.ext h
  intro i h1 h2
  rw [← rd_of_lt h1, ← rd_of_lt h2]; exact h' i h1
theorem slice_all (h : a.size = n) : slice a 0 n = a :=
  vec_ext (by rw [size_slice (by omega), h]) fun i hi => by
    rw [size_slice (by omega)] at hi; rw [rd_slice, if_pos hi, Nat.zero_add]
theorem splice_all (ha : a.size = n) (hb : b.size = n) : splice a 0 b = b :=
  vec_ext (by rw [size_splice, ha, hb]) fun i hi => by
    rw [size_splice] at hi; rw [rd_splice, if_pos (by omega), Nat.sub_zero]
theorem getD_toList : a.toList.getD i 0 = rd a i := by simp [rd_eq, List.getD_eq_getElem?_getD]
theorem toList_eq_map (h : a.size = n) : a.toList = (List.range n).map (rd a) := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
  exact (rd_of_lt (by simpa using h1)).symm
theorem rd_toArray (l : List Nat) : rd l.toArray i = l.getD i 0 := by simp [rd_eq, List.getD_eq_getElem?_getD]
theorem toList_slice : (slice a o n).toList = (a.toList.drop o).take n := by
  simp [slice, Array.toList_extract, List.extract_eq_take_drop]

theorem Bnd.of_lt (hL : 0 < L) (h : ∀ i, i < a.size → rd a i < L) : Bnd a L := fun i => by
  by_cases hi : i < a.size
  · exact h i hi
  · rw [rd_of_le (by omega)]; exact hL
theorem Bnd.pos (h : Bnd a L) : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) (h 0)
theorem Bnd.wr (h : Bnd a L) (hv : v < L) : Bnd (wr a i v) L := fun j => by
  rw [rd_wr]; split
  · exact hv
  · exact h j
theorem Bnd.zeros (h : 0 < L) : Bnd (zeros n) L := fun _ => by rw [rd_zeros]; exact h
theorem Bnd.slice (h : Bnd a L) : Bnd (slice a o n) L := fun j => by
  rw [rd_slice]; split
  · exact h _
  · exact h.pos
theorem Bnd.splice (h : Bnd a L) (h' : Bnd b L) : Bnd (splice a o b) L := fun j => by
  rw [rd_splice]; split
  · exact h' _
  · exact h _
theorem Bnd.mono {L' : Nat} (h : Bnd a L) (h' : L ≤ L') : Bnd a L' := fun i => Nat.lt_of_lt_of_le (h i) h'
theorem Bnd.toArray {l : List Nat} (hL : 0 < L) (h : ∀ x ∈ l, x < L) : Bnd l.toArray L := Bnd.of_lt hL fun i hi => by
  rw [rd_of_lt hi]; exact h _ (by simp)
theorem Bnd.of_all (hL : 0 < L) (h : a.toList.all (· < L) = true) : Bnd a L := by
  have := Bnd.toArray (l := a.toList) hL fun x hx => of_decide_eq_true (List.all_eq_true.mp h x hx)
  simpa using this

theorem bit_le {p : Prop} [Decidable p] : bit p ≤ 1 := by unfold bit; split <;> omega
theorem bit_pos {p : Prop} [Decidable p] (h : p) : bit p = 1 := if_pos h
theorem bit_neg {p : Prop} [Decidable p] (h : ¬p) : bit p = 0 := if_neg h
@[simp] theorem bit_eq_one {p : Prop} [Decidable p] : bit p = 1 ↔ p := by unfold bit; split <;> simp [*]
@[simp] theorem bit_eq_zero {p : Prop} [Decidable p] : bit p = 0 ↔ ¬p := by unfold bit; split <;> simp [*]

/-- The integer z as a word modulo L. -/
def enc (L : Nat) (z : Int) : Nat := (z % L).toNat
theorem enc_cast {z : Int} (hL : 0 < L) : (enc L z : Int) = z % L :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
theorem enc_lt {z : Int} (hL : 0 < L) : enc L z < L := by
  have h1 := enc_cast (z := z) hL
  have h2 := Int.emod_lt_of_pos z (show (0 : Int) < L by omega)
  omega
theorem enc_add {x y : Int} (hL : 0 < L) : (enc L x + enc L y) % L = enc L (x + y) := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod, Int.natCast_add, enc_cast hL, enc_cast hL, enc_cast hL, ← Int.add_emod]
theorem enc_nonneg {z : Int} (h0 : 0 ≤ z) (h : z < L) : (enc L z : Int) = z := by
  rw [enc_cast (by omega), Int.emod_eq_of_lt h0 h]
theorem enc_nat (h : v < L) : enc L v = v := Int.natCast_inj.mp (enc_nonneg (by omega) (by omega))
end Threshold.Lang
