import Lang.Words
/-! More lemmas on arrays: slices against one another, lists, streams, arrays filled by loops. -/
namespace Threshold.Lang
variable {a b c a0 : Vec} {i j v o n k m p L lo : Nat} {f g : Nat → Nat}

/-! Slices -/
theorem size_slice_le : (slice a o n).size ≤ n := by simp [slice]; omega
theorem size_slice_eq : (slice a o n).size = min n (a.size - o) := by simp [slice]; omega
theorem rd_slice_lt (h : j < n) : rd (slice a o n) j = rd a (o + j) := by rw [rd_slice, if_pos h]
theorem rd_splice_in (h1 : o ≤ j) (h2 : j < o + b.size) (h3 : j < a.size) : rd (splice a o b) j = rd b (j - o) := by
  rw [rd_splice, if_pos ⟨h1, h2, h3⟩]
theorem rd_splice_add (h : j < b.size) (h' : o + b.size ≤ a.size) : rd (splice a o b) (o + j) = rd b j := by
  rw [rd_splice_in (by omega) (by omega) (by omega), Nat.add_sub_cancel_left]
theorem rd_splice_out (h : j < o ∨ o + b.size ≤ j) : rd (splice a o b) j = rd a j := by rw [rd_splice, if_neg (by omega)]
/-- Two arrays of one size that agree on a range have the same slice there. -/
theorem slice_congr (hs : a.size = b.size) (h : ∀ j, j < n → rd a (o + j) = rd b (o + j)) : slice a o n = slice b o n :=
  vec_ext (by rw [size_slice_eq, size_slice_eq, hs]) fun j hj => by
    have := Nat.lt_of_lt_of_le hj size_slice_le
    rw [rd_slice_lt this, rd_slice_lt this, h j this]
theorem slice_eq (ha : o + n ≤ a.size) (hb : b.size = n) (h : ∀ j, j < n → rd a (o + j) = rd b j) : slice a o n = b :=
  vec_ext (by rw [size_slice ha, hb]) fun j hj => by rw [size_slice ha] at hj; rw [rd_slice_lt hj, h j hj]
theorem slice_splice_same (hb : b.size = n) (h : o + n ≤ a.size) : slice (splice a o b) o n = b :=
  slice_eq (by rw [size_splice]; exact h) hb fun _ hj => rd_splice_add (by omega) (by omega)
theorem slice_splice_out (h : p + n ≤ o ∨ o + b.size ≤ p) : slice (splice a o b) p n = slice a p n :=
  slice_congr size_splice fun _ _ => rd_splice_out (by omega)
theorem slice_splice_in (h1 : o ≤ p) (h2 : p + n ≤ o + b.size) (h3 : o + b.size ≤ a.size) :
    slice (splice a o b) p n = slice b (p - o) n :=
  slice_eq (by rw [size_splice]; omega) (size_slice (by omega)) fun j hj => by
    rw [rd_splice_in (by omega) (by omega) (by omega), rd_slice_lt hj]; congr 1; omega
/-- Rows of length n. -/
theorem slice_splice_row (hb : b.size = n) (h : i ≠ j) : slice (splice a (n * i) b) (n * j) n = slice a (n * j) n := by
  apply slice_splice_out
  rcases Nat.lt_or_gt_of_ne h with h | h
  · right; rw [hb, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
  · left; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h
theorem slice_slice (h : p + m ≤ n) : slice (slice a o n) p m = slice a (o + p) m :=
  vec_ext (by rw [size_slice_eq, size_slice_eq, size_slice_eq]; omega) fun j hj => by
    have := Nat.lt_of_lt_of_le hj size_slice_le
    rw [rd_slice_lt this, rd_slice_lt this, rd_slice_lt (by omega), Nat.add_assoc]
theorem slice_wr_out (h : i < o ∨ o + n ≤ i) : slice (wr a i v) o n = slice a o n :=
  slice_congr size_wr fun _ _ => rd_wr_ne (by omega)
theorem slice_wr_in (h1 : o ≤ i) (h2 : i < o + n) : slice (wr a i v) o n = wr (slice a o n) (i - o) v :=
  vec_ext (by rw [size_wr, size_slice_eq, size_slice_eq, size_wr]) fun j hj => by
    have := Nat.lt_of_lt_of_le hj size_slice_le
    rw [rd_slice_lt this, rd_wr, rd_wr, rd_slice_lt this, size_slice_eq]
    by_cases h : o + j = i ∧ i < a.size
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
theorem slice_zeros (h : o + n ≤ m) : slice (zeros m) o n = zeros n :=
  slice_eq (by rw [size_zeros]; exact h) size_zeros fun _ _ => by rw [rd_zeros, rd_zeros]
theorem slice_zero : slice a o 0 = #[] := Array.eq_empty_of_size_eq_zero (Nat.le_zero.mp size_slice_le)
theorem splice_slice : splice a o (slice a o n) = a :=
  vec_ext size_splice fun j _ => by
    rw [rd_splice]; split
    · rename_i h; rw [rd_slice_lt (by have := size_slice_le (a := a) (o := o) (n := n); omega)]; congr 1; omega
    · rfl
theorem splice_splice_same (h : b.size = c.size) : splice (splice a o b) o c = splice a o c :=
  vec_ext (by simp) fun j _ => by
    rw [rd_splice, rd_splice, rd_splice, size_splice]
    by_cases h' : o ≤ j ∧ j < o + c.size ∧ j < a.size
    · rw [if_pos h', if_pos h']
    · rw [if_neg h', if_neg h', if_neg (by omega)]
theorem wr_rd : wr a i (rd a i) = a := vec_ext size_wr fun j _ => by
  rw [rd_wr]; split
  · rename_i h; rw [h.1]
  · rfl
theorem wr_wr {u : Nat} : wr (wr a i u) i v = wr a i v := vec_ext (by simp) fun j _ => by
  rw [rd_wr, rd_wr, rd_wr, size_wr]; split <;> simp [*]

/-! Lists -/
theorem length_toList' : a.toList.length = a.size := by simp
theorem toList_zeros : (zeros n).toList = List.replicate n 0 := by simp [zeros]
theorem toList_slice_map (h : o + n ≤ a.size) : (slice a o n).toList = (List.range n).map fun j => rd a (o + j) := by
  rw [toList_eq_map (size_slice h)]
  exact List.map_congr_left fun j hj => rd_slice_lt (List.mem_range.mp hj)
theorem toList_slice_add : (slice a o (n + m)).toList = (slice a o n).toList ++ (slice a (o + n) m).toList := by
  rw [toList_slice, toList_slice, toList_slice, List.take_add, List.drop_drop]
theorem toList_slice_zero : (slice a 0 n).toList = a.toList.take n := by rw [toList_slice, List.drop_zero]
theorem toList_split (h : a.size = n + m) : a.toList = (slice a 0 n).toList ++ (slice a n m).toList := by
  have := toList_slice_add (a := a) (o := 0) (n := n) (m := m)
  rwa [slice_all h, Nat.zero_add] at this
theorem toList_of_rd {l : List Nat} (h : a.size = l.length) (h' : ∀ i, i < a.size → rd a i = l.getD i 0) : a.toList = l := by
  rw [vec_ext (a := a) (b := l.toArray) (by simpa using h) fun i hi => by rw [h' i hi, rd_toArray]]
theorem toList_splice (h : o + b.size ≤ a.size) :
    (splice a o b).toList = a.toList.take o ++ b.toList ++ a.toList.drop (o + b.size) := by
  have e1 : (splice a o b).size = o + b.size + (a.size - (o + b.size)) := by rw [size_splice]; omega
  rw [toList_split e1, toList_slice_add, Nat.zero_add, slice_splice_out (Or.inl (by omega)), slice_splice_same rfl h,
    slice_splice_out (Or.inr (Nat.le_refl _)), toList_slice_zero, toList_slice, List.take_of_length_le (l := List.drop _ _) (by simp)]
theorem rd_of_toList {l : List Nat} (h : a.toList = l) : rd a i = l.getD i 0 := by rw [← h, getD_toList]
theorem size_of_toList {l : List Nat} (h : a.toList = l) : a.size = l.length := by rw [← h]; simp
theorem Bnd.mem (h : Bnd a L) {x : Nat} (hx : x ∈ a.toList) : x < L := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < a.size := by simpa using hi
  have := h i
  rwa [rd_of_lt hi'] at this
@[simp] theorem cat_nil : cat [] = [] := rfl
theorem cat_cons {bs : List Vec} : cat (b :: bs) = b.toList ++ cat bs := by cases bs <;> simp [cat]
theorem cat_eq (bs : List Vec) : cat bs = bs.flatMap (·.toList) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [cat_cons, ih, List.flatMap_cons]

/-! Streams -/
theorem getD_bytes (y : Chunk) (h : i < 64) : y.bytes.getD i 0 = (y ⟨i, h⟩).val := by
  simp [Chunk.bytes, List.getD_eq_getElem?_getD, h]
theorem length_chunkBytes (F : Nat → Chunk) (m : Nat) : ((List.range m).flatMap fun j => (F j).bytes).length = 64 * m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [length_bytes]; omega
theorem getD_chunkBytes (F : Nat → Chunk) (m : Nat) (h : i < 64 * m) :
    ((List.range m).flatMap fun j => (F j).bytes).getD i 0 = (F (i / 64) ⟨i % 64, Nat.mod_lt _ (by omega)⟩).val := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases hi : i < 64 * m
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [length_chunkBytes]; exact hi), ← List.getD_eq_getElem?_getD, ih hi]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [length_chunkBytes]; omega), length_chunkBytes,
        ← List.getD_eq_getElem?_getD, List.flatMap_singleton, getD_bytes _ (show i - 64 * m < 64 by omega)]
      have e1 : i / 64 = m := by omega
      have e2 : i - 64 * m = i % 64 := by omega
      simp only [e1, e2]
variable {O : Oracle} {d : Dom} {x : Bytes}
/-- Byte i of a stream. -/
def byteAt (O : Oracle) (d : Dom) (x : Bytes) (i : Nat) : Nat := (O (d, x, i / 64) ⟨i % 64, Nat.mod_lt _ (by omega)⟩).val
theorem byteAt_lt : byteAt O d x i < 256 := Fin.isLt _
theorem getD_stream (h : i < n) : (stream O d x n).getD i 0 = byteAt O d x i := by
  rw [stream, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h, ← List.getD_eq_getElem?_getD]
  exact getD_chunkBytes (fun j => O (d, x, j)) _ (by omega)
theorem stream_eq_map : stream O d x n = (List.range n).map (byteAt O d x) := by
  apply List.ext_getElem (by simp [length_stream])
  intro i h1 h2
  have := getD_stream (O := O) (d := d) (x := x) (show i < n by simpa using h2)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1] at this
  simpa using this
theorem take_stream (h : m ≤ n) : (stream O d x n).take m = stream O d x m := by
  rw [stream_eq_map, stream_eq_map, ← List.map_take, List.take_range, Nat.min_eq_left h]
theorem rd_of_stream (h : a.toList = stream O d x n) (hi : i < n) : rd a i = byteAt O d x i := by
  rw [rd_of_toList h, getD_stream hi]

/-! Arrays described by functions -/
/-- a has n entries, given by f. -/
def Is (a : Vec) (n : Nat) (f : Nat → Nat) : Prop := a.size = n ∧ ∀ k, k < n → rd a k = f k
theorem Is.self (h : a.size = n) : Is a n (rd a) := ⟨h, fun _ _ => rfl⟩
theorem Is.congr (h : Is a n f) (hf : ∀ k, k < n → f k = g k) : Is a n g := ⟨h.1, fun k hk => (h.2 k hk).trans (hf k hk)⟩
theorem Is.eq (h : Is a n f) (h' : Is b n f) : a = b :=
  vec_ext (h.1.trans h'.1.symm) fun k hk => (h.2 k (h.1 ▸ hk)).trans (h'.2 k (h.1 ▸ hk)).symm
theorem Is.toList (h : Is a n f) : a.toList = (List.range n).map f := by
  rw [toList_eq_map h.1]; exact List.map_congr_left fun k hk => h.2 k (List.mem_range.mp hk)
theorem Is.of_toList (h : a.toList = (List.range n).map f) : Is a n f :=
  ⟨by simpa using size_of_toList h, fun k hk => by rw [rd_of_toList h]; simp [List.getD_eq_getElem?_getD, hk]⟩
theorem Is.bnd (h : Is a n f) (hL : 0 < L) (hf : ∀ k, k < n → f k < L) : Bnd a L :=
  Bnd.of_lt hL fun k hk => by rw [h.2 k (h.1 ▸ hk)]; exact hf k (h.1 ▸ hk)
theorem Is.slice (h : Is a n f) (hm : o + m ≤ n) : Is (slice a o m) m fun j => f (o + j) :=
  ⟨size_slice (h.1 ▸ hm), fun j hj => by rw [rd_slice_lt hj, h.2 _ (by omega)]⟩
theorem Is.zeros : Is (zeros n) n fun _ => 0 := ⟨size_zeros, fun _ _ => rd_zeros⟩

/-- a holds f on the places of P and is a0 elsewhere. -/
def Patch (a a0 : Vec) (f : Nat → Nat) (P : Nat → Prop) : Prop := ∀ j, (P j → rd a j = f j) ∧ (¬P j → rd a j = rd a0 j)
section
variable {P P' : Nat → Prop}
theorem Patch.start (h : ∀ j, ¬P j) : Patch a a f P := fun j => ⟨fun hj => absurd hj (h j), fun _ => rfl⟩
theorem Patch.on (h : Patch a a0 f P) (hj : P j) : rd a j = f j := (h j).1 hj
theorem Patch.off (h : Patch a a0 f P) (hj : ¬P j) : rd a j = rd a0 j := (h j).2 hj
theorem Patch.wr (h : Patch a a0 f P) (hi : i < a.size) (hv : v = f i) (hP : ∀ j, P' j ↔ P j ∨ j = i) : Patch (wr a i v) a0 f P' :=
  fun j => by
    by_cases e : j = i
    · subst e; exact ⟨fun _ => by rw [rd_wr_same hi, hv], fun hj => absurd ((hP j).2 (Or.inr rfl)) hj⟩
    · rw [rd_wr_ne e]
      exact ⟨fun hj => h.on (((hP j).1 hj).resolve_right e), fun hj => h.off fun e' => hj ((hP j).2 (Or.inl e'))⟩
theorem Patch.splice (h : Patch a a0 f P) (hb : b.size = n) (ho : o + n ≤ a.size) (hv : ∀ j, j < n → rd b j = f (o + j))
    (hP : ∀ j, P' j ↔ P j ∨ (o ≤ j ∧ j < o + n)) : Patch (splice a o b) a0 f P' := fun j => by
  by_cases e : o ≤ j ∧ j < o + n
  · refine ⟨fun _ => ?_, fun hj => absurd ((hP j).2 (Or.inr e)) hj⟩
    rw [rd_splice_in e.1 (by omega) (by omega), hv _ (by omega)]; congr 1; omega
  · rw [rd_splice_out (by omega)]
    exact ⟨fun hj => h.on (((hP j).1 hj).resolve_right e), fun hj => h.off fun e' => hj ((hP j).2 (Or.inl e'))⟩
theorem Patch.is (h : Patch a a0 f P) (hn : a.size = n) (hP : ∀ j, j < n → P j) : Is a n f := ⟨hn, fun j hj => h.on (hP j hj)⟩
theorem Patch.bnd (h : Patch a a0 f P) (h0 : Bnd a0 L) (hf : ∀ j, P j → f j < L) : Bnd a L := fun j => by
  by_cases hj : P j
  · rw [h.on hj]; exact hf j hj
  · rw [h.off hj]; exact h0 j
end

/-- a holds f on the places below k and is a0 from k on: the invariant of a loop that writes a[k] := f k. -/
def Fill (a a0 : Vec) (f : Nat → Nat) (k : Nat) : Prop := Patch a a0 f (· < k)
theorem Fill.start : Fill a a f 0 := Patch.start fun _ => Nat.not_lt_zero _
theorem Fill.on (h : Fill a a0 f k) (hj : j < k) : rd a j = f j := Patch.on h hj
theorem Fill.off (h : Fill a a0 f k) (hj : k ≤ j) : rd a j = rd a0 j := Patch.off h (by omega)
theorem Fill.here (h : Fill a a0 f k) : rd a k = rd a0 k := h.off (Nat.le_refl _)
theorem Fill.wr (h : Fill a a0 f k) (hk : k < a.size) (hv : v = f k) : Fill (wr a k v) a0 f (k + 1) :=
  Patch.wr h hk hv fun _ => by omega
theorem Fill.splice (h : Fill a a0 f k) (hb : b.size = n) (hk : k + n ≤ a.size) (hv : ∀ j, j < n → rd b j = f (k + j)) :
    Fill (splice a k b) a0 f (k + n) := Patch.splice h hb hk hv fun _ => by omega
/-- Rows of length n. -/
theorem Fill.row (h : Fill a a0 f (n * k)) (hb : b.size = n) (hk : n * k + n ≤ a.size) (hv : ∀ j, j < n → rd b j = f (n * k + j)) :
    Fill (Lang.splice a (n * k) b) a0 f (n * (k + 1)) := by rw [Nat.mul_succ]; exact h.splice hb hk hv
theorem Fill.slice (h : Fill a a0 f k) (hs : a.size = a0.size) (ho : k ≤ o) : slice a o n = slice a0 o n :=
  slice_congr hs fun _ _ => h.off (by omega)
theorem Fill.is (h : Fill a a0 f n) (hn : a.size = n) : Is a n f := Patch.is h hn fun _ hj => hj
theorem Fill.bnd (h : Fill a a0 f k) (h0 : Bnd a0 L) (hf : ∀ j, j < k → f j < L) : Bnd a L := Patch.bnd h h0 hf
theorem Fill.cast (h : Fill a a0 f k) (e : k = m) : Fill a a0 f m := e ▸ h

/-! Folds over ranges -/
theorem foldl_range_succ {β : Type} (F : β → Nat → β) (z : β) (n : Nat) :
    (List.range (n + 1)).foldl F z = F ((List.range n).foldl F z) n := by rw [List.range_succ, List.foldl_append]; rfl
theorem sum_range_succ (f : Nat → Nat) (n : Nat) : ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]; simp
theorem sum_range_le (h : ∀ k, k < n → f k ≤ L) : ((List.range n).map f).sum ≤ n * L := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, Nat.succ_mul]; exact Nat.add_le_add (ih fun k hk => h k (by omega)) (h n (by omega))
theorem flatMap_range_succ {β : Type} (F : Nat → List β) (n : Nat) :
    (List.range (n + 1)).flatMap F = (List.range n).flatMap F ++ F n := by rw [List.range_succ, List.flatMap_append]; simp
theorem forall_lt_succ' {P : Nat → Prop} : (∀ j, j < n + 1 → P j) ↔ (∀ j, j < n → P j) ∧ P n :=
  ⟨fun h => ⟨fun j hj => h j (by omega), h n (by omega)⟩, fun h j hj => by
    by_cases e : j = n
    · exact e ▸ h.2
    · exact h.1 j (by omega)⟩

end Threshold.Lang
