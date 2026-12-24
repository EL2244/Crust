import OnLists.DsaEq
/-! Facts on lists under the encodings, for all parameter sets. -/
namespace Sig.Encode

theorem flatMap_congr' {α : Type} {L : List Nat} {f g : Nat → List α} (h : ∀ i ∈ L, f i = g i) :
    L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), ih (fun i hi => h i (by simp [hi]))]

/-- The places of the ones of a row, rising. -/
def ones (hi : Nat → Bool) : List Nat := (List.range 256).filter hi

/-- The number of ones in the first n rows. -/
def weightTo (h : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => weightTo h i + (ones (h i)).length

def setAll : Bytes → Nat → List Nat → Bytes
  | y, _, [] => y
  | y, idx, a :: l => setAll (y.set idx a) (idx + 1) l

theorem fold_eq (hi : Nat → Bool) (js : List Nat) (y : Bytes) (idx : Nat) :
    js.foldl (fun st j => if hi j then (st.1.set st.2 j, st.2 + 1) else st) (y, idx)
      = (setAll y idx (js.filter hi), idx + (js.filter hi).length) := by
  induction js generalizing y idx with
  | nil => rfl
  | cons a js ih =>
    rw [List.foldl_cons, List.filter_cons]
    by_cases h : hi a
    · simp only [h, if_true, ih, setAll, List.length_cons]; congr 1; omega
    · simp only [h, Bool.false_eq_true, if_false, ih]

def IsBytes (y : List Nat) : Prop := ∀ b ∈ y, b < 256

theorem flatMap_blocks {α : Type} (c n : Nat) (y : List α) (hl : y.length = n * c) :
    (List.range n).flatMap (fun i => (y.drop (i * c)).take c) = y := by
  induction n generalizing y with
  | zero => simp [List.eq_nil_of_length_eq_zero (by simpa using hl)]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have := ih (y.drop c) (by rw [List.length_drop, hl, Nat.succ_mul]; omega)
    rw [flatMap_congr' (g := fun i => ((y.drop c).drop (i * c)).take c) (fun i _ => by
      show (y.drop ((i + 1) * c)).take c = _
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm]), this]
    simp

theorem length_bytesToBits (v : Bytes) : (bytesToBits v).length = v.length * 8 :=
  length_flatMap_const _ _ 8 (fun _ => length_intToBits _ _)

theorem bitsToBytes_bytesToBits (v : Bytes) (hv : IsBytes v) : bitsToBytes (bytesToBits v) = v := by
  unfold bitsToBytes
  rw [length_bytesToBits, show (v.length * 8 + 7) / 8 = v.length by omega]
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ha := hv a (by simp)
    unfold bytesToBits at ih ⊢
    simp only [List.length_cons, chunks, List.flatMap_cons, List.map_cons]
    rw [List.take_left' (length_intToBits _ _), List.drop_left' (length_intToBits _ _), bitsToInt_intToBits,
      ih (fun b hb => hv b (by simp [hb])), Nat.mod_eq_of_lt ha]

theorem sum_ones (h : Nat → Nat → Bool) (n : Nat) :
    ((List.range n).map fun i => ((List.range 256).filter (h i)).length).sum = weightTo h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ (n := n), List.map_append, List.sum_append, ih]; rfl

theorem IsBytes.set {y : Bytes} (h : IsBytes y) (i : Nat) {a : Nat} (ha : a < 256) : IsBytes (y.set i a) :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (h b) fun e => e ▸ ha
theorem IsBytes.setAll {y l : Bytes} (h : IsBytes y) (hl : IsBytes l) (i : Nat) : IsBytes (setAll y i l) := by
  induction l generalizing y i with
  | nil => exact h
  | cons a l ih => exact ih (h.set i (hl a (.head _))) (fun b m => hl b (.tail _ m)) _

/-- The recursion over the rows of Algorithm 20 counts the ones, and writes bytes while there are under 256. -/
theorem rows_bytes {h : Nat → Nat → Bool} {y : Nat → Bytes × Nat} {n ω : Nat} (h0 : y 0 = (.replicate n 0, 0))
    (hs : ∀ i, y (i + 1) = ((packRow (h i) (y i)).1.set (ω + i) (packRow (h i) (y i)).2, (packRow (h i) (y i)).2)) (i : Nat) :
    (y i).2 = weightTo h i ∧ (weightTo h i < 256 → IsBytes (y i).1) := by
  induction i with
  | zero => rw [h0]; exact ⟨rfl, fun _ b m => by rw [List.eq_of_mem_replicate m]; decide⟩
  | succ i ih =>
    have e : packRow (h i) (y i) = (setAll (y i).1 (weightTo h i) (ones (h i)), weightTo h (i + 1)) := by
      rw [packRow, show y i = ((y i).1, weightTo h i) by rw [← ih.1], fold_eq]; rfl
    rw [hs, e]
    exact ⟨rfl, fun w => ((ih.2 (Nat.lt_of_le_of_lt (Nat.le_add_right ..) w)).setAll
      (fun b m => List.mem_range.1 (List.mem_filter.1 m).1) _).set _ w⟩

theorem simpleBitPack_mod (c : Nat) (w : Nat → Nat) : simpleBitPack c (fun j => w j % 2 ^ c) = simpleBitPack c w := by
  simp only [simpleBitPack, OnLists.intToBits_eq]
  exact congrArg _ (flatMap_congr' fun j _ => congrArg _ (List.map_congr_left fun t m => by simp [List.mem_range.1 m]))
end Sig.Encode
