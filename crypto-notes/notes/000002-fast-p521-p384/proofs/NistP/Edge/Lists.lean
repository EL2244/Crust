import NistP.Edge.Memory
/-! # Parts of lists: `slice` and `splice` on joined pieces, bytes and words -/
namespace NistP.Edge
variable {α : Type}

theorem length_slice (c : List α) (o n : Nat) : (slice c o n).length = min n (c.length - o) := by simp [slice]
theorem length_slice_le {c : List α} {o n : Nat} (h : o + n ≤ c.length) : (slice c o n).length = n := by
  simp [slice]; omega
theorem length_splice_le {c l : List α} {o : Nat} (h : o + l.length ≤ c.length) : (splice c o l).length = c.length := by
  simp [splice]; omega
theorem length_splice (c l : List α) (o : Nat) :
    (splice c o l).length = min o c.length + l.length + (c.length - (o + l.length)) := by simp [splice]; omega
theorem length_words (ws : List UInt64) : (words ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w r ih => simp only [words, List.flatMap_cons, List.length_append, length_le, List.length_cons] at ih ⊢; omega
theorem length_parts (v : Val) : (parts v).length = 8 := rfl

theorem slice_all {c : List α} {o n : Nat} (h0 : o = 0) (h : n = c.length) : slice c o n = c := by simp [slice, h0, h]
theorem slice_none {c : List α} {o n : Nat} (h : n = 0) : slice c o n = [] := by simp [slice, h]
theorem slice_left {a b : List α} {o n : Nat} (h : o + n ≤ a.length) : slice (a ++ b) o n = slice a o n := by
  simp only [slice]; rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
theorem slice_right {a b : List α} {o n : Nat} (h : a.length ≤ o) : slice (a ++ b) o n = slice b (o - a.length) n := by
  simp only [slice]; rw [List.drop_append, List.drop_of_length_le h, List.nil_append]
theorem slice_both {a b : List α} {o n : Nat} (h : o ≤ a.length) (k : a.length ≤ o + n) :
    slice (a ++ b) o n = slice a o (a.length - o) ++ slice b 0 (o + n - a.length) := by
  simp only [slice]
  rw [List.drop_append_of_le_length h, List.take_append, List.take_of_length_le (by simp; omega),
    List.take_of_length_le (l := List.drop o a) (by simp)]
  simp only [List.length_drop, List.drop_zero]; congr 2; omega
theorem slice_bytes (l : Bytes) (o n : Nat) : slice (bytes l) o n = bytes (slice l o n) := by
  simp [slice, bytes, List.map_take, List.map_drop]
theorem slice_replicate {k o n : Nat} {x : α} (h : o + n ≤ k) : slice (List.replicate k x) o n = List.replicate n x := by
  simp [slice]; omega
theorem slice_slice {c : List α} {o n o' n' : Nat} (h : o' + n' ≤ n) : slice (slice c o n) o' n' = slice c (o + o') n' := by
  simp only [slice, List.drop_take, List.take_take, List.drop_drop]; congr 1; omega
theorem slice_cons_succ (x : α) (r : List α) (o n : Nat) : slice (x :: r) (o + 1) n = slice r o n := rfl
theorem slice_cons_zero (x : α) (r : List α) (n : Nat) : slice (x :: r) 0 (n + 1) = x :: slice r 0 n := rfl
theorem slice_one {l : Bytes} {o : Nat} (h : o < l.length) : slice l o 1 = [l.getD o 0] := by
  simp [slice, List.getD_eq_getElem?_getD, h, List.take_one, List.head?_drop]
theorem slice_read (m : Mem) (p : Ptr) {k o n : Nat} (h : o + n ≤ k) :
    slice (m.read p k) o n = m.read { p with off := p.off + o } n := by
  rw [Mem.read_in m p { p with off := p.off + o } n k rfl (by simp) (by simp; omega)]; simp
theorem slice_add (c : List α) (o n k : Nat) : slice c o (n + k) = slice c o n ++ slice c (o + n) k := by
  simp only [slice, List.take_add, List.drop_drop]

theorem splice_all {c l : List α} {o : Nat} (h0 : o = 0) (h : l.length = c.length) : splice c o l = l := by
  simp [splice, h0, h]
theorem splice_nil (c : List α) (o : Nat) : splice c o [] = c := by simp [splice]
theorem splice_left {a b l : List α} {o : Nat} (h : o + l.length ≤ a.length) : splice (a ++ b) o l = splice a o l ++ b := by
  simp only [splice]; rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length h]; simp
theorem splice_right {a b l : List α} {o : Nat} (h : a.length ≤ o) : splice (a ++ b) o l = a ++ splice b (o - a.length) l := by
  simp only [splice]
  rw [List.take_append, List.take_of_length_le h, List.drop_append, List.drop_of_length_le (by omega)]
  simp only [List.append_assoc, List.nil_append]; congr 4; omega
theorem splice_bytes (c l : Bytes) (o : Nat) : splice (bytes c) o (bytes l) = bytes (splice c o l) := by
  simp [splice, bytes, List.map_take, List.map_drop]
theorem splice_open (c l : List α) (o : Nat) :
    splice c o l = slice c 0 o ++ (l ++ slice c (o + l.length) (c.length - (o + l.length))) := by
  simp only [splice, slice, List.drop_zero, List.append_assoc]; rw [List.take_of_length_le (l := List.drop _ c) (by simp)]
theorem splice_both {a b l : List α} {o : Nat} (_h : o < a.length) (_k : a.length < o + l.length) :
    splice (a ++ b) o l = slice (a ++ b) 0 o ++ (l ++ slice (a ++ b) (o + l.length) ((a ++ b).length - (o + l.length))) :=
  splice_open ..
theorem splice_replicate {k o : Nat} {x : α} {l : List α} (h : o + l.length ≤ k) :
    splice (List.replicate k x) o l = List.replicate o x ++ (l ++ List.replicate (k - (o + l.length)) x) := by
  simp [splice]; omega
theorem splice_one {c : List α} {o : Nat} {x : α} (h : o < c.length) : splice c o [x] = c.set o x := by
  simp [splice, List.set_eq_take_append_cons_drop, h]
theorem slice_splice_in {c l : List α} {o o' n : Nat} (h0 : o + l.length ≤ c.length) (h1 : o ≤ o') (h2 : o' + n ≤ o + l.length) :
    slice (splice c o l) o' n = slice l (o' - o) n := by
  have e : (slice c 0 o).length = o := length_slice_le (by omega)
  rw [splice_open, slice_right (by omega), slice_left (by omega), e]
theorem slice_splice_apart {c l : List α} {o o' n : Nat} (h0 : o + l.length ≤ c.length) (h : o' + n ≤ o ∨ o + l.length ≤ o') :
    slice (splice c o l) o' n = slice c o' n := by
  have e : (slice c 0 o).length = o := length_slice_le (by omega)
  rcases h with h | h
  · rw [splice_open, slice_left (by omega), slice_slice h, Nat.zero_add]
  · rw [splice_open, slice_right (by omega), slice_right (by omega), e]
    simp only [slice, List.drop_take, List.take_take, List.drop_drop]
    rw [show o + l.length + (o' - o - l.length) = o' by omega, ← List.take_take, List.take_of_length_le (l := List.drop o' c) (by simp; omega)]

theorem bytes_append (a b : Bytes) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]
theorem bytes_join (a b : Bytes) : bytes a ++ bytes b = bytes (a ++ b) := (bytes_append a b).symm
theorem bytes_join' (a b : Bytes) (r : List Cell) : bytes a ++ (bytes b ++ r) = bytes (a ++ b) ++ r := by
  rw [bytes_append, List.append_assoc]
theorem splice_cons (x : α) (r l : List α) (o : Nat) :
    splice (x :: r) o l = slice (x :: r) 0 o ++ (l ++ slice (x :: r) (o + l.length) ((x :: r).length - (o + l.length))) := splice_open ..
theorem bytes_nil : bytes [] = [] := rfl
theorem bytes_cons (a : UInt8) (b : Bytes) : bytes (a :: b) = .byte a :: bytes b := rfl
theorem bytes_replicate (n : Nat) (x : UInt8) : bytes (List.replicate n x) = List.replicate n (.byte x) := by simp [bytes]
theorem bytes_inj {a b : Bytes} (h : bytes a = bytes b) : a = b :=
  (List.map_inj_right fun _ _ e => Cell.byte.inj e).1 h

theorem words_append (a b : List UInt64) : words (a ++ b) = words a ++ words b := by simp [words]
theorem words_cons (a : UInt64) (b : List UInt64) : words (a :: b) = le 8 a.toNat ++ words b := rfl
theorem slice_words {ws : List UInt64} {o : Nat} (h : o % 8 = 0) (k : o / 8 < ws.length) :
    slice (words ws) o 8 = le 8 (ws.getD (o / 8) 0).toNat := by
  induction ws generalizing o with
  | nil => simp at k
  | cons w r ih =>
    rw [words_cons]
    by_cases e : o = 0
    · subst e; rw [slice_left (by simp), slice_all rfl (by simp)]; rfl
    · rw [slice_right (by simp; omega), length_le, ih (by omega) (by simp at k; omega),
        show o / 8 = (o - 8) / 8 + 1 by omega, List.getD_cons_succ]
theorem le_mod (n x : Nat) : le n (x % 256 ^ n) = le n x := by
  have := le_unle (le n x); rwa [length_le, unle_le] at this
theorem splice_words {ws : List UInt64} {o x : Nat} (h : o % 8 = 0) (k : o / 8 < ws.length) :
    splice (words ws) o (le 8 x) = words (ws.set (o / 8) (UInt64.ofNat x)) := by
  induction ws generalizing o with
  | nil => simp at k
  | cons w r ih =>
    rw [words_cons]
    by_cases e : o = 0
    · subst e
      rw [splice_left (by simp), splice_all rfl (by simp)]
      show _ = le 8 (UInt64.ofNat x).toNat ++ words r
      rw [UInt64.toNat_ofNat', ← le_mod 8 x]
    · rw [splice_right (by simp; omega), length_le, ih (by omega) (by simp at k; omega),
        show o / 8 = (o - 8) / 8 + 1 by omega, List.set_cons_succ, words_cons]
theorem words_replicate (n : Nat) : words (List.replicate n 0) = List.replicate (8 * n) 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, words_cons, ih, Nat.mul_succ, Nat.add_comm, ← List.replicate_append_replicate]; rfl

theorem le_one (x : Nat) : le 1 x = [UInt8.ofNat x] := rfl
theorem unle_one (b : UInt8) : unle [b] = b.toNat := rfl
theorem unle_lt : ∀ l : Bytes, unle l < 256 ^ l.length
  | [] => by decide
  | b :: r => by have := unle_lt r; have := b.toNat_lt; simp only [unle, List.length_cons, Nat.pow_succ]; omega
theorem ofNat_mod (x : Nat) : UInt8.ofNat (x % 256) = UInt8.ofNat x := by
  apply UInt8.toNat_inj.1; simp
theorem decode_parts {v : Val} : decode (parts v) = some v := by simp [decode, parts, List.range_succ_eq_map]
theorem encode_ptr (p : Ptr) : encode 8 (.ptr p) = some (parts (.ptr p)) := rfl
theorem encode_fn (f : String) : encode 8 (.fn f) = some (parts (.fn f)) := rfl

/-- The cells may be stored in block `b - 1`. -/
def Before (b : Nat) (l : List Cell) : Prop := l.all (·.before b) = true
theorem before_bytes (b : Nat) (l : Bytes) : Before b (bytes l) := by simp [Before, bytes, Cell.before]
theorem before_nil (b : Nat) : Before b [] := rfl
theorem before_unset (b n : Nat) : Before b (List.replicate n .unset) := by simp [Before, Cell.before]
theorem before_append {b : Nat} {l k : List Cell} (h : Before b l) (h' : Before b k) : Before b (l ++ k) := by
  simp_all [Before]
theorem before_parts {b : Nat} {v : Val} (h : v.before b = true) : Before b (parts v) := by simp [Before, parts, Cell.before, h]
theorem before_ptr {b : Nat} {p : Ptr} (h : p.blk < b) : (Val.ptr p).before b = true := by simp [Val.before, h]

end NistP.Edge
