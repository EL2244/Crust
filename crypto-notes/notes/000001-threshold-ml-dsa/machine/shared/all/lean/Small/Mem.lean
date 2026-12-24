import Small.Ir
import Small.Call
import Lang.Arrays
/-! Facts on memory. -/
namespace Small
open Threshold Threshold.Processor
open Lang

variable {m m' : Array Nat} {a b v n k i : Nat} {l l' : List (Nat × Nat)}
@[simp] theorem size_store : (store m a v n).size = m.size := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih => rw [store, ih, size_wr]
theorem rd_store : rd (store m a v n) i = if a ≤ i ∧ i < a + n ∧ i < m.size then v / 256 ^ (i - a) % 256 else rd m i := by
  induction n generalizing m a v with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    rw [store, ih, size_wr, rd_wr]
    by_cases h : i = a
    · subst h
      rw [if_neg (by omega)]
      by_cases h' : i < m.size
      · rw [if_pos ⟨rfl, h'⟩, if_pos (by omega), Nat.sub_self, Nat.pow_zero, Nat.div_one]
      · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (fun e => h e.1) (t := v % 256)]
      by_cases h' : a ≤ i ∧ i < a + (n + 1) ∧ i < m.size
      · rw [if_pos h', if_pos (by omega), Nat.div_div_eq_div_mul, ← Nat.pow_succ', show (i - (a + 1)).succ = i - a by omega]
      · rw [if_neg h', if_neg (by omega)]
theorem rd_store_out (h : i < a ∨ a + n ≤ i) : rd (store m a v n) i = rd m i := by rw [rd_store, if_neg (by omega)]
theorem load_lt : load m a n < 2 ^ (8 * n) := by
  induction n generalizing a with
  | zero => exact Nat.one_pos
  | succ n ih =>
    have := ih (a := a + 1)
    rw [load, show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
    omega
theorem load_congr (h : ∀ j < n, rd m (a + j) % 256 = rd m' (b + j) % 256) : load m a n = load m' b n := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [load, load, ih (a := a + 1) (b := b + 1) fun j hj => by
      have := h (j + 1) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_right_comm a, Nat.add_right_comm b] at this]
    exact congrArg (· + _) (h 0 (by omega))
theorem load_same (h : ∀ i, a ≤ i → i < a + n → rd m i % 256 = rd m' i % 256) : load m a n = load m' a n :=
  load_congr fun j hj => h _ (by omega) (by omega)
theorem load_store_out (h : b + k ≤ a ∨ a + n ≤ b) : load (store m a v n) b k = load m b k :=
  load_same fun i _ _ => by rw [rd_store_out (by omega)]
theorem load_store (h : a + n ≤ m.size) : load (store m a v n) a n = v % 2 ^ (8 * n) := by
  induction n generalizing m a v with
  | zero => simp [load, Nat.mod_one]
  | succ n ih =>
    rw [load, store, rd_store_out (.inl (by omega)), rd_wr_same (by omega), ih (by rw [size_wr]; omega),
      show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, Nat.mod_mod, Nat.mod_mul]
theorem load_add : load m a (n + k) = load m a n + 2 ^ (8 * n) * load m (a + n) k := by
  induction n generalizing a with
  | zero => simp [load]
  | succ n ih =>
    rw [Nat.add_right_comm, load, load, ih, show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add, show a + 1 + n = a + (n + 1) by omega,
      Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]
theorem load_mod (h : k ≤ n) : load m a n % 2 ^ (8 * k) = load m a k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [load_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt load_lt]
theorem load_one : load m a 1 = rd m a % 256 := by simp [load]
theorem load_zero (h : ∀ i, a ≤ i → i < a + n → rd m i % 256 = 0) : load m a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [load, h a (Nat.le_refl _) (by omega), ih fun i _ _ => h i (by omega) (by omega)]
/-- Byte i of a loaded word. -/
theorem load_byte (h : i < n) : load m a n / 256 ^ i % 256 = rd m (a + i) % 256 := by
  induction i generalizing a n with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [load]; simp
  | succ i ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [load, Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (rd m a % 256 + 256 * load m (a + 1) n) / 256 = load m (a + 1) n by omega,
      ih (by omega), Nat.add_assoc, Nat.add_comm 1]

@[simp] theorem size_zeroed : (Ir.zeroed m a n).size = m.size := by
  induction n generalizing m a with
  | zero => rfl
  | succ n ih => rw [Ir.zeroed, ih, size_wr]
theorem rd_zeroed : rd (Ir.zeroed m a n) i = if a ≤ i ∧ i < a + n then 0 else rd m i := by
  induction n generalizing m a with
  | zero => rw [if_neg (by omega)]; rfl
  | succ n ih =>
    rw [Ir.zeroed, ih, rd_wr]
    by_cases h : i = a
    · subst h
      rw [if_neg (by omega), if_pos (c := i ≤ i ∧ _) (by omega)]
      split
      · rfl
      · exact rd_of_le (by omega)
    · rw [if_neg (c := i = a ∧ _) (fun e => h e.1)]
      by_cases h' : a ≤ i ∧ i < a + (n + 1)
      · rw [if_pos h', if_pos (by omega)]
      · rw [if_neg h', if_neg (by omega)]

theorem inside_iff : inside l a n = true ↔ ∃ r ∈ l, r.1 ≤ a ∧ a + n ≤ r.1 + r.2 := by simp [inside]
theorem inside_sub (h : inside l a n = true) (h1 : a ≤ b) (h2 : b + k ≤ a + n) : inside l b k = true := by
  obtain ⟨r, hr, x, y⟩ := inside_iff.1 h
  exact inside_iff.2 ⟨r, hr, by omega, by omega⟩
theorem inside_mono (h : inside l a n = true) (hl : ∀ r ∈ l, r ∈ l') : inside l' a n = true := by
  obtain ⟨r, hr, x⟩ := inside_iff.1 h
  exact inside_iff.2 ⟨r, hl r hr, x⟩
theorem inside_append : inside (l ++ l') a n = (inside l a n || inside l' a n) := by simp [inside]
theorem inside_left (h : inside l a n = true) : inside (l ++ l') a n = true := by rw [inside_append, h]; rfl
theorem inside_right (h : inside l' a n = true) : inside (l ++ l') a n = true := by rw [inside_append, h, Bool.or_true]
theorem inside_cons {r : Nat × Nat} : inside (r :: l) a n = ((decide (r.1 ≤ a) && decide (a + n ≤ r.1 + r.2)) || inside l a n) := by
  simp [inside]
theorem inside_self {r : Nat × Nat} (h : r ∈ l) : inside l r.1 r.2 = true := inside_iff.2 ⟨r, h, Nat.le_refl _, Nat.le_refl _⟩
theorem inside_le (h : inside l a n = true) (hl : ∀ r ∈ l, r.1 + r.2 ≤ k) : a + n ≤ k := by
  obtain ⟨r, hr, _, y⟩ := inside_iff.1 h
  exact Nat.le_trans y (hl r hr)
theorem apart_symm {r q : Nat × Nat} (h : apart r q) : apart q r := by unfold apart at *; omega
/-- A range inside l and a range inside l' do not meet, if no range of l meets one of l'. -/
theorem inside_apart (h : inside l a n = true) (h' : inside l' b k = true) (hl : ∀ r ∈ l, ∀ q ∈ l', apart r q) (hn : 0 < n) (hk : 0 < k) :
    a + n ≤ b ∨ b + k ≤ a := by
  obtain ⟨r, hr, x, y⟩ := inside_iff.1 h
  obtain ⟨q, hq, x', y'⟩ := inside_iff.1 h'
  have := hl r hr q hq
  unfold apart at this
  omega

theorem length_bytes' : (bytes m a n).length = n := by simp [bytes]
theorem bytes_congr (h : ∀ i, a ≤ i → i < a + n → rd m i % 256 = rd m' i % 256) : bytes m a n = bytes m' a n :=
  List.map_congr_left fun j hj => h _ (by omega) (by have := List.mem_range.1 hj; omega)
theorem bytes_getD (h : i < n) : (bytes m a n).getD i 0 = rd m (a + i) % 256 := by
  simp [bytes, List.getD_eq_getElem?_getD, h]

end Small
