import Refine.Graupel.Statement.Bytes
/-! # Packed vectors -/
noncomputable section
namespace Refine.Graupel
open Common Rust

theorem le_add (a b k : ℕ) : le (a + b) k = le a k ++ le b (k / 256 ^ a) := by
  simp only [le, List.range_add, List.map_append, List.map_map, Function.comp_def, pow_add, Nat.div_div_eq_div_mul]
theorem le_number (x : Bytes) : le x.length (number x) = x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    rw [List.length_cons, le_succ, number_cons, show (a.val + 256 * number x) / 256 = number x by omega, ih]
    congr 1; ext; simp
theorem le_congr {n a b : ℕ} (h : a % 256 ^ n = b % 256 ^ n) : le n a = le n b := by
  rw [← le_number (le n a), ← le_number (le n b), number_le, number_le, h, le_length, le_length]
theorem le_take {n m : ℕ} (k : ℕ) (h : m ≤ n) : (le n k).take m = le m k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [le_add, List.take_left' (le_length _ _)]
theorem number_append (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := by
  simp [number, Nat.ofDigits_append]
/-- The bytes from place a on, at most n of them, as a number. -/
theorem number_part (x : Bytes) (a n : ℕ) : number ((x.drop a).take n) = number x / 256 ^ a % 256 ^ n := by
  have drop : ∀ (y : Bytes) (a : ℕ), number (y.drop a) = number y / 256 ^ a := fun y a => by
    by_cases h : a ≤ y.length
    · conv_rhs => rw [← List.take_append_drop a y, number_append, List.length_take_of_le h]
      have := number_lt (y.take a)
      rw [List.length_take_of_le h] at this
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt this, Nat.zero_add]
    · rw [List.drop_eq_nil_of_le (by omega), Nat.div_eq_of_lt
        ((number_lt y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; rfl
  rw [← drop]
  generalize x.drop a = y
  by_cases h : n ≤ y.length
  · conv_rhs => rw [← List.take_append_drop n y, number_append, List.length_take_of_le h]
    have := number_lt (y.take n)
    rw [List.length_take_of_le h] at this
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this]
  · rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt
      ((number_lt y).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-- The first n values of b bits in a number. -/
def fields (b n N : ℕ) : List ℕ := (List.range n).map fun i => N / 2 ^ (i * b) % 2 ^ b
@[simp] theorem fields_length (b n N : ℕ) : (fields b n N).length = n := by simp [fields]
theorem fields_lt {b n N x : ℕ} (h : x ∈ fields b n N) : x < 2 ^ b := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 h; exact Nat.mod_lt _ (by positivity)
theorem fields_succ (b n N : ℕ) : fields b (n + 1) N = fields b n N ++ [N / 2 ^ (n * b) % 2 ^ b] := by
  simp [fields, List.range_succ]
theorem ofDigits_fields (b n N : ℕ) : Nat.ofDigits (2 ^ b) (fields b n N) = N % 2 ^ (n * b) := by
  induction n with
  | zero => simp [fields, Nat.mod_one]
  | succ n ih =>
    rw [fields_succ, Nat.ofDigits_append, ih, fields_length, Nat.ofDigits_singleton, Nat.succ_mul, pow_add, Nat.mod_mul,
      ← pow_mul, Nat.mul_comm b n]
theorem ofDigits_lt {b : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < 2 ^ b) : Nat.ofDigits (2 ^ b) v < 2 ^ (v.length * b) := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    rw [Nat.ofDigits_cons, List.length_cons, Nat.succ_mul, pow_add]
    nlinarith
theorem fields_ofDigits {b : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < 2 ^ b) : fields b v.length (Nat.ofDigits (2 ^ b) v) = v := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have ha := h a (by simp)
    have e : Nat.ofDigits (2 ^ b) (a :: v) / 2 ^ b = Nat.ofDigits (2 ^ b) v := by
      rw [Nat.ofDigits_cons, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, Nat.zero_add]
    conv_rhs => rw [← ih fun x hx => h x (by simp [hx])]
    simp only [fields, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def]
    congr 1
    · rw [Nat.ofDigits_cons]; simp [Nat.mod_eq_of_lt ha]
    · refine List.map_congr_left fun i _ => ?_
      rw [← e, Nat.div_div_eq_div_mul, ← pow_add, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem lt_size {m x : ℕ} (h : x < m) : x < 2 ^ (m - 1).size := by have := Nat.lt_size_self (m - 1); omega
theorem size_pow (b : ℕ) : (2 ^ b - 1).size = b := by
  have := Nat.one_le_two_pow (n := b)
  refine le_antisymm (Nat.size_le.2 (by omega)) ?_
  rcases b with _ | b
  · exact Nat.zero_le _
  · exact Nat.lt_size.2 (by rw [pow_succ] at this ⊢; omega)
theorem bits_le_bytes (k : ℕ) : 2 ^ k ≤ 256 ^ ((k + 7) / 8) := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem pack_length (m : ℕ) (v : List ℕ) : (pack m v).length = (v.length * (m - 1).size + 7) / 8 := by simp [pack]
theorem number_pack {m : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < m) : number (pack m v) = Nat.ofDigits (2 ^ (m - 1).size) v := by
  rw [pack, number_le]
  exact Nat.mod_eq_of_lt ((ofDigits_lt fun x hx => lt_size (h x hx)).trans_le (bits_le_bytes _))
theorem fields_pack {m : ℕ} {v : List ℕ} (h : ∀ x ∈ v, x < m) : fields (m - 1).size v.length (number (pack m v)) = v := by
  rw [number_pack h, fields_ofDigits fun x hx => lt_size (h x hx)]
theorem pack_inj {m : ℕ} {u v : List ℕ} (hl : u.length = v.length) (hu : ∀ x ∈ u, x < m) (hv : ∀ x ∈ v, x < m)
    (h : pack m u = pack m v) : u = v := by
  rw [← fields_pack hu, h, hl, fields_pack hv]
/-- Bytes of the right length, whose filling bits are zero, are the packing of their fields. -/
theorem pack_fields {m n : ℕ} {x : Bytes} (hl : x.length = (n * (m - 1).size + 7) / 8)
    (h : number x < 2 ^ (n * (m - 1).size)) : pack m (fields (m - 1).size n (number x)) = x := by
  simp only [pack, fields_length, ofDigits_fields]
  rw [Nat.mod_eq_of_lt h, ← hl, le_number]
/-- Where the modulus is a power of two and the bits fill whole bytes, each string of the length is a packing. -/
theorem exists_pack {b n : ℕ} (x : Bytes) (h : 8 * x.length = n * b) (_hb : 0 < b) :
    ∃ v : List ℕ, v.length = n ∧ (∀ y ∈ v, y < 2 ^ b) ∧ pack (2 ^ b) v = x := by
  refine ⟨fields b n (number x), by simp, fun y hy => fields_lt hy, ?_⟩
  have := pack_fields (m := 2 ^ b) (n := n) (x := x) (by rw [size_pow]; omega)
    (by rw [size_pow, ← h, pow_mul]; exact number_lt x)
  rwa [size_pow] at this
/-- A packing whose bits fill whole bytes may go on. -/
theorem pack_append {m : ℕ} (u v : List ℕ) (h : u.length * (m - 1).size % 8 = 0) (hu : ∀ x ∈ u, x < m) :
    pack m (u ++ v) = pack m u ++ pack m v := by
  obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h
  have e : (2 ^ (m - 1).size) ^ u.length = 256 ^ c := by
    rw [← pow_mul, Nat.mul_comm, hc, pow_mul]; norm_num
  have lt := ofDigits_lt fun x hx => lt_size (hu x hx)
  rw [hc, pow_mul, show 2 ^ 8 = 256 by norm_num] at lt
  simp only [pack, List.length_append, Nat.add_mul, hc, Nat.ofDigits_append, e]
  rw [show (8 * c + v.length * (m - 1).size + 7) / 8 = c + (v.length * (m - 1).size + 7) / 8 by omega, le_add,
    show (8 * c + 7) / 8 = c by omega, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, Nat.zero_add]
  congr 1
  exact le_congr (Nat.add_mul_mod_self_left ..)
end Refine.Graupel
