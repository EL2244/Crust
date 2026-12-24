import Fips204.Proof.Base
import Fips204.Proof.Number
/-! # Bits, bytes and numbers: the lemmas behind Fips204.Proof.Pack -/
namespace Fips204
open Finset Common Pack

theorem bitsToInteger_cons (a : Bool) (y : Bits) : bitsToInteger (a :: y) = a.toNat + 2 * bitsToInteger y := by
  simp [bitsToInteger]; ring
theorem bitsToInteger_append (y z : Bits) : bitsToInteger (y ++ z) = bitsToInteger y + 2 ^ y.length * bitsToInteger z := by
  induction y with
  | nil => simp [bitsToInteger]
  | cons a y ih => rw [List.cons_append, bitsToInteger_cons, bitsToInteger_cons, ih, List.length_cons, pow_succ]; ring
theorem bitsToInteger_lt (y : Bits) : bitsToInteger y < 2 ^ y.length := by
  induction y with
  | nil => simp [bitsToInteger]
  | cons a y ih => rw [bitsToInteger_cons, List.length_cons, pow_succ]; cases a <;> simp <;> omega
theorem bitsToInteger_range' (x s α : ℕ) : bitsToInteger ((List.range' s α).map fun i => x / 2 ^ i % 2 = 1) = x / 2 ^ s % 2 ^ α := by
  induction α generalizing s with
  | zero => simp [bitsToInteger, Nat.mod_one]
  | succ α ih =>
    rw [List.range'_succ, List.map_cons, bitsToInteger_cons, ih, pow_succ' 2 α, Nat.mod_mul, pow_succ 2 s, ← Nat.div_div_eq_div_mul]
    have : (x / 2 ^ s % 2 = 1) ∨ (x / 2 ^ s % 2 = 0) := by omega
    rcases this with h | h <;> simp [h]
theorem bitsToInteger_integerToBits (x α : ℕ) : bitsToInteger (integerToBits x α) = x % 2 ^ α := by
  simpa [integerToBits, List.range_eq_range'] using bitsToInteger_range' x 0 α
theorem integerToBits_length (x α : ℕ) : (integerToBits x α).length = α := by simp [integerToBits]
theorem bitsToInteger_bytesToBits (z : Bytes) : bitsToInteger (bytesToBits z) = number z := by
  induction z with
  | nil => simp [bytesToBits, bitsToInteger]
  | cons a z ih =>
    have e : bytesToBits (a :: z) = integerToBits a 8 ++ bytesToBits z := by simp [bytesToBits]
    rw [e, bitsToInteger_append, bitsToInteger_integerToBits, ih, integerToBits_length, number_cons,
      Nat.mod_eq_of_lt (by have := a.isLt; omega)]; norm_num
theorem bytesToBits_length (z : Bytes) : (bytesToBits z).length = 8 * z.length := by
  induction z with
  | nil => simp [bytesToBits]
  | cons a z ih =>
    have e : bytesToBits (a :: z) = integerToBits a 8 ++ bytesToBits z := by simp [bytesToBits]
    rw [e, List.length_append, integerToBits_length, ih, List.length_cons]; ring
theorem half (a : Bool) (n : ℕ) : (a.toNat + 2 * n) / 2 = n := by cases a <;> simp; omega
theorem bitsToInteger_drop (y : Bits) (i : ℕ) : bitsToInteger (y.drop i) = bitsToInteger y / 2 ^ i := by
  induction y generalizing i with
  | nil => simp [bitsToInteger]
  | cons a y ih =>
    cases i with
    | zero => simp
    | succ i => rw [List.drop_succ_cons, ih, bitsToInteger_cons, pow_succ', ← Nat.div_div_eq_div_mul, half]
theorem bitsToInteger_take (y : Bits) (c : ℕ) : bitsToInteger (y.take c) = bitsToInteger y % 2 ^ c := by
  induction y generalizing c with
  | nil => simp [bitsToInteger]
  | cons a y ih =>
    cases c with
    | zero => simp [bitsToInteger, Nat.mod_one]
    | succ c =>
      rw [List.take_succ_cons, bitsToInteger_cons, bitsToInteger_cons, ih, pow_succ', Nat.mod_mul, half]
      congr 1; cases a <;> simp
theorem bitsToInteger_part' (y : Bits) (i c : ℕ) : bitsToInteger (part y i c) = bitsToInteger y / 2 ^ i % 2 ^ c := by
  rw [part, bitsToInteger_take, bitsToInteger_drop]
theorem getD_bits (y : Bits) (i : ℕ) : (y.getD i false).toNat = bitsToInteger y / 2 ^ i % 2 := by
  refine Eq.trans ?_ ((bitsToInteger_part' y i 1).trans (by rw [pow_one]))
  induction y generalizing i with
  | nil => simp [part, bitsToInteger]
  | cons a y ih => cases i with
    | zero => cases a <;> simp [part, bitsToInteger]
    | succ i => simpa [part] using ih i
/-- The number of the first m digits of N in base 256. -/
theorem number_digits (N m : ℕ) : number ((List.range m).map fun j => (Fin.ofNat 256 (N / 256 ^ j) : Fin 256)) = N % 256 ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [List.range_succ, List.map_append, number_append, ih, List.length_map, List.length_range, List.map_singleton,
      number_cons, number_nil, pow_succ, Nat.mod_mul]; simp
theorem number_bitsToBytes (y : Bits) : number (bitsToBytes y) = bitsToInteger y := by
  have e : bitsToBytes y = (List.range ((y.length + 7) / 8)).map fun j => (Fin.ofNat 256 (bitsToInteger y / 256 ^ j) : Fin 256) := by
    refine (bitsToBytes_form y).trans (List.map_congr_left fun j _ => Fin.ext ?_)
    simp only [Fin.val_ofNat, bitsToInteger_part', pow256]
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (le_refl 8))]
  rw [e, number_digits, Nat.mod_eq_of_lt]
  calc bitsToInteger y < 2 ^ y.length := bitsToInteger_lt y
    _ ≤ 2 ^ (8 * ((y.length + 7) / 8)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 256 ^ ((y.length + 7) / 8) := (pow256 _).symm
theorem bitsToBytes_length (y : Bits) : (bitsToBytes y).length = (y.length + 7) / 8 := by simp [bitsToBytes]
/-- Two strings of one length with one number are equal. -/
theorem eq_of_number {x z : Bytes} (hl : x.length = z.length) (hn : number x = number z) : x = z :=
  List.ext_getElem hl fun j h1 h2 => Fin.ext (by rw [← number_byte x j h1, ← number_byte z j h2, hn])
/-- Chunks of c bits, each of l's values taken mod 2^c. -/
theorem bitsToInteger_flatMap (c : ℕ) (l : List ℕ) :
    bitsToInteger (l.flatMap (integerToBits · c)) = joined c (fun i => l.getD i 0 % 2 ^ c) l.length := by
  induction l with
  | nil => simp [bitsToInteger, joined]
  | cons a l ih =>
    rw [List.flatMap_cons, bitsToInteger_append, ih, integerToBits_length, List.length_cons, add_comm l.length 1,
      joined_add, bitsToInteger_integerToBits]
    simp [joined, Nat.add_comm 1]
theorem flatMap_length (c : ℕ) (l : List ℕ) : (l.flatMap (integerToBits · c)).length = c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [integerToBits_length] at ih ⊢; rw [ih]; ring
/-- The number whose first m digits in base 2^c are those of N. -/
theorem joined_digits (c N m : ℕ) : joined c (fun i => N / 2 ^ (c * i) % 2 ^ c) m = N % 2 ^ (c * m) := by
  induction m with
  | zero => simp [joined, Nat.mod_one]
  | succ m ih => rw [joined_succ, ih, mul_add, mul_one, pow_add, Nat.mod_mul]; ring
theorem joined_lt {c : ℕ} {v : ℕ → ℕ} (m : ℕ) (h : ∀ i < m, v i < 2 ^ c) : joined c v m < 2 ^ (c * m) := by
  induction m with
  | zero => simp [joined]
  | succ m ih =>
    have a := ih fun i hi => h i (by omega)
    have b := h m (by omega)
    rw [joined_succ, mul_add, mul_one, pow_add]
    calc joined c v m + v m * 2 ^ (c * m) < (v m + 1) * 2 ^ (c * m) := by rw [add_mul]; omega
      _ ≤ 2 ^ c * 2 ^ (c * m) := Nat.mul_le_mul_right _ b
      _ = _ := mul_comm _ _
/-- Digit i of the joined number is value i. -/
theorem joined_digit {c m i : ℕ} {v : ℕ → ℕ} (h : ∀ i < m, v i < 2 ^ c) (hi : i < m) : joined c v m / 2 ^ (c * i) % 2 ^ c = v i := by
  obtain ⟨r, rfl⟩ : ∃ r, m = i + (1 + r) := ⟨m - i - 1, by omega⟩
  rw [joined_add, joined_add, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (joined_lt i fun j hj => h j (by omega)), mul_one, zero_add, Nat.add_mul_mod_self_left]
  simpa [joined] using Nat.mod_eq_of_lt (h i hi)
/-- The bytes of 256 values f x, each in c bits. -/
def packed (c : ℕ) (f : ℤ → ℕ) (w : R) : Bytes := bitsToBytes (w.toList.flatMap fun x => integerToBits (f x) c)
theorem packed_bits (c : ℕ) (f : ℤ → ℕ) (w : R) :
    (w.toList.flatMap fun x => integerToBits (f x) c) = (w.toList.map f).flatMap (integerToBits · c) := by
  rw [List.flatMap_map]
theorem packed_length (c : ℕ) (f : ℤ → ℕ) (w : R) : (packed c f w).length = 32 * c := by
  rw [packed, bitsToBytes_length, packed_bits, flatMap_length]; simp; omega
theorem number_packed (c : ℕ) (f : ℤ → ℕ) (w : R) (g : ℕ → ℕ) (h : ∀ i : Fin 256, g i = f w[i] % 2 ^ c) :
    number (packed c f w) = joined c g 256 := by
  rw [packed, number_bitsToBytes, packed_bits, bitsToInteger_flatMap, List.length_map, Vector.length_toList]
  refine joined_congr fun i hi => ?_
  rw [h ⟨i, hi⟩]; simp [hi]
theorem packed_eq (c : ℕ) (f : ℤ → ℕ) (w : R) (h : ∀ i : Fin 256, f w[i] < 2 ^ c) :
    packed c f w = Common.bitPack c fun i : Fin 256 => f w[i] :=
  eq_bitPack _ (fun i => if hi : i < 256 then f w[i] else 0) (fun i => by simp) _ (by rw [packed_length]; omega)
    (number_packed c f w _ fun i => by simpa using (Nat.mod_eq_of_lt (h i)).symm)
theorem packed_digit (c : ℕ) (f : ℤ → ℕ) (w : R) (h : ∀ i : Fin 256, f w[i] < 2 ^ c) (i : Fin 256) :
    number (packed c f w) / 2 ^ (c * i) % 2 ^ c = f w[i] := by
  rw [number_packed c f w (fun i => if hi : i < 256 then f w[i] else 0) fun i => by simpa using (Nat.mod_eq_of_lt (h i)).symm,
    joined_digit (fun j hj => by simpa [hj] using h ⟨j, hj⟩) i.isLt]
  simp
theorem number_bitPack {n : ℕ} (c : ℕ) (v : Fin n → ℕ) : number (Common.bitPack c v) = (∑ i, v i * 2 ^ (c * i.val)) % 256 ^ (n * c / 8) := by
  rw [← number_digits, Common.bitPack, List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]; rfl
/-! ## Parts of joined lists -/
variable {α β : Type}
theorem part_append_left (x y : List α) {n : ℕ} (h : x.length = n) : part (x ++ y) 0 n = x := by simp [part, ← h]
theorem part_append_right (x y : List α) {a : ℕ} (i n : ℕ) (h : x.length = a) : part (x ++ y) (a + i) n = part y i n := by
  subst h; simp [part, List.drop_append, List.drop_eq_nil_of_le (show x.length ≤ x.length + i by omega)]
theorem part_flatMap (l : List β) (f : β → List α) (m : ℕ) (h : ∀ x, (f x).length = m) (rest : List α) (i : ℕ) (hi : i < l.length) :
    part (l.flatMap f ++ rest) (m * i) m = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases i with
    | zero => simpa using part_append_left _ _ (h a)
    | succ i => rw [mul_add, mul_one, add_comm, part_append_right _ _ _ _ (h a), ih i (by simpa using hi)]; simp
theorem length_flatMap_const (l : List β) (f : β → List α) (m : ℕ) (h : ∀ x, (f x).length = m) : (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
theorem flatMap_part (x : List α) (a m k : ℕ) : (List.range k).flatMap (fun i => part x (a + m * i) m) = part x a (m * k) := by
  induction k with
  | zero => simp [part]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, mul_add, mul_one]
    simp [part, List.take_add, List.drop_drop]
theorem number_flatMap (k m : ℕ) (f : ℕ → Bytes) (h : ∀ i < k, (f i).length = m) :
    number ((List.range k).flatMap f) = ∑ i ∈ range k, 256 ^ (m * i) * number (f i) ∧ ((List.range k).flatMap f).length = m * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, b⟩ := ih fun i hi => h i (by omega)
    rw [List.range_succ, List.flatMap_append, number_append, List.length_append, a, b, sum_range_succ]
    simp [h k (by omega), mul_add]
end Fips204
