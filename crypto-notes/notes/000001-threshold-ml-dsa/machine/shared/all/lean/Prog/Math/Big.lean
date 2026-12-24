import Calls.Pack
/-! A packed string as the digits of one large number. -/
namespace Threshold.Pm
open Threshold.Spec Sig.Encode

/-- The number with the digits f 0, …, f (n - 1) in base 2^c. -/
def big (c : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => big c f n + f n * 2 ^ (n * c)

variable {c n i p a k : Nat} {f g : Nat → Nat}

theorem big_succ : big c f (n + 1) = big c f n + f n * 2 ^ (n * c) := rfl
theorem big_congr (h : ∀ i, i < n → f i = g i) : big c f n = big c g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [big_succ, big_succ, ih fun i hi => h i (by omega), h n (by omega)]
theorem big_lt (h : ∀ i, i < n → f i < 2 ^ c) : big c f n < 2 ^ (n * c) := by
  induction n with
  | zero => simp [big]
  | succ n ih =>
    have a := ih fun i hi => h i (by omega)
    have b : (f n + 1) * 2 ^ (n * c) ≤ 2 ^ c * 2 ^ (n * c) := Nat.mul_le_mul_right _ (h n (by omega))
    rw [big_succ, Nat.succ_mul n c, Nat.pow_add, Nat.mul_comm (2 ^ (n * c)) (2 ^ c)]
    rw [Nat.add_mul, Nat.one_mul] at b
    omega
/-- A bound on the accumulators. -/
theorem big_div_lt (h : ∀ i, i < n → f i < 2 ^ c) (ha : n * c ≤ a + k) : big c f n / 2 ^ a < 2 ^ k := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le (big_lt h) (Nat.pow_le_pow_right (by decide) (by omega))
theorem big_split (h : i ≤ n) : ∃ r, big c f n = big c f i + 2 ^ (i * c) * r := by
  induction n with
  | zero => exact ⟨0, by rw [Nat.le_zero.1 h]; rfl⟩
  | succ n ih =>
    by_cases e : i = n + 1
    · exact ⟨0, by rw [e]; rfl⟩
    · obtain ⟨r, hr⟩ := ih (by omega)
      have l : i * c ≤ n * c := Nat.mul_le_mul_right _ (by omega)
      refine ⟨r + f n * 2 ^ (n * c - i * c), ?_⟩
      rw [big_succ, hr, Nat.mul_add, Nat.add_assoc, Nat.mul_left_comm, ← Nat.pow_add, Nat.add_sub_cancel' l]
/-- Adding x 2^m, for a ≤ m, after the division by 2^a. -/
theorem add_div {y x m : Nat} (h : a ≤ m) : (y + x * 2 ^ m) / 2 ^ a = y / 2 ^ a + x * 2 ^ (m - a) := by
  rw [show (2 : Nat) ^ m = 2 ^ (m - a) * 2 ^ a by rw [← Nat.pow_add, Nat.sub_add_cancel h], ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
/-- The bits a, …, a + k - 1 are fixed by the first i digits once a + k ≤ i c. -/
theorem big_stable (h : i ≤ n) (ha : a + k ≤ i * c) : big c f n / 2 ^ a % 2 ^ k = big c f i / 2 ^ a % 2 ^ k := by
  obtain ⟨r, hr⟩ := big_split (c := c) (f := f) h
  rw [hr, Nat.mul_comm _ r, add_div (by omega),
    show (2 : Nat) ^ (i * c - a) = 2 ^ (i * c - a - k) * 2 ^ k by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)], ← Nat.mul_assoc,
    Nat.add_mul_mod_self_right]
/-! The steps of the loops. In pack, acc = big c f i / 2 ^ (8 p); in unpack, acc = big 8 b p / 2 ^ (i c). -/
theorem pack_step : big c f (i + 1) / 2 ^ (8 * (i * c / 8)) = big c f i / 2 ^ (8 * (i * c / 8)) + f i * 2 ^ (i * c % 8) := by
  rw [big_succ, add_div (by omega), show i * c - 8 * (i * c / 8) = i * c % 8 by omega]
theorem div_step (x a k : Nat) : x / 2 ^ a / 2 ^ k = x / 2 ^ (a + k) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
theorem pack_byte (h : i ≤ n) (hp : 8 * p + 8 ≤ i * c) : big c f i / 2 ^ (8 * p) % 256 = big c f n / 2 ^ (8 * p) % 256 :=
  (big_stable (k := 8) h hp).symm
theorem unpack_step (h : a ≤ 8 * p) : big 8 f (p + 1) / 2 ^ a = big 8 f p / 2 ^ a + f p * 2 ^ (8 * p - a) := by
  rw [big_succ, add_div (by omega), Nat.mul_comm p 8]
theorem unpack_digit (h : p ≤ n) (hp : a + k ≤ 8 * p) : big 8 f p / 2 ^ a % 2 ^ k = big 8 f n / 2 ^ a % 2 ^ k :=
  (big_stable h (by omega)).symm

theorem bitsToInt_append (l l' : List Nat) : bitsToInt (l ++ l') = bitsToInt l + bitsToInt l' * 2 ^ l.length := by
  induction l with
  | nil => simp [bitsToInt]
  | cons b l ih => rw [List.cons_append, bitsToInt, bitsToInt, ih, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc]; omega
theorem bits_part {l : List Nat} (h : Bits l) (a k : Nat) : bitsToInt ((l.drop a).take k) = bitsToInt l / 2 ^ a % 2 ^ k := by
  have d : bitsToInt (l.drop a) = bitsToInt l / 2 ^ a := by
    by_cases e : a ≤ l.length
    · have lt := bitsToInt_lt _ (h.take a)
      conv => rhs; rw [← List.take_append_drop a l, bitsToInt_append]
      rw [List.length_take, Nat.min_eq_left e] at *
      rw [add_div (Nat.le_refl _), Nat.div_eq_of_lt lt, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
    · rw [List.drop_of_length_le (by omega), Nat.div_eq_of_lt
        (Nat.lt_of_lt_of_le (bitsToInt_lt _ h) (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
  rw [← d]
  have h' := h.drop a
  generalize l.drop a = m at *
  by_cases e : k ≤ m.length
  · have lt := bitsToInt_lt _ (h'.take k)
    conv => rhs; rw [← List.take_append_drop k m, bitsToInt_append]
    rw [List.length_take, Nat.min_eq_left e] at *
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  · rw [List.take_of_length_le (by omega), Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (bitsToInt_lt _ h') (Nat.pow_le_pow_right (by decide) (by omega)))]
theorem length_bits (c n : Nat) (f : Nat → Nat) : ((List.range n).flatMap fun i => intToBits (f i) c).length = n * c := by
  rw [length_flatMap_const _ _ c fun _ => length_intToBits .., List.length_range]
theorem bits_big (c n : Nat) (f : Nat → Nat) :
    bitsToInt ((List.range n).flatMap fun i => intToBits (f i) c) = big c (fun i => f i % 2 ^ c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, bitsToInt_append, ih, length_bits, big_succ, List.flatMap_singleton,
      bitsToInt_intToBits]
theorem chunks_eq (c n : Nat) (l : List Nat) : chunks c n l = (List.range n).map fun p => (l.drop (c * p)).take c := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [chunks, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    exact List.map_congr_left fun p _ => by simp only [Function.comp, List.drop_drop, Nat.mul_succ, Nat.add_comm]

/-- The bytes of pack. -/
theorem pack_eq (c n : Nat) (f : Nat → Nat) : pack c n f =
    (List.range ((n * c + 7) / 8)).map fun p => big c (fun i => f i % 2 ^ c) n / 2 ^ (8 * p) % 256 := by
  rw [OnLists.pack_eq, bitsToBytes, length_bits, chunks_eq, List.map_map]
  exact List.map_congr_left fun p _ => by
    simp only [Function.comp]; rw [bits_part (bits_flatMap _ _ _), bits_big]
theorem pack_eq_of_lt {m : Nat} (hm : 8 * m = c * n) (h : ∀ i, i < n → f i < 2 ^ c) :
    pack c n f = (List.range m).map fun p => big c f n / 2 ^ (8 * p) % 256 := by
  rw [pack_eq, big_congr fun i hi => Nat.mod_eq_of_lt (h i hi), show (n * c + 7) / 8 = m by rw [Nat.mul_comm n]; omega]
theorem flatMap_getD {β : Type} (b : List Nat) (F : Nat → List β) :
    b.flatMap F = (List.range b.length).flatMap fun p => F (b.getD p 0) := by
  conv => lhs; rw [show b = (List.range b.length).map (b.getD · 0) by
    apply List.ext_getElem <;> simp [List.getD_eq_getElem?_getD]
    intro i hi; simp [hi]]
  rw [List.flatMap_map]
/-- The values of unpack. -/
theorem unpack_eq (c : Nat) (b : List Nat) (o i : Nat) :
    unpack c b o i = big 8 (fun p => b.getD (o + p) 0 % 256) (b.length - o) / 2 ^ (i * c) % 2 ^ c := by
  rw [unpack_bits, simpleBitUnpack, bytesToBits, flatMap_getD, bits_part (bits_flatMap _ _ _), bits_big, List.length_drop]
  congr 2
  exact big_congr fun p _ => by simp [List.getD_eq_getElem?_getD]
theorem unpack_eq_of_lt {b : List Nat} {g : Nat → Nat} {m : Nat} (hm : b.length = m) (hg : ∀ p, p < m → b.getD p 0 = g p)
    (h : ∀ p, p < m → g p < 256) (i : Nat) : unpack c b 0 i = big 8 g m / 2 ^ (i * c) % 2 ^ c := by
  rw [unpack_eq, Nat.sub_zero, hm,
    big_congr (g := g) fun p hp => by rw [Nat.zero_add, hg p hp, Nat.mod_eq_of_lt (h p hp)]]
end Threshold.Pm
