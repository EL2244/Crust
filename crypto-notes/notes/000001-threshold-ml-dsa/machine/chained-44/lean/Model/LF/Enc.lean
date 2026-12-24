import Model.Sign.Encode
import Model.Sign.SBase
/-! w1Encode as the digits of one number (after Prog.Math.Big and Pack). -/
namespace E2E.LF
open Sig.Encode
def pack (c n : Nat) (f : Nat → Nat) : List Nat := bitsToBytes ((List.range n).flatMap fun i => intToBits (f i) c)
def big (c : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => big c f n + f n * 2 ^ (n * c)

variable {c n i p a k : Nat} {f g : Nat → Nat}

theorem big_succ : big c f (n + 1) = big c f n + f n * 2 ^ (n * c) := rfl
theorem big_congr (h : ∀ i, i < n → f i = g i) : big c f n = big c g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [big_succ, big_succ, ih fun i hi => h i (by omega), h n (by omega)]
theorem add_div {y x m : Nat} (h : a ≤ m) : (y + x * 2 ^ m) / 2 ^ a = y / 2 ^ a + x * 2 ^ (m - a) := by
  rw [show 2 ^ m = 2 ^ (m - a) * 2 ^ a by rw [← Nat.pow_add, Nat.sub_add_cancel h], ← Nat.mul_assoc,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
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
  rw [pack, bitsToBytes, length_bits, chunks_eq, List.map_map]
  exact List.map_congr_left fun p _ => by
    simp only [Function.comp]; rw [bits_part (bits_flatMap _ _ _), bits_big]
theorem pack_eq_of_lt {m : Nat} (hm : 8 * m = c * n) (h : ∀ i, i < n → f i < 2 ^ c) :
    pack c n f = (List.range m).map fun p => big c f n / 2 ^ (8 * p) % 256 := by
  rw [pack_eq, big_congr fun i hi => Nat.mod_eq_of_lt (h i hi), show (n * c + 7) / 8 = m by rw [Nat.mul_comm n]; omega]
theorem pack_congr (h : ∀ i, i < n → f i = g i) : pack c n f = pack c n g := by
  rw [pack, pack, flatMap_congr' fun i hi => by rw [h i (List.mem_range.1 hi)]]
theorem chunks_append (k m : Nat) (a b : List Nat) (h : a.length = 8 * k) :
    chunks 8 (k + m) (a ++ b) = chunks 8 k a ++ chunks 8 m b := by
  induction k generalizing a with
  | zero => rw [List.eq_nil_of_length_eq_zero h, Nat.zero_add]; rfl
  | succ k ih =>
    rw [show k + 1 + m = k + m + 1 by omega, chunks, chunks, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih _ (by rw [List.length_drop]; omega)]; rfl
theorem pack_add (m : Nat) (h : c * n % 8 = 0) : pack c (n + m) f = pack c n f ++ pack c m fun i => f (n + i) := by
  rw [pack, pack, pack, List.range_add, List.flatMap_append, List.flatMap_map, bitsToBytes, bitsToBytes, bitsToBytes,
    List.length_append, length_bits, length_bits, ← List.map_append, Nat.mul_comm n,
    ← chunks_append _ _ _ _ (by rw [length_bits, Nat.mul_comm n]; omega),
    show (c * n + m * c + 7) / 8 = (c * n + 7) / 8 + (m * c + 7) / 8 by omega]
theorem pack_rows (c k : Nat) (f : Nat → Nat) :
    (List.range k).flatMap (fun i => simpleBitPack c fun j => f (256 * i + j)) = pack c (256 * k) f := by
  induction k with
  | zero => simp [pack_eq]
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.mul_succ,
      pack_add 256 (by rw [Nat.mul_left_comm]; omega)]; rfl
theorem rows_eq (c k : Nat) (F : Nat → Nat → Nat) :
    (List.range k).flatMap (fun i => simpleBitPack c (F i)) = pack c (256 * k) fun n => F (n / 256) (n % 256) := by
  rw [← pack_rows]
  exact flatMap_congr' fun i _ => pack_congr (c := c) (n := 256) fun j hj => by
    rw [show (256 * i + j) / 256 = i by omega, show (256 * i + j) % 256 = j by omega]
theorem w1Encode_eq (w : Nat → Nat → Int) : w1Encode w = pack 6 1024 fun n => (w (n / 256) (n % 256)).toNat % 44 :=
  (w1Encode_rows w).trans (rows_eq 6 4 _)
theorem big_sum (w : Nat → Nat) (n : Nat) : big 6 w n = Sig.sumTo n fun m => w m * 2 ^ (6 * m) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [big_succ, ih, Nat.mul_comm n 6]; rfl
theorem w1Encode_digits (w : Nat → Nat) (h : ∀ n, n < 1024 → w n < 44) (W : Nat → Nat → Int)
    (e : ∀ n, n < 1024 → (W (n / 256) (n % 256)).toNat = w n) :
    w1Encode W = (List.range 768).map fun i => Sig.sumTo 1024 (fun n => w n * 2 ^ (6 * n)) / 256 ^ i % 256 := by
  rw [w1Encode_eq, pack_congr (g := w) fun n hn => by rw [e n hn, Nat.mod_eq_of_lt (h n hn)]]
  have l : ∀ i, i < 1024 → w i < 2 ^ 6 := fun i hi => Nat.lt_trans (h i hi) (by decide)
  refine (pack_eq_of_lt (c := 6) (n := 1024) (m := 768) (by decide) l).trans (List.map_congr_left fun i _ => ?_)
  rw [big_sum, Nat.pow_mul]
end E2E.LF
