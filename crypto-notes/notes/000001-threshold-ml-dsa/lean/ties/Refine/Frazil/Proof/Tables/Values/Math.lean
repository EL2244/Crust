import Refine.Frazil.Proof.Tables.Values.Base
import Refine.Frazil.Proof.Tables.Pure
/-! # Normal forms, first ones and the verdict, on bits -/
namespace Refine.Frazil.Tables.Proof
open _root_.MoulinCores.Circuits (Bit bitAt)
open Finset

/-! ## Numbers -/
theorem number_cons (a : Bit) (l : List Bit) : number (a :: l) = a.val + 2 * number l := by simp [number, Nat.ofDigits_cons]
theorem number_lt (l : List Bit) : number l < 2 ^ l.length := by
  induction l with
  | nil => simp [number]
  | cons a l ih => have := ZMod.val_lt a; rw [number_cons, List.length_cons, pow_succ]; omega
theorem get_eq (l : List Bit) : ∀ i < l.length, l[i]! = bit ((number l).testBit i = true) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h := ZMod.val_lt a
    rintro (_ | i) hi
    · have : a = 0 ∨ a = 1 := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) a
      rw [number_cons, Nat.testBit_zero]
      rcases this with rfl | rfl <;> simp [ZMod.val_one]
    · rw [number_cons, Nat.testBit_succ, show (a.val + 2 * number l) / 2 = number l by omega, ← ih i (by simpa using hi)]; simp

/-! ## Products and normal forms -/
/-- The product of the bits of x that a names. -/
noncomputable def sub (a x : ℕ) : Bit := bit (a &&& x = a)
theorem sub_zero' (x : ℕ) : sub 0 x = 1 := by simp [sub]
theorem sub_one : ∀ i < 7, ∀ x < 128, (2 ^ i &&& x = 2 ^ i ↔ x.testBit i = true) := by decide +kernel
theorem sub_two : ∀ a < 128, a ≠ 0 → (factors a).length ≠ 1 → ∀ x < 128, (a &&& x = a ↔ low a &&& x = low a ∧ high a &&& x = high a) := by
  decide +kernel
theorem bit_odd (n : ℕ) : bit (n % 2 = 1) = n := by
  rw [← ZMod.natCast_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
theorem count_eq (n : ℕ) (p : ℕ → Bool) : (((List.range n).filter p).length : Bit) = ∑ i ∈ range n, bit (p i = true) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add, ih, sum_range_succ]; cases h : p n <;> simp [h]
theorem le_of_sub {a x : ℕ} (h : a &&& x = a) : a ≤ x := h ▸ Nat.and_le_right
theorem between {j x : ℕ} (hx : x < 128) : ∑ a ∈ range 128, sub j a * sub a x = bit (j = x) := by
  simp only [sub, ← bit_and]
  by_cases e : j = x
  · subst e
    rw [sum_eq_single j (fun a _ h => bit_neg fun c => h (le_antisymm (le_of_sub c.2) (le_of_sub c.1))) fun h => absurd (mem_range.2 hx) h]
    simp
  rw [bit_neg e]
  by_cases s : j &&& x = j
  swap
  · exact sum_eq_zero fun a _ => bit_neg fun c => s (by rw [← c.1, Nat.and_assoc, c.2])
  obtain ⟨i, hi, hj⟩ : ∃ i, x.testBit i = true ∧ j.testBit i = false := by
    by_contra no
    refine e (Nat.eq_of_testBit_eq fun i => ?_)
    have h1 := congrArg (·.testBit i) s
    have h2 : ¬ (x.testBit i = true ∧ j.testBit i = false) := fun c => no ⟨i, c⟩
    simp only [Nat.testBit_and] at h1
    cases h : j.testBit i <;> cases h' : x.testBit i <;> simp_all
  have i7 : i < 7 := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (n := 2) (by norm_num) (show 7 ≤ i by omega)))] at hi
    exact absurd hi (by simp)
  have j0 : j &&& 2 ^ i = 0 := by rw [Nat.and_two_pow, hj]; simp
  have x1 : 2 ^ i &&& x = 2 ^ i := by rw [Nat.two_pow_and, hi]; simp
  refine sum_involution (fun a _ => a ^^^ 2 ^ i) (fun a _ => ?_) (fun a _ _ c => ?_) (fun a ha => ?_) fun a _ => by simp [Nat.xor_assoc]
  · rw [Nat.and_xor_distrib_left, j0, Nat.xor_zero, Nat.and_xor_distrib_right, x1, Nat.xor_left_inj, twice]
  · have := congrArg (·.testBit i) c
    simp [Nat.testBit_xor] at this
  · exact mem_range.2 (Nat.xor_lt_two_pow (n := 7) (mem_range.1 ha) (Nat.pow_lt_pow_right (by norm_num) i7))
theorem coeff_eq (f : ℕ → Bool) {a : ℕ} (h : a < 128) : bit (coeff f a = true) = ∑ j ∈ range 128, sub j a * bit (f j = true) := by
  rw [coeff, decide_eq_true_eq, bit_odd, count_eq]
  refine (sum_congr rfl fun j _ => ?_).trans (sum_subset (range_subset_range.2 (by omega)) fun j _ hj => ?_)
  · rw [decide_eq_true_eq, bit_and, sub]
  · rw [sub, bit_neg fun e => hj (mem_range.2 (by have := le_of_sub e; omega)), zero_mul]
/-- The normal form gives the function. -/
theorem normal_form (f : ℕ → Bool) {n x : ℕ} (hn : n ≤ 128) (hx : x < n) :
    ((List.range n).map fun a => bit (coeff f a = true) * sub a x).sum = bit (f x = true) := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    sum_subset (range_subset_range.2 hn) fun a _ ha => by
      rw [sub, bit_neg (p := a &&& x = a) fun e => ha (mem_range.2 (by have := le_of_sub e; omega)), mul_zero],
    sum_congr rfl fun a ha => by rw [coeff_eq f (mem_range.1 ha), sum_mul], sum_comm]
  have e (j) (hj : j ∈ range 128) : ∑ a ∈ range 128, sub j a * bit (f j = true) * sub a x = bit (j = x) * bit (f j = true) := by
    rw [sum_congr rfl fun a _ => mul_right_comm _ _ _, ← sum_mul, between (by omega)]
  rw [sum_congr rfl e, sum_eq_single x (fun j _ h => by rw [bit_neg h, zero_mul]) fun h => absurd (mem_range.2 (by omega)) h]
  simp

/-! ## The first one -/
theorem first_le (d : List Bit) : first d ≤ d.length := List.findIdx_le_length
theorem lt_first (d : List Bit) : ∀ i < d.length, (i < first d ↔ (∀ k < i, k < first d) ∧ d[i]! = 0) := by
  intro i hi
  have two : ∀ x : Bit, x = 0 ↔ ¬ x = 1 := by decide
  rw [getElem!_pos d i hi, two]
  constructor
  · exact fun h => ⟨fun k hk => by omega, by simpa using List.not_of_lt_findIdx h⟩
  · rintro ⟨h1, h2⟩
    by_contra c
    have e : first d = i := by
      rcases Nat.eq_zero_or_pos i with rfl | p
      · omega
      · have := h1 (i - 1) (by omega); omega
    have := List.findIdx_getElem (p := fun x : Bit => decide (x = 1)) (xs := d) (w := by change first d < _; omega)
    apply h2
    subst e
    exact of_decide_eq_true this
theorem flip_eq (x : Bit) : x + 1 = bit (x = 0) := by
  have : x = 0 ∨ x = 1 := by revert x; decide
  rcases this with rfl | rfl <;> simp [twice]
theorem prefix_zero (d : List Bit) (h : 0 < d.length) : d[0]! + 1 = bit (0 < first d) := by
  rw [flip_eq]; exact bit_congr (by rw [lt_first d 0 h]; simp)
theorem prefix_succ (d : List Bit) {i : ℕ} (h0 : 1 ≤ i) (h : i < d.length) : bit (i - 1 < first d) * (d[i]! + 1) = bit (i < first d) := by
  rw [flip_eq, ← bit_and]
  refine bit_congr ?_
  rw [lt_first d i h]
  exact and_congr_left fun _ => ⟨fun e k hk => by omega, fun e => e _ (by omega)⟩
theorem here_zero (d : List Bit) (h : 0 < d.length) : d[0]! = bit (first d = 0) := by
  have e := prefix_zero d h
  rw [show d[0]! = d[0]! + 1 + 1 by rw [add_assoc, twice, add_zero], e, flip_eq]
  refine bit_congr ?_
  by_cases c : 0 < first d
  · rw [bit_pos c]; simp; omega
  · rw [bit_neg c]; simp; omega
theorem here_succ (F : ℕ) {i : ℕ} (h0 : 1 ≤ i) : bit (i - 1 < F) + bit (i < F) = bit (F = i) := by
  rcases lt_trichotomy F i with h | h | h
  · rw [bit_neg (by omega), bit_neg (by omega), bit_neg (by omega), add_zero]
  · rw [bit_pos (by omega), bit_neg (by omega), bit_pos h, add_zero]
  · rw [bit_pos (by omega), bit_pos h, bit_neg (by omega), twice]
/-- The changes before row F add up to the coefficient in row F. -/
theorem telescope (c : ℕ → Bool) (F t : ℕ) :
    (((List.range t).filter fun g => c g != c (g + 1)).map fun g => bit (g < F)).sum + bit (c 0 = true) = bit (c (min t F) = true) := by
  rw [sum_filter]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append, add_right_comm, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, bit_bne]
    by_cases h : t < F
    · rw [bit_pos h, mul_one, min_eq_left h.le, min_eq_left h, ← add_assoc, twice, zero_add]
    · rw [bit_neg h, mul_zero, add_zero, min_eq_right (by omega), min_eq_right (by omega)]
/-- The digit of θ at the first one among the bits from place e on, for t bits in all. -/
noncomputable def tail (θ : ℕ) (d : List Bit) (e : ℕ) : Bit :=
  bit (e + first (d.drop e) < d.length ∧ θ.testBit (d.length - 1 - (e + first (d.drop e))) = true)
theorem tail_end (θ : ℕ) (d : List Bit) : tail θ d d.length = 0 := bit_neg (by omega)
theorem tail_step (θ : ℕ) (d : List Bit) {s e : ℕ} (h : s ≤ e) (he : e ≤ d.length) : let piece := (d.take e).drop s
    (if first piece < piece.length then bit (θ.testBit (d.length - 1 - s - first piece) = true) else tail θ d e) = tail θ d s := by
  intro piece
  have l : piece.length = e - s := by simp [piece, he]
  have a : d.drop s = piece ++ d.drop e := by
    conv_lhs => rw [← List.take_append_drop e d, List.drop_append_of_le_length (by simp; omega)]
  have f : first (d.drop s) = if first piece < piece.length then first piece else first (d.drop e) + piece.length := by
    rw [a]; exact List.findIdx_append
  unfold tail
  split
  · rw [f, if_pos ‹_›, Nat.sub_sub _ s]
    exact bit_congr (by simp; omega)
  · rw [f, if_neg ‹_›, l, show s + (first (d.drop e) + (e - s)) = e + first (d.drop e) by omega]

/-! ## The verdict -/
theorem verdict_value {w k x E j : ℕ} (h1 : 1 ≤ w) (hw : w ≤ 7) (hk : k < 2 ^ w) (hx : x < 2 ^ w) (hj : j < 2 ^ w) (hE : E < 2 ^ w) :
    ((List.range' 1 (2 ^ w - k - 1)).map fun i => bit (x = (j + 2 ^ w - i) % 2 ^ w) * bit (i ≤ E ∧ E < 2 ^ w)).sum +
      ((List.range' 0 (k + 1)).map fun i => bit (x = (j + i) % 2 ^ w) * 1).sum = bit (Passes (2 ^ w) k x E j) := by
  rw [sum_single 1 _ (2 ^ w - (x + 2 ^ w - j) % 2 ^ w) _ _ (by interval_cases w <;> intro i _ _ <;> omega),
    sum_single 0 _ ((x + 2 ^ w - j) % 2 ^ w) _ _ (by interval_cases w <;> intro i _ _ <;> omega)]
  unfold Passes
  by_cases c : (x + 2 ^ w - j) % 2 ^ w ≤ k
  · rw [if_neg (by omega), if_pos (by omega), zero_add, bit_pos (by interval_cases w <;> push_cast <;> omega)]
  · have := Nat.mod_lt (x + 2 ^ w - j) (show 0 < 2 ^ w by positivity)
    rw [if_pos (by omega), if_neg (by omega), add_zero]
    exact bit_congr (by interval_cases w <;> push_cast <;> omega)

end Refine.Frazil.Tables.Proof
