import Refine.Serac.Statement.Tables
import Refine.Serac.Proof.Cells
import MoulinCores.Proof.Circuits.Bits
/-! # Sums of products of index bits -/
noncomputable section
namespace Refine.Serac.Proof.OnBits
open Finset _root_.MoulinCores.Circuits

/-- The product of the bits of j that a names. -/
def inside (a j : ℕ) : Bit := if a &&& j = a then 1 else 0
/-- The sum of the products that a form names. -/
def ev (n form j : ℕ) : Bit := ∑ a ∈ range (2 ^ n), if form.testBit a then inside a j else 0

theorem inside_zero' (j : ℕ) : inside 0 j = 1 := by simp [inside]
theorem inside_one : ∀ a < 64, (ones a).length = 1 → ∀ j < 64, inside a j = bitAt j (ones a)[0]! := by decide +kernel
theorem inside_split : ∀ a < 64, 0 < a → (ones a).length ≠ 1 → 0 < lowest a ∧ 0 < a - lowest a ∧
    ∀ j < 64, inside a j = inside (lowest a) j * inside (a - lowest a) j := by decide +kernel
theorem inside_pow : ∀ i < 6, ∀ j < 64, inside (2 ^ i) j = bitAt j i := by decide +kernel
theorem inside_prod : ∀ a < 64, ∀ j < 64, inside a j = ∏ i : Fin 6 with a.testBit i.val, bitAt j i.val := by decide +kernel
theorem bitAt_eq (x i : ℕ) : bitAt x i = val2 (x.testBit i) := by
  rw [bitAt, ← ZMod.natCast_mod, ← Nat.toNat_testBit]; cases x.testBit i <;> rfl

theorem ev_normal {n : ℕ} (hn : n ≤ 6) (t : ℕ) {j : ℕ} (hj : j < 2 ^ n) : ev n (normal n t) j = bitAt t j := by
  have e : ev n (normal n t) j = (#{a ∈ range (2 ^ n) | (normal n t).testBit a ∧ a &&& j = a} : ℕ) := by
    rw [ev, ← sum_boole]
    exact sum_congr rfl fun a _ => by unfold inside; by_cases h : (normal n t).testBit a <;> simp [h]
  have s := sums_normal hn t hj
  rw [e, bitAt_eq, val2]
  split
  · next h => exact ZMod.natCast_eq_one_iff_odd.2 (by convert s.2 h using 1; simp [Sums])
  · next h => exact ZMod.natCast_eq_zero_iff_even.2 (Nat.not_odd_iff_even.1 fun c => h (s.1 (by convert c using 1; simp [Sums])))
theorem ev_flip {n a : ℕ} (ha : a < 2 ^ n) (form j : ℕ) : ev n (form ^^^ 2 ^ a) j = ev n form j + inside a j := by
  have : inside a j = ∑ b ∈ range (2 ^ n), if b = a then inside a j else 0 := by simp [ha]
  rw [this, ev, ev, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  have two : ∀ x : Bit, 0 = x + x := by decide
  by_cases h : b = a
  · subst h; cases c : form.testBit b <;> simp [Nat.testBit_xor, c, ← two]
  · simp [Nat.testBit_xor, h, Ne.symm h]
theorem ev_const {n form : ℕ} (h : ∀ a, 0 < a → a < 2 ^ n → ¬ form.testBit a) (j : ℕ) : ev n form j = val2 (form.testBit 0) := by
  rw [ev, sum_eq_single 0 (fun a ha e => if_neg (h a (by omega) (mem_range.1 ha))) (by simp), inside_zero', val2]

theorem digit_bit : ∀ (l : List ℕ) (j : ℕ), (∀ x ∈ l, x < 2) → Nat.ofDigits 2 l / 2 ^ j % 2 = l[j]!
  | [], j, _ => by simp
  | x :: l, 0, h => by have := h x (by simp); simp [Nat.ofDigits_cons]; omega
  | x :: l, j + 1, h => by
    have := h x (by simp)
    rw [Nat.ofDigits_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (x + 2 * Nat.ofDigits 2 l) / 2 = Nat.ofDigits 2 l by omega,
      digit_bit l j fun y hy => h y (by simp [hy])]
    simp
theorem plane_bit (values : List ℕ) (k j : ℕ) : Nat.ofDigits 2 (values.map fun x => x / 2 ^ k % 2) / 2 ^ j % 2 = values[j]! / 2 ^ k % 2 := by
  rw [digit_bit _ _ (by simp; omega)]
  by_cases h : j < values.length <;> simp [h]
theorem ev_column {n : ℕ} (hn : n ≤ 6) {values : List ℕ} (hl : values.length = 2 ^ n) (k : ℕ) {j : ℕ} (hj : j < 2 ^ n) :
    ev n (column values k) j = bitAt values[j]! k := by
  rw [column, hl, Nat.log_pow (by norm_num), ev_normal hn _ hj]
  exact ZMod.val_injective 2 (by rw [bitAt_val, bitAt_val, plane_bit])
theorem column_high {n : ℕ} {values : List ℕ} (hl : values.length = 2 ^ n) (k : ℕ) {a : ℕ} (ha : 2 ^ n ≤ a) : ¬ (column values k).testBit a := by
  rw [column, hl, Nat.log_pow (by norm_num)]
  by_cases h : a < 64
  · rw [normal_bit _ h, if_neg (by omega), Nat.testBit_eq_decide_div_mod_eq, plane_bit, getElem!_neg _ _ (by omega)]
    simp
  · rw [normal, Nat.testBit_ofBits, dif_neg h]; simp
theorem below_congr {u u' K : ℕ → Bit} {i : ℕ} (h : ∀ j < i, u j = u' j) : below u K i = below u' K i := by
  rw [below_eq, below_eq, low_congr h]

/-- The sum over the items whose place passes a test. -/
theorem sum_pick {B : Type} (v : B → Bit) (p : ℕ → Bool) (g : ℕ → Bit) (l : List B) (h : ∀ a x, p a → l[a]? = some x → v x = g a) :
    (((l.zipIdx.filter fun x => p x.2).map (·.1)).map v).sum = ∑ a ∈ range l.length, if p a then g a else 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.zipIdx_append, List.filter_append, List.map_append, List.map_append, List.sum_append, List.length_append, List.length_singleton,
      sum_range_succ, ih fun a y hp e => h a y hp (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e])]
    by_cases c : p l.length
    · simp [c, h l.length x c (by simp)]
    · simp [c]
theorem ev_parts {n L form j : ℕ} (h : max 1 L = 2 ^ n) :
    (∑ a ∈ range L, if decide (0 < a ∧ form.testBit a) then inside a j else 0) + (form.testBit 0).toNat = ev n form j := by
  rw [ev, ← h]
  cases L with
  | zero => cases c : form.testBit 0 <;> simp [c, inside_zero']
  | succ L =>
    rw [max_eq_right (by omega), sum_range_succ', sum_range_succ']
    cases c : form.testBit 0 <;> simp [inside_zero']

end Refine.Serac.Proof.OnBits
