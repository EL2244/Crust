import MoulinCores.Statement.Circuits
import MoulinCores.Proof.Coin.Tail

/-! # Numbers from bits, comparisons, sums and alias tables -/
noncomputable section
namespace MoulinCores.Circuits
open Common Finset Function Classical

theorem bit_cases (b : Bit) : b = 0 ∨ b = 1 := by revert b; decide
theorem val_le (b : Bit) : b.val ≤ 1 := by revert b; decide

/-- The number of the low `i` bits. -/
def low (x : ℕ → Bit) (i : ℕ) : ℕ := ∑ j ∈ range i, 2 ^ j * (x j).val
theorem low_succ (x i) : low x (i + 1) = low x i + 2 ^ i * (x i).val := sum_range_succ ..
theorem low_lt (x i) : low x i < 2 ^ i := by
  induction i with
  | zero => simp [low]
  | succ i ih => have := Nat.mul_le_mul_left (2 ^ i) (val_le (x i)); rw [low_succ, pow_succ]; omega
theorem low_congr {x y : ℕ → Bit} {i} (h : ∀ j < i, x j = y j) : low x i = low y i :=
  sum_congr rfl fun j hj => by rw [h j (mem_range.1 hj)]
theorem number_eq {n} (b : Fin n → Bit) : number b = low (pad b) n := by
  rw [low, ← Fin.sum_univ_eq_sum_range (fun j => 2 ^ j * (pad b j).val)]
  exact sum_congr rfl fun i _ => by simp [pad]
theorem number_fun {n} (x : ℕ → Bit) : number (fun j : Fin n => x j) = low x n := by
  rw [number_eq]; exact low_congr fun j hj => by simp [pad, hj]
theorem number_lt {n} (b : Fin n → Bit) : number b < 2 ^ n := number_eq b ▸ low_lt ..
theorem bitAt_val (x i) : (bitAt x i).val = x / 2 ^ i % 2 := ZMod.val_natCast ..
theorem low_bitAt (x i) : low (bitAt x) i = x % 2 ^ i := by
  induction i with
  | zero => simp [low, Nat.mod_one]
  | succ i ih => rw [low_succ, ih, bitAt_val, Nat.mod_pow_succ]
theorem low_mod (x) {i n} (h : i ≤ n) : low x n % 2 ^ i = low x i := by
  induction n, h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (low_lt ..)
  | succ n h ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [low_succ, pow_add, mul_assoc, Nat.add_mul_mod_self_left, ih]
theorem bitAt_mod (x) {i n} (h : i < n) : bitAt (x % 2 ^ n) i = bitAt x i := by
  refine ZMod.val_injective 2 ?_
  rw [bitAt_val, bitAt_val, ← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow]; simp [h]
theorem bitAt_low (x) {i n} (h : i < n) : bitAt (low x n) i = x i := by
  rw [← bitAt_mod _ (Nat.lt_succ_self i), low_mod x h, low_succ]
  refine ZMod.val_injective 2 ?_
  rw [bitAt_val, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (low_lt ..), zero_add]
  exact Nat.mod_eq_of_lt (ZMod.val_lt _)
theorem bitAt_number {n} (b : Fin n → Bit) (i : Fin n) : bitAt (number b) i = b i := by
  rw [number_eq, bitAt_low _ i.2]; simp [pad]
theorem number_bitAt {n x} (h : x < 2 ^ n) : number (fun i : Fin n => bitAt x i) = x := by
  rw [number_fun, low_bitAt, Nat.mod_eq_of_lt h]
/-- Strings of bits and numbers. -/
def numberEquiv (n : ℕ) : (Fin n → Bit) ≃ Fin (2 ^ n) where
  toFun b := ⟨number b, number_lt b⟩
  invFun x i := bitAt x i
  left_inv b := funext (bitAt_number b)
  right_inv x := Fin.ext (number_bitAt x.2)

theorem below_eq (u K i) : below u K i = if low u i < low K i then 1 else 0 := by
  induction i with
  | zero => simp [below, low]
  | succ i ih =>
    have a := low_lt u i; have b := low_lt K i
    rw [below, ih, low_succ, low_succ]
    rcases bit_cases (u i) with e | e <;> rcases bit_cases (K i) with e' | e' <;> simp only [e, e', ZMod.val_zero, ZMod.val_one] <;>
      split_ifs <;> first | rfl | omega
theorem carry_eq (x y i) : low x i + low y i = low (plus x y) i + 2 ^ i * (carry x y i).val := by
  induction i with
  | zero => simp [low, carry]
  | succ i ih =>
    have key : ∀ a b c : Bit, a.val + b.val + c.val = (a + b + c).val + 2 * (a * b + (a + b) * c).val := by decide
    have := congrArg (2 ^ i * ·) (key (x i) (y i) (carry x y i))
    simp only [low_succ, plus, carry, pow_succ, mul_add] at *
    rw [mul_assoc]; omega
theorem low_plus (x y i) : low (plus x y) i = (low x i + low y i) % 2 ^ i := by
  rw [carry_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (low_lt ..)]

namespace Table
variable {n t a : ℕ} (T : Table n t)
/-- The value that the bits pick. -/
def pick (ω : Pick a t) : Fin (n + 1) :=
  let j := Fin.ofNat (n + 1) (number ω.1); if number ω.2 < T.keep j then j else T.other j
theorem number_chosen (h : n + 1 = 2 ^ a) (ω : Pick a t) : number (T.chosen ω) = T.pick ω := by
  have c : (Fin.ofNat (n + 1) (number ω.1)).val = number ω.1 := Nat.mod_eq_of_lt (h ▸ number_lt _)
  have e : T.carries ω t = if number ω.2 < T.keep (.ofNat _ (number ω.1)) then 1 else 0 := by
    rw [carries, below_eq, low_bitAt, Nat.mod_eq_of_lt (Fin.is_lt _), ← number_eq]
  have two : ∀ x y : Bit, x + 1 * (y + x) = y := by decide
  unfold chosen pick
  simp only [e]
  split_ifs
  · simp only [two, c]
  · simp only [zero_mul, add_zero]; exact number_bitAt (h ▸ Fin.is_lt _)
theorem mean_pick (h : n + 1 = 2 ^ a) (g : Fin (n + 1) → ENNReal) :
    mean (unif (Pick a t)) (fun ω => g (T.pick ω)) = mean (aliasDraw t (T.keep ·) T.other) g := by
  simp only [aliasDraw, mean_bind', mean_pure']
  rw [mean_unif_prod, ← mean_unif_congr ((numberEquiv a).trans (finCongr h.symm))]
  refine mean_congr _ fun i _ => ?_
  rw [← mean_unif_congr (numberEquiv t)]
  have c : Fin.ofNat (n + 1) (number i) = ((numberEquiv a).trans (finCongr h.symm)) i := Fin.ext (Nat.mod_eq_of_lt (h ▸ number_lt _))
  simp only [pick, c]; rfl
end Table

theorem exists_table (n t : ℕ) (w : Fin (n + 1) → ℕ) (h : ∑ j, w j = (n + 1) * 2 ^ t) : ∃ T : Table n t, T.Draws w := by
  obtain ⟨keep, other, e⟩ := CoinCheck.alias_exists n t w h
  refine ⟨⟨fun j => if h : keep j < 2 ^ t then ⟨keep j, h⟩ else 0, fun j => if keep j < 2 ^ t then other j else j⟩, Eq.trans ?_ e⟩
  unfold aliasDraw
  congr; funext j; congr; funext u
  by_cases hk : keep j < 2 ^ t
  · simp [hk]
  · have : u.val < keep j := lt_of_lt_of_le u.2 (not_lt.1 hk)
    simp [hk, this]
theorem tables : Tables := ⟨exists_table 31 60 _ aliasTables.2.1, fun k hk =>
  ⟨fun i => (exists_table 15 47 _ ((aliasTables.2.2.2 k hk).1 i)).choose, fun i => (exists_table 15 47 _ ((aliasTables.2.2.2 k hk).1 i)).choose_spec⟩⟩

end MoulinCores.Circuits
