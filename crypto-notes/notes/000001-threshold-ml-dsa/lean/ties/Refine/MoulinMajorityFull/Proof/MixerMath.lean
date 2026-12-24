import Refine.MoulinMajorityFull.Proof.SlotsMath
open Moulin.Proof.Nonce
namespace Refine.MoulinMajorityFull.Mixer
open Finset Moulin.Proof Refine.MoulinMajorityFull.Slots

def syl (i j : ℕ) : ℤ := if pop (i &&& j) 8 % 2 = 0 then 1 else -1
theorem pop_top : ∀ t < 8, ∀ x < 2 ^ t, pop (2 ^ t + x) 8 = pop x 8 + 1 := by decide +kernel
theorem bit_top {t x : ℕ} (h : x < 2 ^ t) (b : ℕ) : (2 ^ t + x).testBit b = (decide (t = b) || x.testBit b) := by
  have := Nat.two_pow_add_eq_or_of_lt h 1
  rw [mul_one] at this
  rw [this, Nat.testBit_or, Nat.testBit_two_pow]
theorem and_top {t i j : ℕ} (hi : i < 2 ^ t) (hj : j < 2 ^ t) :
    i &&& (2 ^ t + j) = i &&& j ∧ (2 ^ t + i) &&& j = i &&& j ∧ (2 ^ t + i) &&& (2 ^ t + j) = 2 ^ t + (i &&& j) := by
  have a := Nat.testBit_lt_two_pow hi
  have b := Nat.testBit_lt_two_pow hj
  refine ⟨?_, ?_, ?_⟩ <;> refine Nat.eq_of_testBit_eq fun c => ?_ <;>
    simp only [Nat.testBit_and, bit_top hi, bit_top hj, bit_top (Nat.and_lt_two_pow i hj)] <;>
    by_cases e : t = c <;> simp_all
theorem syl_half (t : ℕ) (ht : t < 8) (i : ℕ) (hi : i < 2 ^ t) (j : ℕ) (hj : j < 2 ^ t) :
    syl i (2 ^ t + j) = syl i j ∧ syl (2 ^ t + i) j = syl i j ∧ syl (2 ^ t + i) (2 ^ t + j) = -syl i j := by
  obtain ⟨a, b, c⟩ := and_top hi hj
  refine ⟨by rw [syl, a, syl], by rw [syl, b, syl], ?_⟩
  rw [syl, c, pop_top t ht _ (Nat.and_lt_two_pow i hj), syl]
  split_ifs <;> first | rfl | omega
theorem syl_abs (i j : ℕ) : |syl i j| = 1 := by unfold syl; split <;> simp
theorem pal_abs (a b : ℕ) : |Pal a b| = 1 := by unfold Pal; split_ifs <;> simp

def stage (a : ℕ → ℤ) (m k : ℕ) : ℤ := ∑ j ∈ range m, syl (k % m) j * a (m * (k / m) + j)
theorem stage_one (a : ℕ → ℤ) (k : ℕ) : stage a 1 k = a k := by
  have : syl 0 0 = 1 := by decide
  simp [stage, Nat.mod_one, this]
theorem stage_step (a : ℕ → ℤ) {t : ℕ} (ht : t < 8) (k : ℕ) :
    stage a (2 * 2 ^ t) k = layer (2 ^ t) (fun _ x y => x + y) (fun _ x y => x - y) (stage a (2 ^ t)) k := by
  have hb := syl_half t ht
  have m0 : 0 < 2 ^ t := by positivity
  generalize 2 ^ t = m at *
  obtain ⟨b, j, hj, rfl⟩ : ∃ b j, j < 2 * m ∧ k = 2 * m * b + j :=
    ⟨k / (2 * m), k % (2 * m), Nat.mod_lt _ (by omega), (Nat.div_add_mod ..).symm⟩
  have dm (c x : ℕ) (hx : x < m) : (m * c + x) / m = c ∧ (m * c + x) % m = x :=
    ⟨by rw [Nat.mul_add_div m0, Nat.div_eq_of_lt hx, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]⟩
  have d2 : (2 * m * b + j) / (2 * m) = b ∧ (2 * m * b + j) % (2 * m) = j :=
    ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
  have low (x : ℕ) (hx : x < m) : stage a m (2 * m * b + x) = ∑ i ∈ range m, syl x i * a (2 * m * b + i) := by
    rw [stage, show 2 * m * b + x = m * (2 * b) + x by ring, (dm _ _ hx).1, (dm _ _ hx).2, show m * (2 * b) = 2 * m * b by ring]
  have high (x : ℕ) (hx : x < m) : stage a m (2 * m * b + x + m) = ∑ i ∈ range m, syl x i * a (2 * m * b + (m + i)) := by
    rw [stage, show 2 * m * b + x + m = m * (2 * b + 1) + x by ring, (dm _ _ hx).1, (dm _ _ hx).2]
    exact sum_congr rfl fun i _ => by ring_nf
  rw [layer, stage, d2.1, d2.2, two_mul, sum_range_add, ← two_mul]
  split
  · next h =>
    rw [low j h, high j h]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [(hb j h i (mem_range.1 hi)).1])
  · next h =>
    obtain ⟨x, rfl⟩ : ∃ x, j = m + x := ⟨j - m, by omega⟩
    have hx : x < m := by omega
    rw [show 2 * m * b + (m + x) = 2 * m * b + x + m by ring, add_tsub_cancel_right, low x hx, high x hx, sub_eq_add_neg,
      ← sum_neg_distrib]
    exact congrArg₂ _ (sum_congr rfl fun i hi => by rw [(hb x hx i (mem_range.1 hi)).2.1])
      (sum_congr rfl fun i hi => by rw [(hb x hx i (mem_range.1 hi)).2.2]; ring)
theorem abs_sum_le {n : ℕ} {B : ℤ} {s f : ℕ → ℤ} (hs : ∀ j, |s j| = 1) (hf : ∀ j < n, |f j| ≤ B) :
    |∑ j ∈ range n, s j * f j| ≤ n * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ B fun j hj => ?_).trans (by simp))
  rw [abs_mul, hs, one_mul]; exact hf j (mem_range.1 hj)
theorem stage_le {a : ℕ → ℤ} {B : ℤ} {m n k : ℕ} (ha : ∀ j < m * n, |a j| ≤ B) (hk : k < m * n) :
    |stage a m k| ≤ m * B := by
  refine abs_sum_le (fun _ => syl_abs ..) fun j hj => ha _ ?_
  have : k / m + 1 ≤ n := Nat.div_lt_of_lt_mul hk
  have := Nat.mul_le_mul_left m this
  rw [mul_add] at this; omega

def rows (x : ℕ → ℤ) (n g : ℕ) : ℤ := ∑ b ∈ range n, Pal (g / 256) b * x (256 * b + g % 256)
def hd (a : ℕ → ℤ) (g : ℕ) : ℤ := ∑ h : Fin 11264, Hd (.ofNat _ g) h * a h
theorem sum_blocks (f : ℕ → ℤ) (m n : ℕ) : ∑ h ∈ range (m * n), f h = ∑ b ∈ range n, ∑ j ∈ range m, f (m * b + j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [mul_add, mul_one, sum_range_add, ih, sum_range_succ]
theorem rows_stage (a : ℕ → ℤ) {g : ℕ} (hg : g < 11264) : rows (stage a 256) 44 g = hd a g := by
  let F (h : ℕ) : ℤ := Pal (g / 256) (h / 256) * syl (g % 256) (h % 256) * a h
  have : hd a g = ∑ h : Fin 11264, F h := sum_congr rfl fun h _ => by
    simp only [F, Hd, syl, Fin.val_ofNat, Nat.mod_eq_of_lt hg]
  rw [this, Fin.sum_univ_eq_sum_range F 11264, show 11264 = 256 * 44 from rfl, sum_blocks, rows]
  refine sum_congr rfl fun b _ => ?_
  rw [stage, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have h1 : (256 * b + j) / 256 = b := by omega
  have h2 : (256 * b + j) % 256 = j := by omega
  have h3 : (256 * b + g % 256) / 256 = b := by omega
  have h4 : (256 * b + g % 256) % 256 = g % 256 := by omega
  simp only [F, h1, h2, h3, h4, mul_assoc]

end Refine.MoulinMajorityFull.Mixer
