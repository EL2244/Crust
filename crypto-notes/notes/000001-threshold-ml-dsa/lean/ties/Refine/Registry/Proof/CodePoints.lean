import Aggregate.Inner.Statement.RingCheckBase
import Refine.Registry.Proof.CodePowers

/-! # The points of the registry's cosets -/

namespace Refine.Registry.Code
open Finset Aggregate.Iop.Inner

theorem prime_bounds (π : Fin 2) : 1 < prime π ∧ prime π ≤ 2 ^ 32 ∧ (prime π - 1) % 8192 = 0 := by
  fin_cases π <;> simp [prime]

theorem gen_facts (π : Fin 2) : gen π ^ (prime π - 1) % prime π = 1 ∧ gen π ^ ((prime π - 1) / 2) % prime π = prime π - 1 := by
  fin_cases π <;> simp only [prime, gen] <;> constructor <;> decide +kernel

theorem natCast_pred (p : ℕ) (hp : 1 ≤ p) : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, ZMod.natCast_self]

theorem gen_zmod (π : Fin 2) : (gen π : ZMod (prime π)) ^ (prime π - 1) = 1 ∧
    (gen π : ZMod (prime π)) ^ ((prime π - 1) / 2) = -1 := by
  obtain ⟨h1, h2⟩ := gen_facts π
  have hp := (prime_bounds π).1
  constructor
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, h2, natCast_pred _ (by omega)]

theorem regPoint_val (π : Fin 2) (k y : ℕ) : (regPoint π (k, y)).val = pointAt (prime π) (gen π) k y := by
  rw [regPoint, pointAt, ← Nat.cast_pow, ZMod.val_natCast]

theorem brv13_digits (y : ℕ) : brv13 y = ∑ i ∈ range 13, (y / 2 ^ i % 2) * 2 ^ (12 - i) := by
  unfold brv13
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [testBit_div]
  rcases Nat.mod_two_eq_zero_or_one (y / 2 ^ i) with h | h <;> simp [h]

/-- The digits of q 2^t + r, for r < 2^t, are those of q 2^t and of r. -/
theorem digit_add (q r t i : ℕ) (hr : r < 2 ^ t) :
    (q * 2 ^ t + r) / 2 ^ i % 2 = (q * 2 ^ t) / 2 ^ i % 2 + r / 2 ^ i % 2 := by
  by_cases h : i < t
  · have e : q * 2 ^ t = (q * 2 ^ (t - i - 1) * 2) * 2 ^ i := by
      rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_add, show t - i - 1 + (i + 1) = t by omega]
    rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.mul_div_cancel _ (by positivity),
      Nat.add_mul_mod_self_right, Nat.mul_mod_left]
    simp
  · have e1 : r / 2 ^ i = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have e2 : (q * 2 ^ t + r) / 2 ^ i = q * 2 ^ t / 2 ^ i := by
      rw [show 2 ^ i = 2 ^ t * 2 ^ (i - t) by rw [← pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr,
        Nat.mul_div_cancel _ (by positivity), zero_add]
    rw [e1, e2]; simp

theorem brv13_add (q r t : ℕ) (hr : r < 2 ^ t) : brv13 (q * 2 ^ t + r) = brv13 (q * 2 ^ t) + brv13 r := by
  rw [brv13_digits, brv13_digits, brv13_digits, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [digit_add q r t i hr, add_mul]

/-- The reversed digits of r < 2^(13 - s): the top digit gives 2^s, and the others give multiples of 2^(s + 1). -/
theorem brv13_low (s r : ℕ) (hs : s < 13) (hr : r < 2 ^ (13 - s)) :
    ∃ K, brv13 r = (if r < 2 ^ (12 - s) then 0 else 2 ^ s) + 2 ^ (s + 1) * K := by
  rw [brv13_digits]
  have split : range 13 = range (12 - s + 1 + s) := by congr 1; omega
  rw [split, Finset.sum_range_add, Finset.sum_range_succ]
  have high : ∑ j ∈ range s, r / 2 ^ (12 - s + 1 + j) % 2 * 2 ^ (12 - (12 - s + 1 + j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  have top : r / 2 ^ (12 - s) % 2 * 2 ^ (12 - (12 - s)) = if r < 2 ^ (12 - s) then 0 else 2 ^ s := by
    rw [show 12 - (12 - s) = s by omega]
    have h2 : 2 ^ (13 - s) = 2 ^ (12 - s) * 2 := by rw [← pow_succ]; congr 1; omega
    split_ifs with c
    · rw [Nat.div_eq_of_lt c]; simp
    · have : r / 2 ^ (12 - s) = 1 := by
        have := Nat.div_lt_iff_lt_mul (show 0 < 2 ^ (12 - s) by positivity) |>.2 (show r < 2 * 2 ^ (12 - s) by rw [mul_comm, ← h2]; exact hr)
        have := (Nat.le_div_iff_mul_le (show 0 < 2 ^ (12 - s) by positivity)).2 (show 1 * 2 ^ (12 - s) ≤ r by omega)
        omega
      rw [this]; simp
  refine ⟨∑ i ∈ range (12 - s), r / 2 ^ i % 2 * 2 ^ (11 - s - i), ?_⟩
  rw [high, add_zero, top, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [show 12 - i = s + 1 + (11 - s - i) by omega, pow_add]; ring

theorem m_facts (π : Fin 2) : 8192 * ((prime π - 1) / 8192) = prime π - 1 ∧
    4096 * ((prime π - 1) / 8192) = (prime π - 1) / 2 := by
  fin_cases π <;> simp [prime]

theorem points_z (π : Fin 2) (k y : ℕ) : regPoint π (k, y) ^ 8192 = regPoint π (k, 0) ^ 8192 := by
  obtain ⟨g1, -⟩ := gen_zmod π
  obtain ⟨h1, -⟩ := m_facts π
  simp only [regPoint]
  rw [← pow_mul, ← pow_mul, add_mul, pow_add, show brv13 0 = 0 by decide, zero_mul, add_zero,
    show brv13 y * ((prime π - 1) / 8192) * 8192 = (8192 * ((prime π - 1) / 8192)) * brv13 y by ring, h1,
    show (gen π : ZMod (prime π)) ^ ((prime π - 1) * brv13 y) = 1 by rw [pow_mul, g1, one_pow], mul_one]

theorem points_split (π : Fin 2) (k s y : ℕ) (hs : s < 13) :
    regPoint π (k, y) ^ 2 ^ (12 - s) = (if y % 2 ^ (13 - s) < 2 ^ (12 - s) then 1 else -1) *
      regPoint π (k, y / 2 ^ (13 - s) * 2 ^ (13 - s)) ^ 2 ^ (12 - s) := by
  obtain ⟨g1, g2⟩ := gen_zmod π
  obtain ⟨h1, h2⟩ := m_facts π
  have hr := Nat.mod_lt y (show 0 < 2 ^ (13 - s) by positivity)
  obtain ⟨K, hK⟩ := brv13_low s (y % 2 ^ (13 - s)) hs hr
  have hy' : y = y / 2 ^ (13 - s) * 2 ^ (13 - s) + y % 2 ^ (13 - s) := by
    have := Nat.div_add_mod y (2 ^ (13 - s)); rw [mul_comm] at this; omega
  have hb := brv13_add (y / 2 ^ (13 - s)) (y % 2 ^ (13 - s)) (13 - s) hr
  rw [← hy'] at hb
  simp only [regPoint]
  set m := (prime π - 1) / 8192
  set g : ZMod (prime π) := (gen π : ZMod (prime π))
  rw [← pow_mul, ← pow_mul, hb, hK]
  have e1 : 2 ^ s * 2 ^ (12 - s) = 4096 := by rw [← pow_add, show s + (12 - s) = 12 by omega]; rfl
  have e2 : 2 ^ (s + 1) * 2 ^ (12 - s) = 8192 := by rw [← pow_add, show s + 1 + (12 - s) = 13 by omega]; rfl
  split_ifs with c
  · rw [one_mul, zero_add,
      show (k + (brv13 (y / 2 ^ (13 - s) * 2 ^ (13 - s)) + 2 ^ (s + 1) * K) * m) * 2 ^ (12 - s) =
        (k + brv13 (y / 2 ^ (13 - s) * 2 ^ (13 - s)) * m) * 2 ^ (12 - s) + K * (8192 * m) by rw [← e2]; ring,
      h1, pow_add, mul_comm K, show g ^ ((prime π - 1) * K) = 1 by rw [pow_mul, g1, one_pow], mul_one]
  · rw [show (k + (brv13 (y / 2 ^ (13 - s) * 2 ^ (13 - s)) + (2 ^ s + 2 ^ (s + 1) * K)) * m) * 2 ^ (12 - s) =
        (k + brv13 (y / 2 ^ (13 - s) * 2 ^ (13 - s)) * m) * 2 ^ (12 - s) + 4096 * m + K * (8192 * m) by
          rw [← e1, ← e2]; ring,
      h1, h2, pow_add, pow_add, g2, mul_comm K, show g ^ ((prime π - 1) * K) = 1 by rw [pow_mul, g1, one_pow], mul_one]
    ring

theorem powList_eq (n : ℕ) : powList n = (List.range (np n)).map (powExp n) := by
  have hc : 1 ≤ 2 ^ (n / 2) := Nat.one_le_two_pow
  refine List.ext_getElem (by simp [powList, np]; omega) fun j h1 h2 => ?_
  have hj : j < 14 + 2 * (2 ^ (n / 2) - 1) := by simpa [np] using h2
  rw [List.getElem_map, List.getElem_range, powExp]
  simp only [powList]
  by_cases a : j < 7
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), if_pos a]; simp
  by_cases b : j < 14
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by simp; omega), if_neg a, if_pos b]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    omega
  by_cases c : j < 14 + (2 ^ (n / 2) - 1)
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega), if_neg a, if_neg b, if_pos c]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, List.length_append]
    omega
  · rw [List.getElem_append_right (by simp; omega), if_neg a, if_neg b, if_neg c]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, List.length_append, pow_add]
    rw [show j - (7 + 7 + (2 ^ (n / 2) - 1)) + 1 = j - 13 - (2 ^ (n / 2) - 1) by omega]; ring

end Refine.Registry.Code
