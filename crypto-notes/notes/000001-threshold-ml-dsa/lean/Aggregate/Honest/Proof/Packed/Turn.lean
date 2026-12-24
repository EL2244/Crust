import Aggregate.Honest.Proof.Packed.Lanes

/-! # The swap of members and lanes -/

namespace Aggregate.Honest.Packed

theorem mask_has : ∀ d < 8, Has 128 (mask d) fun i => if i < 512 ∧ i / 2 ^ d % 2 = 0 then 2 ^ 128 - 1 else 0 := by
  have a : ∀ d < 8, ∀ i < 512, dig 128 (mask d) i = if i / 2 ^ d % 2 = 0 then 2 ^ 128 - 1 else 0 := by decide +kernel
  have b : ∀ d < 8, mask d < 2 ^ (128 * 512) := by decide +kernel
  intro d hd i
  by_cases hi : i < 512
  · simp only [a d hd i hi, hi, true_and]
  · rw [dig_eq, Nat.div_eq_of_lt ((b d hd).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp [hi]

theorem and_ones (x i : ℕ) : dig 128 x i &&& 2 ^ 128 - 1 = dig 128 x i := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (dig_lt _ _ _)]

theorem getD_zip (f : ℕ → ℕ → ℕ) {a b : List ℕ} {j : ℕ} (ha : j < a.length) (hb : j < b.length) :
    (List.zipWith f a b).getD j 0 = f (a.getD j 0) (b.getD j 0) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]

theorem turn_spec : ∀ d ≤ 8, ∀ (l : List ℕ) (k : List ℕ → Bool), l.length = 2 ^ d → turn false d l k = true →
    ∃ x, k x = true ∧ x.length = 2 ^ d ∧ ∀ r < 2 ^ d, ∀ i < 512,
      dig 128 (x.getD r 0) i = dig 128 (l.getD (i % 2 ^ d) 0) (i / 2 ^ d * 2 ^ d + r)
  | 0, _, l, k, hl, h => ⟨l, h, hl, fun r hr i _ => by obtain rfl : r = 0 := by omega
                                                       simp [Nat.mod_one]⟩
  | d + 1, hd, l, k, hl, h => by
    obtain ⟨-, h⟩ := both_eq h
    obtain ⟨-, h⟩ := both_eq h
    have P : Nat.pow (nat_lit 2) d = 2 ^ d := rfl
    have S : Nat.shiftLeft (nat_lit 128) d = 128 * 2 ^ d := Nat.shiftLeft_eq _ _
    rw [P, S] at h
    have la : (l.take (2 ^ d)).length = 2 ^ d := by rw [List.length_take, hl, pow_succ]; omega
    have lb : (l.drop (2 ^ d)).length = 2 ^ d := by rw [List.length_drop, hl, pow_succ]; omega
    obtain ⟨x, h, lx, hx⟩ := turn_spec d (by omega) _ _ (by rw [List.length_zipWith, la, lb, min_self]) h
    obtain ⟨y, h, ly, hy⟩ := turn_spec d (by omega) _ _ (by rw [List.length_zipWith, la, lb, min_self]) h
    refine ⟨x ++ y, h, by rw [List.length_append, lx, ly, pow_succ]; omega, fun r hr i hi => ?_⟩
    have M := mask_has d (by omega)
    have ta : ∀ j < 2 ^ d, (l.take (2 ^ d)).getD j 0 = l.getD j 0 := fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]
    have tb : ∀ j, (l.drop (2 ^ d)).getD j 0 = l.getD (2 ^ d + j) 0 := fun j => by simp [List.getD_eq_getElem?_getD]
    have lt : i % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
    by_cases c : r < 2 ^ d
    · rw [List.getD_append _ _ _ _ (by omega), hx r c i hi, getD_zip _ (by omega) (by omega), ta _ lt, tb]
      simp only [Nat.lor_eq, Nat.land_eq, Nat.shiftLeft_eq', dig_or, dig_and, dig_left, M _]
      have : d < 8 := by omega
      by_cases e : i / 2 ^ d % 2 = 0
      · rw [if_pos (by interval_cases d <;> omega), and_ones, show i % 2 ^ (d + 1) = i % 2 ^ d by interval_cases d <;> omega,
          show i / 2 ^ (d + 1) * 2 ^ (d + 1) = i / 2 ^ d * 2 ^ d by interval_cases d <;> omega]
        split_ifs with a b
        · simp
        · interval_cases d <;> omega
        · simp
      · rw [if_neg (by interval_cases d <;> omega), if_neg (by interval_cases d <;> omega), if_pos (by interval_cases d <;> omega), and_ones,
          show i % 2 ^ (d + 1) = 2 ^ d + i % 2 ^ d by interval_cases d <;> omega,
          show i / 2 ^ (d + 1) * 2 ^ (d + 1) + r = i / 2 ^ d * 2 ^ d + r - 2 ^ d by interval_cases d <;> omega]
        simp
    · have c' : r - 2 ^ d < 2 ^ d := by rw [pow_succ] at hr; omega
      rw [List.getD_append_right _ _ _ _ (by omega), lx, hy _ c' i hi, getD_zip _ (by omega) (by omega), ta _ lt, tb]
      simp only [Nat.lor_eq, Nat.land_eq, Nat.shiftLeft_eq', Nat.shiftRight_eq, dig_or, dig_and, dig_left, dig_right, M _]
      have : d < 8 := by omega
      by_cases e : i / 2 ^ d % 2 = 0
      · rw [if_pos (by interval_cases d <;> omega), and_ones, show i % 2 ^ (d + 1) = i % 2 ^ d by interval_cases d <;> omega,
          show i / 2 ^ (d + 1) * 2 ^ (d + 1) + r = i / 2 ^ d * 2 ^ d + (r - 2 ^ d) + 2 ^ d by interval_cases d <;> omega]
        split_ifs with a b
        · simp
        · interval_cases d <;> omega
        · simp
      · rw [if_neg (by interval_cases d <;> omega), if_neg (by interval_cases d <;> omega), if_pos (by interval_cases d <;> omega), and_ones,
          show i % 2 ^ (d + 1) = 2 ^ d + i % 2 ^ d by interval_cases d <;> omega,
          show i / 2 ^ (d + 1) * 2 ^ (d + 1) + r = i / 2 ^ d * 2 ^ d + (r - 2 ^ d) by interval_cases d <;> omega]
        simp

end Aggregate.Honest.Packed
