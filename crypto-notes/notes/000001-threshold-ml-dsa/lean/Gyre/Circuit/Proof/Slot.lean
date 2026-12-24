import Gyre.Circuit.Proof.Small
/-! # The test of a slot: the product of its factors is a non-residue exactly if its number lies below `q` -/
noncomputable section
namespace Gyre.Circuit
open Common Classical Finset

theorem sum_lt_iff (c : ℕ → ℕ) (hc : ∀ i, c i ≤ 1) :
    ∑ i ∈ range 23, c i * 2 ^ i < 8380417 ↔ ¬ (∑ i ∈ range 10, c (13 + i) = 10 ∧ ∑ i ∈ range 13, c i ≠ 0) := by
  have hp (i j : ℕ) (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h
  have h1 : ∑ i ∈ range 10, (c (13 + i) * 2 ^ (13 + i) + 2 ^ 13) ≤ ∑ i ∈ range 10, (2 ^ (13 + i) + 2 ^ 13 * c (13 + i)) :=
    sum_le_sum fun i _ => by
      have := hp 13 (13 + i) (by omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc (13 + i)) with h | h <;> rw [h] <;> omega
  have h2 : ∑ i ∈ range 10, (2 ^ (13 + i) + 2 ^ 22 * c (13 + i)) ≤ ∑ i ∈ range 10, (c (13 + i) * 2 ^ (13 + i) + 2 ^ 22) :=
    sum_le_sum fun i hi => by
      have := hp (13 + i) 22 (by have := mem_range.1 hi; omega)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hc (13 + i)) with h | h <;> rw [h] <;> omega
  have h3 : ∑ i ∈ range 13, c i ≤ ∑ i ∈ range 13, c i * 2 ^ i :=
    sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (by positivity)
  have h4 : ∑ i ∈ range 13, c i * 2 ^ i ≤ ∑ i ∈ range 13, 2 ^ i :=
    sum_le_sum fun i _ => by simpa using hc i
  have h5 : ∑ i ∈ range 13, c i * 2 ^ i ≤ ∑ i ∈ range 13, 2 ^ 12 * c i :=
    sum_le_sum fun i hi => by
      rw [mul_comm]
      exact Nat.mul_le_mul_right _ (hp i 12 (by have := mem_range.1 hi; omega))
  have h6 : ∑ i ∈ range 10, c (13 + i) ≤ 10 := by simpa using sum_le_card_nsmul (range 10) _ 1 fun i _ => hc (13 + i)
  have e1 : ∑ i ∈ range 10, 2 ^ (13 + i) = 8380416 := by decide
  have e2 : ∑ i ∈ range 13, 2 ^ i = 8191 := by decide
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, e1, sum_const, card_range, smul_eq_mul] at h1 h2
  rw [e2] at h4
  rw [← mul_sum] at h5
  rw [show 23 = 13 + 10 from rfl, sum_range_add]
  omega
theorem first_factor (n : ℕ) (h : n ≤ 10) : legendreSym q (296 + n) = if n = 10 then -1 else 1 := by
  interval_cases n <;> norm_num
theorem second_factor (m : ℕ) (h : m ≤ 23) : legendreSym q (941781 + m) = if m = 23 then 1 else -1 := by
  interval_cases m <;> norm_num
theorem product_iff (top low : ℕ) (ht : top ≤ 10) (hl : low ≤ 13) :
    ¬ IsSquare ((296 + top : Fq) * (941781 + top + (13 - low))) ↔ ¬ (top = 10 ∧ low ≠ 0) := by
  have e : (296 + top : Fq) * (941781 + top + (13 - low)) =
      (((296 + top) * (941781 + (top + (13 - low) : ℕ)) : ℤ) : Fq) := by
    push_cast [Nat.cast_sub hl]
    ring
  rw [e, ← legendreSym.eq_neg_one_iff, legendreSym.mul, first_factor top ht, second_factor _ (by omega)]
  split_ifs <;> simp <;> omega
theorem sum_bits (V n : ℕ) : ∑ i ∈ range n, V / 2 ^ i % 2 * 2 ^ i = V % 2 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, mul_comm]

/-- The product of the two factors of slot `s`. -/
def slotX (β : ℕ → Fq) (s : ℕ) : Fq := factor β (2 * s) * factor β (2 * s + 1)
theorem slotX_iff {β : ℕ → Fq} {s V : ℕ} (hV : V < 2 ^ 23) (h : ∀ j < 23, β (23 * s + j) = bitAt V j) :
    ¬ IsSquare (slotX β s) ↔ V < q := by
  have hc (i : ℕ) : V / 2 ^ i % 2 ≤ 1 := by omega
  have e1 : ones β (23 * s + 13) 10 = (∑ i ∈ range 10, V / 2 ^ (13 + i) % 2 : ℕ) := by
    rw [ones, Nat.cast_sum]; exact sum_congr rfl fun j hj => by rw [add_assoc, h _ (by have := mem_range.1 hj; omega)]; rfl
  have e2 : ones β (23 * s) 13 = (∑ i ∈ range 13, V / 2 ^ i % 2 : ℕ) := by
    rw [ones, Nat.cast_sum]; exact sum_congr rfl fun j hj => by rw [h _ (by have := mem_range.1 hj; omega)]; rfl
  have key := (sum_lt_iff (fun i => V / 2 ^ i % 2) hc).trans (product_iff _ _
    (by simpa using sum_le_card_nsmul (range 10) _ 1 fun i _ => hc (13 + i))
    (by simpa using sum_le_card_nsmul (range 13) _ 1 fun i _ => hc i)).symm
  rw [sum_bits, Nat.mod_eq_of_lt hV] at key
  rw [slotX, factor, factor, show 2 * s / 2 = s by omega, show (2 * s + 1) / 2 = s by omega, if_pos (by omega),
    if_neg (by omega), e1, e2, const_eq, const_eq, const_eq]
  refine Iff.trans (iff_of_eq (congrArg (¬ IsSquare ·) ?_)) key.symm
  generalize (∑ i ∈ range 10, V / 2 ^ (13 + i) % 2) = top
  generalize (∑ i ∈ range 13, V / 2 ^ i % 2) = low
  push_cast; ring
theorem factor_congr {β β' : ℕ → Fq} {i : ℕ} (h : ∀ j < 23, β (23 * (i / 2) + j) = β' (23 * (i / 2) + j)) :
    factor β i = factor β' i := by
  have e1 : ones β (23 * (i / 2) + 13) 10 = ones β' (23 * (i / 2) + 13) 10 :=
    sum_congr rfl fun j hj => by rw [add_assoc, h _ (by have := mem_range.1 hj; omega)]
  have e2 : ones β (23 * (i / 2)) 13 = ones β' (23 * (i / 2)) 13 :=
    sum_congr rfl fun j hj => h _ (by have := mem_range.1 hj; omega)
  rw [factor, factor, e1, e2]
theorem slotX_congr {β β' : ℕ → Fq} {s : ℕ} (h : ∀ j < 23, β (23 * s + j) = β' (23 * s + j)) : slotX β s = slotX β' s := by
  rw [slotX, slotX, factor_congr (β' := β') (by rwa [show 2 * s / 2 = s by omega]),
    factor_congr (β := β) (β' := β') (by rwa [show (2 * s + 1) / 2 = s by omega])]

/-- A square root of `10 X`. Since 10 is a non-residue, it exists for each non-residue `X`. -/
def gauge (X : Fq) : Fq := root (10 * X)
theorem gauge_sq {X : Fq} (h : ¬ IsSquare X) : gauge X * gauge X = 10 * X := by
  have h10 : quadraticChar Fq 10 = -1 := by
    have : legendreSym q 10 = -1 := by norm_num
    simpa [legendreSym] using this
  have hX := quadraticChar_neg_one_iff_not_isSquare.2 h
  have h0 : 10 * X ≠ 0 := fun e => by
    have := congrArg (quadraticChar Fq) e
    rw [map_mul, h10, hX] at this; simp at this
  exact root_sq ((quadraticChar_one_iff_isSquare h0).1 (by rw [map_mul, h10, hX]; norm_num))
theorem gauge_ne {X : Fq} (h : ¬ IsSquare X) : gauge X ≠ 0 := fun e => by
  have := gauge_sq h
  rw [e, mul_zero, eq_comm, mul_eq_zero] at this
  rcases this with h0 | rfl
  exacts [absurd h0 (by decide +kernel), h IsSquare.zero]
/-- The scale that keeps the opened test when the slot's product moves from `X` to `X'`. -/
theorem rescale {s X X' : Fq} (h : ¬ IsSquare X) (h' : ¬ IsSquare X') :
    (s * gauge X / gauge X') ^ 2 * X' = s ^ 2 * X := by
  have e := gauge_sq h; have e' := gauge_sq h'; have n' := gauge_ne h'
  generalize gauge X = g at *
  generalize gauge X' = g' at *
  field_simp
  linear_combination s ^ 2 * (X' * e - X * e')
theorem not_isSquare_of_test {s X : Fq} (h : ¬ IsSquare (s ^ 2 * X)) : ¬ IsSquare X := fun e => h ((IsSquare.sq s).mul e)
end Gyre.Circuit
