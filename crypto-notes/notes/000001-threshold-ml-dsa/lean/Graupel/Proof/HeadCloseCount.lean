import Graupel.Proof.HeadFourMean
open Graupel.Rejection
namespace Graupel.Proof.Head.Count
open Finset

theorem digit_sum {α : Type} [Fintype α] (f : α → ℕ) (b i : ℕ) (hb : Fintype.card α < b) :
    (∑ a, b ^ f a) / b ^ i % b = #{a | f a = i} := by
  have b0 : 0 < b := by omega
  have e : ∑ a, b ^ f a = ∑ a with f a < i, b ^ f a + b ^ i * (#{a | f a = i} + b * ∑ a with i < f a, b ^ (f a - (i + 1))) := by
    rw [card_filter, sum_filter, sum_filter, mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy (f a) i with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg h.not_gt, if_neg h.ne', if_pos h, hk, show i + k + 1 - (i + 1) = k by omega]; ring
  have low : ∑ a with f a < i, b ^ f a < b ^ i := by
    cases i with
    | zero => simp
    | succ i =>
      calc _ ≤ #{a | f a < i + 1} • b ^ i := sum_le_card_nsmul _ _ _ fun a ha =>
            Nat.pow_le_pow_right b0 (Nat.lt_succ_iff.1 (mem_filter.1 ha).2)
        _ < b * b ^ i := Nat.mul_lt_mul_of_pos_right ((card_le_univ _).trans_lt hb) (by positivity)
        _ = _ := by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt low, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ((card_le_univ _).trans_lt hb)]

def digit (B n i : ℕ) : ℕ := n / 2 ^ (B * i) % 2 ^ B
theorem digit_mod (B n : ℕ) {i k : ℕ} (h : i < k) : digit B (n % 2 ^ (B * k)) i = digit B n i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [digit, show B * (i + j + 1) = B * i + (B + B * j) by ring, pow_add, Nat.mod_mul_right_div_self, pow_add,
    Nat.mod_mul_right_mod, digit]
theorem digit_div (B n i k : ℕ) : digit B (n / 2 ^ (B * k)) i = digit B n (k + i) := by
  rw [digit, Nat.div_div_eq_div_mul, ← pow_add, ← mul_add, digit]
noncomputable def digits (B c d : ℕ) : ℕ → List ℕ → List ℕ :=
  Nat.rec (fun n l => Nat.shiftRight (Nat.mod n (Nat.shiftLeft 1 B)) c :: l)
    (fun d k n l => k (Nat.mod n (Nat.shiftLeft 1 (Nat.shiftLeft B d))) (k (Nat.shiftRight n (Nat.shiftLeft B d)) l)) d
theorem digits_eq (B c d : ℕ) : ∀ n l, digits B c d n l = (List.range' 0 (2 ^ d)).map (fun i => digit B n i / 2 ^ c) ++ l := by
  induction d with
  | zero =>
    intro n l
    show (n % 1 <<< B) >>> c :: l = _
    simp [digit, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]
  | succ d ih =>
    intro n l
    show digits B c d (n % 1 <<< (B <<< d)) (digits B c d (n >>> (B <<< d)) l) = _
    rw [ih, ih, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_succ, mul_two,
      ← List.range'_append_1, List.map_append, List.append_assoc]
    congr 1
    · exact List.map_congr_left fun i hi => by rw [digit_mod _ _ (by simpa using hi)]
    · rw [zero_add, List.range'_eq_map_range (s := 2 ^ d), List.map_map, List.range_eq_range']
      congr 1
      exact List.map_congr_left fun i _ => by rw [digit_div]; rfl

def gen (B : ℕ) : ℕ := (∑ a : ZP, 2 ^ (B * (step0 a + 137).toNat)) * ∑ a : ZP, 2 ^ (B * (step1 a + 202).toNat)
def count (n : ℕ) (x : ℤ) : ℕ := #{φ : UnitDraws n | unitSum φ = x}
theorem card_units (n : ℕ) : Fintype.card (UnitDraws n) = 591361 ^ n := by simp [ZMod.card, P]
theorem mass_eq (n : ℕ) (x : ℤ) : mass n x = count n x / 591361 ^ n := by
  rw [mass, uniformMean, card_units, count, card_filter]; push_cast; rfl
theorem low_ends : ∀ a : ZP, 0 ≤ step0 a + 137 ∧ 0 ≤ step1 a + 202 := by decide +kernel
theorem count_eq (B n x : ℕ) (h : 591361 ^ n < 2 ^ B) : count n x = digit B (gen B ^ n) (339 * n + x) := by
  let f (φ : UnitDraws n) : ℕ := ∑ i, ((step0 (φ i).1 + 137).toNat + (step1 (φ i).2 + 202).toNat)
  have e : gen B ^ n = ∑ φ, (2 ^ B) ^ f φ := by
    rw [gen, sum_mul_sum, ← Fintype.sum_prod_type', Fintype.sum_pow]
    refine sum_congr rfl fun φ _ => ?_
    simp only [f, ← prod_pow_eq_pow_sum, pow_add, pow_mul]
  have v (φ : UnitDraws n) : (f φ : ℤ) = unitSum φ + 339 * n := by
    simp only [f, unitSum, unitValue, Nat.cast_sum, Nat.cast_add, Int.toNat_of_nonneg (low_ends _).1,
      Int.toNat_of_nonneg (low_ends _).2]
    rw [show (339 * n : ℤ) = ∑ _i : Fin n, 339 by simp [mul_comm], ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [digit, e, pow_mul, digit_sum f _ _ ((card_units n).trans_lt h), count]
  exact congrArg card (filter_congr fun φ _ => by have := v φ; omega)

theorem mass_neg (n : ℕ) (x : ℤ) : mass n (-x) = mass n x := by
  rw [mass, mass, ← Four.mean_equiv (Equiv.neg (UnitDraws n))]
  refine Four.mean_congr fun φ => ?_
  have : unitSum (Equiv.neg _ φ) = -unitSum φ := by simp [unitSum, Four.unit_neg]
  simp only [this, neg_inj]
theorem mass_nonneg (n : ℕ) (x : ℤ) : 0 ≤ mass n x := by rw [mass_eq]; positivity
theorem mass_sum (n : ℕ) (s : Finset ℤ) : ∑ x ∈ s, mass n x ≤ 1 := by
  simp only [mass_eq]
  rw [← sum_div, div_le_one (by positivity)]
  have : ∑ x ∈ s, count n x ≤ 591361 ^ n := by
    rw [← card_units]
    refine le_trans (le_of_eq ?_) (card_le_univ (univ.filter fun φ : UnitDraws n => unitSum φ ∈ s))
    rw [card_eq_sum_card_fiberwise (s := univ.filter fun φ : UnitDraws n => unitSum φ ∈ s) (t := s) (f := unitSum)
      fun φ h => (mem_filter.1 (mem_coe.1 h)).2]
    refine sum_congr rfl fun x hx => congrArg card ?_
    ext φ; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => ⟨h ▸ hx, h⟩, fun h => h.2⟩
  exact_mod_cast this
theorem even_sum {f : ℤ → ℝ} (h : ∀ x, f (-x) = f x) (n : ℕ) :
    ∑ x ∈ Icc (-n : ℤ) n, f x = 2 * ∑ i ∈ range (n + 1), f i - f 0 := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    have e : Icc (-(n + 1 : ℕ) : ℤ) (n + 1 : ℕ) = insert (-(n + 1 : ℕ) : ℤ) (insert ((n + 1 : ℕ) : ℤ) (Icc (-n : ℤ) n)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [e, sum_insert (by simp only [mem_Icc, mem_insert]; omega), sum_insert (by simp only [mem_Icc]; omega), ih, h,
      sum_range_succ _ (n + 1)]
    ring
end Graupel.Proof.Head.Count
