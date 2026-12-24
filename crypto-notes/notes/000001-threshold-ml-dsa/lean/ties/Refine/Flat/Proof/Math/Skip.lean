import Refine.Flat.Proof.Math.Fixed
/-! # Lagrange weights and the skip round by subspace polynomials -/
noncomputable section
namespace Refine.Flat.Forms
open Finset Polynomial Aggregate.Iop Aggregate.Iop.Inner Aggregate.Iop.Fields

variable {E : Type} [Field E] [Algebra K E]

/-- The subspace polynomials, and a product of the first n of them, each moved by a constant. -/
def subP : ℕ → E[X]
  | 0 => X
  | k + 1 => (subP k ^ 2 + subP k) * C (up (stepW.getD k 0))
@[inherit_doc subP]
def moved (n : ℕ) (c : ℕ → E) : E[X] := ∏ k ∈ range n, (subP k + C (c k))

theorem eval_subP (z : E) : ∀ k, (subP k).eval z = sub z k
  | 0 => eval_X
  | k + 1 => by simp only [subP, sub, eval_mul, eval_add, eval_pow, eval_C, eval_subP z k]
theorem subP_le : ∀ k, (subP k : E[X]).natDegree ≤ 2 ^ k
  | 0 => natDegree_X_le
  | k + 1 => by
    have := subP_le k
    refine (natDegree_mul_C_le _ _).trans ((natDegree_add_le _ _).trans (max_le ?_ (by omega)))
    exact natDegree_pow_le.trans (by omega)
theorem shift_le (k : ℕ) (c : E) : (subP k + C c).natDegree ≤ 2 ^ k := by rw [natDegree_add_C]; exact subP_le k
theorem moved_le (c : ℕ → E) : ∀ n, (moved n c).natDegree ≤ 2 ^ n - 1
  | 0 => by simp [moved]
  | n + 1 => by
    have := moved_le c n
    have := shift_le n (c n)
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [moved, prod_range_succ, ← moved]
    exact natDegree_mul_le.trans (by omega)
theorem moved_top (c c' : ℕ → E) : ∀ n, (moved n c).coeff (2 ^ n - 1) = (moved n c').coeff (2 ^ n - 1)
  | 0 => rfl
  | n + 1 => by
    have h : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e (c : ℕ → E) : (moved (n + 1) c).coeff (2 ^ (n + 1) - 1) =
        (moved n c).coeff (2 ^ n - 1) * (subP n : E[X]).coeff (2 ^ n) := by
      rw [moved, prod_range_succ, ← moved, show 2 ^ (n + 1) - 1 = 2 ^ n - 1 + 2 ^ n by omega,
        coeff_mul_add_eq_of_natDegree_le (moved_le c n) (shift_le n (c n)), coeff_add, coeff_C_of_ne_zero (by omega), add_zero]
    rw [e, e, moved_top c c' n]

/-- The factor of order k for a point whose bits from k on are u. -/
def factor (z : E) (k u : ℕ) : E := sub z k + up (1 ^^^ whatW k (u / 2)) + if u % 2 = 1 then 1 else 0
/-- The product of the first n factors for the point i. -/
def weight (z : E) (n i : ℕ) : E := ∏ k ∈ range n, factor z k (i >>> k)

theorem top_bit {n i j : ℕ} (hi : i < 2 ^ n) (hj : j < 2 ^ n) (h : i ≠ j) :
    ∃ k < n, i >>> (k + 1) = j >>> (k + 1) ∧ i.testBit k ≠ j.testBit k := by
  have h0 : i ^^^ j ≠ 0 := fun e => h (Nat.xor_eq_zero_iff.1 e)
  refine ⟨(i ^^^ j).log2, (Nat.log2_lt h0).2 (Nat.xor_lt_two_pow hi hj), ?_, ?_⟩
  · rw [← Nat.xor_eq_zero_iff, ← Nat.shiftRight_xor_distrib, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt Nat.lt_log2_self
  · have := Nat.testBit_log2 h0
    rw [Nat.testBit_xor] at this
    intro e
    simp [e] at this
theorem bit_iff (i k : ℕ) : i >>> k % 2 = 1 ↔ i.testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_eq]

variable [CharP E 2] {B : Bool8 K E} (h : Words B)
omit [CharP E 2] in
theorem eval_moved (z : E) (n i : ℕ) :
    (moved n fun k => up (1 ^^^ whatW k (i >>> k / 2)) + if i >>> k % 2 = 1 then 1 else 0).eval z = weight z n i := by
  simp only [moved, weight, factor, eval_prod, eval_add, eval_C, eval_subP, add_assoc]
include h
theorem factor_point {k i j : ℕ} (hk : k < 7) (hj : j < 128) (e : i >>> (k + 1) = j >>> (k + 1)) :
    factor (B.f8 j) k (i >>> k) = if i.testBit k = j.testBit k then 1 else 0 := by
  have two : ∀ x : E, x + x = 0 := CharTwo.add_self_eq_zero
  rw [factor, h.f8, sub_up, subW_bits k hk j hj, ← Nat.shiftRight_succ, e, up_xor, up_xor, up_one]
  simp only [bit_iff]
  cases i.testBit k <;> cases j.testBit k <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, up_zero, up_one]
  · linear_combination two (up (whatW k (j >>> (k + 1))))
  · linear_combination two (up (whatW k (j >>> (k + 1)))) + two 1
  · linear_combination two (up (whatW k (j >>> (k + 1)))) + two 1
  · linear_combination two (up (whatW k (j >>> (k + 1)))) + two 1
theorem weight_point {n i j : ℕ} (hn : n ≤ 7) (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    weight (B.f8 j) n i = if i = j then 1 else 0 := by
  have hj' : j < 128 := hj.trans_le (Nat.pow_le_pow_right (by norm_num) hn)
  split
  · subst j
    exact prod_eq_one fun k hk => by rw [factor_point h (by have := mem_range.1 hk; omega) hj' rfl, if_pos rfl]
  · obtain ⟨k, hk, e, b⟩ := top_bit hi hj ‹_›
    exact prod_eq_zero (mem_range.2 hk) (by rw [factor_point h (by omega) hj' e, if_neg b])
theorem f8_inj {m : ℕ} (hm : m ≤ 128) : Set.InjOn B.f8 (range m : Finset ℕ) := fun i hi j hj e => by
  have hi := mem_range.1 (mem_coe.1 hi)
  have hj := mem_range.1 (mem_coe.1 hj)
  have a := weight_point h le_rfl (i := i) (j := i) (by omega) (by omega)
  have b := weight_point h le_rfl (i := i) (j := j) (by omega) (by omega)
  by_contra c
  rw [← e, a, if_pos rfl, if_neg c] at b
  exact one_ne_zero b

theorem lag_eq (z : E) {i : ℕ} (hi : i < 64) : B.lag z i = weight z 6 i := by
  have inj := f8_inj h (m := 64) (by norm_num)
  rw [Bool8.lag, ← eval_moved]
  congr 1
  refine eq_of_degrees_lt_of_eval_index_eq _ inj ?_ ?_ fun j hj => ?_
  · rw [Lagrange.degree_basis inj (mem_range.2 hi), card_range]
    exact_mod_cast (by norm_num : 64 - 1 < 64)
  · refine degree_le_natDegree.trans_lt ?_
    rw [card_range]
    exact_mod_cast (moved_le _ 6).trans_lt (by norm_num)
  · rw [eval_moved, weight_point h (by norm_num) hi (mem_range.1 hj)]
    split
    · subst j; exact Lagrange.eval_basis_self inj hj
    · exact Lagrange.eval_basis_of_ne ‹_› hj

theorem skip_eq (g : ℕ → E) (z : E) : B.skip (fun i => g i) z =
    (∑ m ∈ range 64, (if m < 63 then g m else ∑ l ∈ range 63, g l) * weight z 6 (64 + m)) * sub z 6 := by
  have two : ∀ x : E, x + x = 0 := CharTwo.add_self_eq_zero
  let Q (i : ℕ) : E[X] := moved 7 fun k => up (1 ^^^ whatW k (i >>> k / 2)) + if i >>> k % 2 = 1 then 1 else 0
  have hQ (x : E) (i : ℕ) : (Q i).eval x = weight x 7 i := eval_moved x 7 i
  have top (m : ℕ) (hm : m < 64) : weight z 7 (64 + m) = weight z 6 (64 + m) * sub z 6 := by
    have : (64 + m) >>> 6 = 1 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [weight, prod_range_succ, ← weight, this, factor, show 1 / 2 = 0 from rfl, whatW_six, if_pos rfl, Nat.xor_zero, up_one,
      add_assoc, two, add_zero]
  have e : ∑ m ∈ range 63, C (g m) * (Q (64 + m) - Q 127) =
      Lagrange.interpolate (range 127) B.f8 fun i => if i < 64 then 0 else point (fun i : Fin 63 => g i) (i - 64) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ (f8_inj h (by norm_num)) ?_ fun j hj => ?_
    · rw [card_range, ← mem_degreeLT]
      refine Submodule.sum_mem _ fun m _ => ?_
      rw [← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (mem_degreeLT.2 ((degree_lt_iff_coeff_zero _ _).2 fun d hd => ?_))
      rw [coeff_sub, sub_eq_zero]
      rcases hd.eq_or_lt with rfl | hd
      · exact moved_top _ _ 7
      · rw [coeff_eq_zero_of_natDegree_lt ((moved_le _ 7).trans_lt hd), coeff_eq_zero_of_natDegree_lt ((moved_le _ 7).trans_lt hd)]
    · have hj := mem_range.1 hj
      have w (m : ℕ) (hm : m ∈ range 63) : (C (g m) * (Q (64 + m) - Q 127)).eval (B.f8 j) = if 64 + m = j then g m else 0 := by
        have := mem_range.1 hm
        rw [eval_mul, eval_C, eval_sub, hQ, hQ, weight_point h le_rfl (by omega) (by omega),
          weight_point h le_rfl (by omega) (by omega), if_neg (show ¬ 127 = j by omega), sub_zero]
        split <;> simp
      rw [eval_finsetSum, sum_congr rfl w]
      split
      · exact sum_eq_zero fun m _ => if_neg (by omega)
      · rw [sum_eq_single (j - 64) (fun m _ hm => if_neg (by omega)) (fun hm => absurd (mem_range.2 (by omega)) hm),
          if_pos (by omega), point, dif_pos (by omega)]
  rw [Bool8.skip, ← e, eval_finsetSum, sum_range_succ _ 63, if_neg (by omega), add_mul, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have := mem_range.1 hm
  rw [eval_mul, eval_C, eval_sub, hQ, hQ, top m (by omega), top 63 (by omega), if_pos this, CharTwo.sub_eq_add]
  ring
omit h

/-! ## The recursions of the code -/

omit [CharP E 2] in
theorem factor_even (z : E) (k u : ℕ) : factor z k (2 * u) = sub z k + up (1 ^^^ whatW k u) := by
  rw [factor, if_neg (by omega), add_zero, Nat.mul_div_cancel_left _ (by norm_num)]
omit [CharP E 2] in
theorem factor_odd (z : E) (k u : ℕ) : factor z k (2 * u + 1) = sub z k + up (1 ^^^ whatW k u) + 1 := by
  rw [factor, if_pos (by omega), show (2 * u + 1) / 2 = u by omega]
/-- The weights after the factors from order m on are taken. -/
def upper (z : E) (m u : ℕ) : E := ∏ k ∈ Ico m 6, factor z k (u >>> (k - m))
omit [CharP E 2] in
theorem upper_step (z : E) {m : ℕ} (hm : m < 6) (u : ℕ) : upper z m u = upper z (m + 1) (u / 2) * factor z m u := by
  rw [upper, prod_eq_prod_Ico_succ_bot hm, Nat.sub_self, Nat.shiftRight_zero, mul_comm, upper]
  refine congrArg (· * _) (prod_congr rfl fun k hk => ?_)
  have := (mem_Ico.1 hk).1
  rw [show k - m = 1 + (k - (m + 1)) by omega, Nat.shiftRight_add, Nat.shiftRight_one]
omit [CharP E 2] in
theorem upper_zero (z : E) (i : ℕ) : upper z 0 i = weight z 6 i := by simp only [upper, weight, range_eq_Ico, Nat.sub_zero]
/-- The values after k folds. -/
def folded (z : E) (g : ℕ → E) (k u : ℕ) : E := ∑ l ∈ range (2 ^ k), g (u * 2 ^ k + l) * weight z k (64 + (u * 2 ^ k + l))
theorem folded_step (z : E) (g : ℕ → E) {k : ℕ} (hk : k < 6) (u : ℕ) : folded z g (k + 1) u = folded z g k (2 * u + 1) +
    (sub z k + up (1 ^^^ whatW k (2 ^ (5 - k) + u))) * (folded z g k (2 * u) + folded z g k (2 * u + 1)) := by
  have two : ∀ x : E, x + x = 0 := CharTwo.add_self_eq_zero
  have p : 64 = 2 * 2 ^ (5 - k) * 2 ^ k := by
    rw [mul_assoc, ← pow_add, show 5 - k + k = 5 by omega]; norm_num
  have s (v l : ℕ) (hl : l ∈ range (2 ^ k)) : weight z (k + 1) (64 + (v * 2 ^ k + l)) =
      weight z k (64 + (v * 2 ^ k + l)) * factor z k (2 * 2 ^ (5 - k) + v) := by
    rw [weight, prod_range_succ, ← weight]
    congr 2
    rw [Nat.shiftRight_eq_div_pow, p, ← add_assoc, ← add_mul, add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt (mem_range.1 hl), zero_add]
  have a : ∑ l ∈ range (2 ^ k), g (u * 2 ^ (k + 1) + l) * weight z (k + 1) (64 + (u * 2 ^ (k + 1) + l)) =
      folded z g k (2 * u) * factor z k (2 * (2 ^ (5 - k) + u)) := by
    rw [folded, sum_mul]
    refine sum_congr rfl fun l hl => ?_
    rw [show u * 2 ^ (k + 1) = 2 * u * 2 ^ k by ring, s _ l hl, mul_assoc (g _), mul_add 2]
  have b : ∑ l ∈ range (2 ^ k), g (u * 2 ^ (k + 1) + (2 ^ k + l)) * weight z (k + 1) (64 + (u * 2 ^ (k + 1) + (2 ^ k + l))) =
      folded z g k (2 * u + 1) * factor z k (2 * (2 ^ (5 - k) + u) + 1) := by
    rw [folded, sum_mul]
    refine sum_congr rfl fun l hl => ?_
    rw [show u * 2 ^ (k + 1) + (2 ^ k + l) = (2 * u + 1) * 2 ^ k + l by ring, s _ l hl, mul_assoc (g _), mul_add 2, add_assoc]
  rw [folded, pow_succ' 2 k, two_mul (2 ^ k), sum_range_add, ← two_mul (2 ^ k), ← pow_succ', a, b, factor_even, factor_odd]
  ring

end Refine.Flat.Forms
