import LowerBounds.Reject.Proof.Box
import LowerBounds.Reject.Check.Statement
/-! # How often the shift of a stock key reaches a level

A coefficient of `c s` is a sum of 49 independent uniform values on `[-4, 4]`, with signs. It reaches `196 - i` for as many
tuples as there are 49 values in `0, .., 8` with sum at most `i`, and inclusion and exclusion counts these. -/
noncomputable section
namespace LowerBounds.Reject.Counts
open Classical Common Finset
open scoped ENNReal

/-- Tuples of `n` natural numbers with sum at most `i`. -/
def free (n : ℕ) (i : ℤ) : ℤ := if 0 ≤ i then ((i.toNat + n).choose n : ℕ) else 0

/-- The `k`-th difference of `free n` with step 9. At `k = n` it counts tuples of values below 9. -/
def cnt (k n : ℕ) (i : ℤ) : ℤ := ∑ j ∈ range (k + 1), (k.choose j : ℤ) * ((-1) ^ j * free n (i - j * 9))

theorem free_succ (n : ℕ) (i : ℤ) : free (n + 1) i - free (n + 1) (i - 1) = free n i := by
  unfold free
  rcases lt_trichotomy i 0 with h | rfl | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨(i - 1).toNat, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), show ((k : ℤ) + 1).toNat = k + 1 by omega,
      show ((k : ℤ) + 1 - 1).toNat = k by omega, show k + 1 + (n + 1) = (k + 1 + n) + 1 by ring, Nat.choose_succ_succ,
      show k + (n + 1) = k + 1 + n by ring]
    push_cast; ring

theorem sum_free (n : ℕ) (i : ℤ) : ∑ v : Fin 9, free n (i - v.val) = free (n + 1) i - free (n + 1) (i - 9) := by
  rw [Fin.sum_univ_eq_sum_range (fun v => free n (i - v)) 9, show (9 : ℤ) = ((9 : ℕ) : ℤ) from rfl]
  have := sum_range_sub' (fun v : ℕ => free (n + 1) (i - v)) 9
  simp only [Nat.cast_zero, sub_zero] at this
  rw [← this]
  exact sum_congr rfl fun v _ => by rw [← free_succ]; push_cast; rw [sub_sub]

theorem cnt_succ (k n : ℕ) (i : ℤ) : cnt (k + 1) n i = cnt k n i - cnt k n (i - 9) := by
  unfold cnt
  rw [sum_choose_succ_mul (fun j _ => (-1 : ℤ) ^ j * free n (i - j * 9)) k, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show i - ((j + 1 : ℕ) : ℤ) * 9 = i - 9 - j * 9 by push_cast; ring]
  ring

theorem sum_cnt (k n : ℕ) (i : ℤ) : ∑ v : Fin 9, cnt k n (i - v.val) = cnt (k + 1) (n + 1) i := by
  rw [cnt_succ]
  unfold cnt
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [sub_right_comm i _ ((j : ℤ) * 9)]
  rw [← mul_sum, ← mul_sum, sum_free, ← mul_sub, ← mul_sub]

/-- The number of tuples on which a signed sum reaches `t`. -/
theorem count_signed : ∀ (N : ℕ) (a : Fin N → ℤ), (∀ j, a j = 0 ∨ a j = 1 ∨ a j = -1) → ∀ (n : ℕ), ∑ j, |a j| = n → ∀ t : ℤ,
    (∑ v : Fin N → Fin 9, if t ≤ ∑ j, a j * (-4 + (v j).val) then (1 : ℤ) else 0) * 9 ^ n = 9 ^ N * cnt n n (4 * n - t)
  | 0, a, _, n, hn, t => by
    obtain rfl : n = 0 := by simpa using hn.symm
    simp [cnt, free]
  | N + 1, a, ha, n, hn, t => by
    rw [← (Fin.consEquiv fun _ => Fin 9).sum_comp, Fintype.sum_prod_type, sum_mul]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ (n := N), Fin.cons_zero, Fin.cons_succ, ← sub_le_iff_le_add']
    rw [Fin.sum_univ_succ] at hn
    have h0 : 0 ≤ ∑ j : Fin N, |a j.succ| := sum_nonneg fun _ _ => abs_nonneg _
    have ih := count_signed N (fun j => a j.succ) (fun j => ha _) (∑ j : Fin N, |a j.succ|).toNat (by omega)
    rcases ha 0 with h | h | h <;> rw [h] at hn ⊢
    · obtain rfl : n = (∑ j : Fin N, |a j.succ|).toNat := by simp at hn; omega
      simp only [zero_mul, sub_zero, ih, sum_const, card_univ, Fintype.card_fin]
      rw [pow_succ]; ring
    · obtain rfl : n = (∑ j : Fin N, |a j.succ|).toNat + 1 := by simp at hn; omega
      simp only [pow_succ (9 : ℤ), ← mul_assoc, ih]
      rw [← sum_mul, ← mul_sum, ← sum_cnt, ← Equiv.sum_comp Fin.revPerm, mul_right_comm]
      congr 2; funext x; congr 1
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    · obtain rfl : n = (∑ j : Fin N, |a j.succ|).toNat + 1 := by simp at hn; omega
      simp only [pow_succ (9 : ℤ), ← mul_assoc, ih]
      rw [← sum_mul, ← mul_sum, ← sum_cnt, mul_right_comm]
      congr 2; funext x; congr 1
      push_cast; ring

theorem scale_extreme (c : Fin 256 → ℤ) (s : Vec 5 ℤ) (i : Fin (5 * 256)) (m : ℤ) :
    ∑ k, extreme c i m k * s k = m * scale c s i := by
  rw [scale_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single i.divNat, mul_sum]
  · exact sum_congr rfl fun e _ => by simp only [extreme, divNat_modNat, if_true]; ring
  · intro j _ hj; exact sum_eq_zero fun e _ => by simp only [extreme, divNat_modNat, if_neg hj, zero_mul]
  · simp

theorem abs_extreme {c : Fin 256 → ℤ} (hc : IsChallenge c) (i : Fin (5 * 256)) {m : ℤ} (hm : |m| = 1) :
    ∑ k, |extreme c i m k| = (49 : ℕ) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, sum_eq_single i.divNat]
  · simp only [extreme, divNat_modNat, if_true, abs_mul, hm, one_mul]; exact sum_abs_coef c hc _
  · intro j _ hj; exact sum_eq_zero fun e _ => by simp only [extreme, divNat_modNat, if_neg hj, abs_zero]
  · simp

theorem cast_count {A K N : ℕ} (h : (A : ℤ) * 9 ^ 49 = 9 ^ N * K) : ((9 : ℝ≥0∞) ^ N)⁻¹ * A = K / 9 ^ 49 := by
  have h' : (A : ℝ≥0∞) * 9 ^ 49 = 9 ^ N * K := by exact_mod_cast h
  rw [ENNReal.eq_div_iff (by simp) (by simp), mul_left_comm, mul_comm ((9 : ℝ≥0∞) ^ 49), h', ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

theorem mean_signed {c : Fin 256 → ℤ} (hc : IsChallenge c) (i : Fin (5 * 256)) {m : ℤ} (hm : m = 1 ∨ m = -1) (t : ℤ)
    {K : ℕ} (hK : cnt 49 49 (196 - t) = K) :
    mean (boxInt 5 (-4) 8) (fun s => if t ≤ m * scale c s i then 1 else 0) = (K : ℝ≥0∞) / 9 ^ 49 := by
  have h := count_signed _ (extreme c i m) (fun k => by
    unfold extreme coef
    rcases hm with rfl | rfl <;> split_ifs <;> rcases hc.1 (i.modNat - k.modNat) with h | h | h <;> simp [h]) 49
    (abs_extreme hc i (by rcases hm with rfl | rfl <;> simp)) t
  simp only [scale_extreme c (fun k => -4 + _) i m, sum_boole] at h
  rw [show (4 : ℤ) * (49 : ℕ) - t = 196 - t by norm_num, hK] at h
  have inj : Function.Injective fun (v : Vec 5 (Fin 9)) (k : Fin (5 * 256)) => (-4 : ℤ) + (v k).val := fun v v' e =>
    funext fun k => Fin.ext (by have := congrFun e k; simp only at this; omega)
  unfold mean
  rw [← inj.tsum_eq (fun s hs => by
    have := (box_key_support s).1 (left_ne_zero_of_mul hs)
    exact ⟨fun k => ⟨(s k + 4).toNat, by have := this k; omega⟩, funext fun k => by have := this k; simp only; omega⟩),
    tsum_fintype]
  have e : ∀ v : Vec 5 (Fin 9), boxInt 5 (-4) 8 (fun k => -4 + (v k).val) = ((9 : ℝ≥0∞) ^ (5 * 256))⁻¹ := fun v => by
    rw [boxInt_apply, if_pos fun k => by have := (v k).2; constructor <;> omega, show ((8 + 1 : ℕ) : ℝ≥0∞) = 9 by norm_num]
  simp only [e]
  rw [← mul_sum, sum_boole]
  exact cast_count h

theorem cnt_fast (n : ℕ) (i : ℤ) : cnt n n i = ∑ j ∈ range (n + 1), ((n.descFactorial j / j.factorial : ℕ) : ℤ) *
    ((-1) ^ j * if 0 ≤ i - j * 9 then ((((i - j * 9).toNat + n).descFactorial n / n.factorial : ℕ) : ℤ) else 0) := by
  simp only [cnt, free, Nat.choose_eq_descFactorial_div_factorial]

theorem cnt_141 : cnt 49 49 (196 - (141 : ℕ)) = (1185717254409001485092128198490 : ℕ) := by
  rw [cnt_fast]; decide +kernel

theorem reaches {c : Fin 256 → ℤ} (hc : IsChallenge c) {b K : ℕ} (hK : cnt 49 49 (196 - b) = K) :
    Check.Reaches c (boxInt 5 (-4) 8) b ((K : ℝ≥0∞) / 9 ^ 49) := fun i => by
  have h1 := mean_signed hc i (Or.inl rfl) b hK
  have h2 := mean_signed hc i (Or.inr rfl) b hK
  simp only [one_mul, neg_mul, le_neg (a := (b : ℤ))] at h1 h2
  exact ⟨by convert h1.ge, by convert h2.ge⟩

end LowerBounds.Reject.Counts
