import Ogive.Proof.Integers.RoundMass
import Ogive.Proof.Integers.Band
/-! # Round lies near its exact law -/
noncomputable section
namespace Ogive.Ints
open Classical Finset Common
open RimeCapped (partly_some partly_none)
open scoped ENNReal
namespace Round
variable {γ : Grid} {κ : ℝ} {A : ℕ}

/-! ## Points outside the window -/
theorem point_gap (hN : 0 < γ.N) {k k' : ℤ} (h : k ≤ k') : γ.point k + (k' - k) * γ.D ≤ γ.point k' := by
  have := Int.ediv_le_ediv (by exact_mod_cast hN : (0 : ℤ) < γ.N) h
  unfold Grid.point; linarith
theorem below_le (hN : 0 < γ.N) : γ.point (γ.below A) ≤ A := by
  have a : γ.below A < γ.N := (min_le_right _ _).trans_lt (by omega)
  have b : γ.below A * γ.D ≤ A := (Nat.mul_le_mul_right _ (min_le_left _ _)).trans (Nat.div_mul_le_self _ _)
  rw [Grid.point, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast a), add_zero]
  exact_mod_cast b
theorem le_above (hN : 0 < γ.N) (hD : 0 < γ.D) (hA : A < γ.N * γ.D + 1) : (A : ℤ) ≤ γ.point (γ.below A + 1) := by
  unfold Grid.below
  rcases le_total (A / γ.D) (γ.N - 1) with c | c
  · have a : A < (A / γ.D + 1) * γ.D := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hD
    have b : (0 : ℤ) ≤ ((A / γ.D : ℕ) + 1) / γ.N := by positivity
    have a' : (A : ℤ) < ((A / γ.D : ℕ) + 1) * γ.D := by exact_mod_cast a
    rw [min_eq_left c, Grid.point]; linarith
  · have e : ((γ.N - 1 : ℕ) : ℤ) + 1 = γ.N := by omega
    rw [min_eq_right c, e, Grid.point, Int.ediv_self (by omega)]
    exact_mod_cast hA.le
theorem far_small : 16 / 25 * Real.exp (-72.5) ≤ 15 / 16 / 2 ^ 105 := by
  have a := Real.add_one_le_exp (72.5 - 104 * Real.log 2)
  have b := Real.log_two_lt_d9
  have e : Real.exp 72.5 = 2 ^ 104 * Real.exp (72.5 - 104 * Real.log 2) := by
    rw [Real.exp_sub, show (104 : ℝ) * Real.log 2 = (104 : ℕ) * Real.log 2 by norm_num, Real.exp_nat_mul, Real.exp_log two_pos]; field_simp
  rw [Real.exp_neg, e, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  nlinarith
/-- A point at a distance of (h + j) D or more has a small weight. -/
theorem weight_far (F : Sized γ κ) {k : ℤ} {j : ℕ} (h : ((γ.h : ℝ) + j) * γ.D ≤ |(γ.point k : ℝ) - A|) :
    weight γ κ A k ≤ 15 / 16 / 2 ^ 105 * (1 / 16) ^ j := by
  obtain ⟨⟨-, h9, -, -, -, -, hc⟩, -, w1, -, -, w4⟩ := F
  have h9' : (γ.h : ℝ) ≤ 9 := by exact_mod_cast h9
  have hc' : (γ.c : ℝ) / 2 ^ 64 ≤ 16 / 25 := by
    have : (25 * γ.c : ℝ) ≤ 16 * 2 ^ 64 := by exact_mod_cast hc
    rw [div_le_iff₀ (by positivity)]; linarith
  have k0 : 0 ≤ κ := by by_contra c; nlinarith [sq_nonneg (γ.D : ℝ)]
  have h0 : (0 : ℝ) ≤ γ.h := by positivity
  have j0 : (0 : ℝ) ≤ j := by positivity
  have sq : (((γ.h : ℝ) + j) * γ.D) ^ 2 ≤ ((γ.point k : ℝ) - A) ^ 2 := by
    rw [← sq_abs ((γ.point k : ℝ) - A)]; exact pow_le_pow_left₀ (by positivity) h 2
  generalize hX : κ * (γ.D : ℝ) ^ 2 = X at w1
  have w4' : 72.5 ≤ γ.h * (γ.h * X) := by rw [← hX]; linarith
  have hX8 : 8 ≤ γ.h * X := by by_contra c; nlinarith
  have big : 72.5 + j * 16 ≤ κ * ((γ.point k : ℝ) - A) ^ 2 := by
    have a := mul_le_mul_of_nonneg_left sq k0
    have b : κ * (((γ.h : ℝ) + j) * γ.D) ^ 2 = γ.h * (γ.h * X) + 2 * j * (γ.h * X) + j ^ 2 * X := by rw [← hX]; ring
    nlinarith [mul_nonneg (sq_nonneg (j : ℝ)) (show 0 ≤ X by linarith)]
  have e16 : Real.exp (-16) ≤ 1 / 16 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp 16]
  calc weight γ κ A k ≤ 16 / 25 * Real.exp (-72.5 + j * -16) := by
        unfold weight; gcongr; linarith
    _ = 16 / 25 * Real.exp (-72.5) * Real.exp (-16) ^ j := by rw [mul_assoc, Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := by gcongr; exact far_small
theorem tail_le (F : Sized γ κ) (hA : A < γ.N * γ.D + 1) :
    (∑' k, if k ∈ window γ A then 0 else ENNReal.ofReal (weight γ κ A k)) ≤ .ofReal (1 / 2 ^ 104) := by
  obtain ⟨s1, -, s3, s4, -⟩ := F.sizes
  have hN : 0 < γ.N := by omega
  have lo := below_le (A := A) hN
  have hi := le_above hN (by omega) hA
  let b (j : ℕ) : ℝ≥0∞ := .ofReal (15 / 16 / 2 ^ 105 * (1 / 16) ^ j)
  have hb : ∑' j, b j = .ofReal (1 / 2 ^ 105) := by
    have s := (hasSum_geometric_of_lt_one (r := (1 / 16 : ℝ)) (by norm_num) (by norm_num)).mul_left (15 / 16 / 2 ^ 105)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) s.summable, s.tsum_eq]; norm_num
  have one (f : ℕ → ℤ) : (∑' k : ℤ, ∑' j, if k = f j then b j else 0) = .ofReal (1 / 2 ^ 105) := by
    rw [ENNReal.tsum_comm, ← hb]; exact tsum_congr fun j => tsum_ite_eq _ _
  calc _ ≤ ∑' k : ℤ, ((∑' j : ℕ, if k = (γ.below A : ℤ) - γ.h - j then b j else 0) +
        ∑' j : ℕ, if k = (γ.below A : ℤ) + 1 + γ.h + j then b j else 0) := ENNReal.tsum_le_tsum fun k => ?_
    _ = _ := by rw [ENNReal.tsum_add, one, one, ← ENNReal.ofReal_add (by positivity) (by positivity)]; norm_num
  split_ifs with c
  · exact zero_le
  have out : k ≤ (γ.below A : ℤ) - γ.h ∨ (γ.below A : ℤ) + 1 + γ.h ≤ k := by
    by_contra n
    refine c (mem_image.2 ?_)
    by_cases d : k ≤ γ.below A
    · exact ⟨((γ.below A : ℤ) - k).toNat, mem_range.2 (by omega), by rw [nth, if_pos (by omega)]; omega⟩
    · exact ⟨(k - γ.below A - 1 + γ.h).toNat, mem_range.2 (by omega), by rw [nth, if_neg (by omega)]; omega⟩
  rcases out with o | o
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (γ.below A : ℤ) - γ.h - j := ⟨((γ.below A : ℤ) - γ.h - k).toNat, by omega⟩
    refine le_add_right (le_trans ?_ (ENNReal.le_tsum j))
    rw [if_pos rfl]
    refine ENNReal.ofReal_le_ofReal (weight_far F (le_abs.2 (.inr ?_)))
    have p := point_gap (γ := γ) hN (show (γ.below A : ℤ) - γ.h - j ≤ γ.below A by omega)
    have z : ((γ.h : ℤ) + j) * γ.D ≤ -(γ.point (γ.below A - γ.h - j) - A) := by linarith
    exact_mod_cast z
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (γ.below A : ℤ) + 1 + γ.h + j := ⟨(k - γ.below A - 1 - γ.h).toNat, by omega⟩
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
    rw [if_pos rfl]
    refine ENNReal.ofReal_le_ofReal (weight_far F (le_abs.2 (.inl ?_)))
    have p := point_gap (γ := γ) hN (show (γ.below A : ℤ) + 1 ≤ γ.below A + 1 + γ.h + j by omega)
    have z : ((γ.h : ℤ) + j) * γ.D ≤ γ.point (γ.below A + 1 + γ.h + j) - A := by linarith
    exact_mod_cast z

/-! ## The divergence -/
theorem weight_nonneg (k : ℤ) : 0 ≤ weight γ κ A k := by unfold weight; positivity
theorem weights_fit (S : Spare γ κ) (W : ∀ i < 2 * γ.h, Inside (γ.weights A)[i]! (weight γ κ A (nth γ A i))) :
    ((γ.weights A).take (2 * γ.h)).sum ≤ 2 ^ 112 := by
  have a : ∑ i ∈ range (2 * γ.h), weight γ κ A (nth γ A i) ≤ 1 - 1 / 2 ^ 21 := by
    rw [← sum_image (f := weight γ κ A) fun i _ j _ e => nth_inj γ A e, ← ENNReal.ofReal_le_ofReal_iff (by norm_num),
      ENNReal.ofReal_sum_of_nonneg fun k _ => weight_nonneg k]
    exact (ENNReal.sum_le_tsum _).trans (S A)
  have b := sum_le_sum fun i (hi : i ∈ range (2 * γ.h)) => (W i (mem_range.1 hi)).2
  rw [← sum_mul, ← sum_div, div_le_iff₀ (by positivity), ← Nat.cast_sum, ← take_sum_eq] at b
  have c : (((γ.weights A).take (2 * γ.h)).sum : ℝ) ≤ 2 ^ 112 := b.trans (by nlinarith)
  exact_mod_cast c
theorem spare_le_one (S : Spare γ κ) (A : ℕ) : ∑' k, ENNReal.ofReal (weight γ κ A k) ≤ 1 :=
  (S A).trans (ENNReal.ofReal_le_one.2 (by norm_num))
end Round
open Round

theorem toRound : ToRound := fun h γ κ F S A hA => by
  obtain ⟨-, W⟩ := h γ κ F A hA
  have fit := weights_fit S W
  have t1 := spare_le_one S A
  have ex (k : ℤ) : exact γ κ A (some k) = .ofReal (weight γ κ A k) := partly_some t1 k
  refine ⟨by positivity, le_trans ?_ (ENNReal.ofReal_le_ofReal ((add_comm _ _).trans_le (Real.add_one_le_exp _)))⟩
  refine Band.band _ _ (window γ A) ((card_window γ A).trans (by have := F.sizes.2.1; omega)) (fun k => ?_) (fun k hk => ?_) ?_ ?_
  · by_cases hk : k ∈ window γ A
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
      rw [law_point γ A fit (mem_range.1 hi), ex, ← ENNReal.ofReal_mul (by positivity), mul_comm]
      exact ENNReal.ofReal_le_ofReal (W i (mem_range.1 hi)).2
    · rw [law_off γ A hk]; exact zero_le
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    rw [law_point γ A fit (mem_range.1 hi), ex, ENNReal.toReal_ofReal (weight_nonneg _), ENNReal.toReal_ofReal (by positivity)]
    exact (W i (mem_range.1 hi)).1
  · simp only [ex]
    convert tail_le F hA
  · rw [exact, partly_none t1]
    refine le_trans (le_of_eq ?_) (tsub_le_tsub_left (S A) 1)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
end Ogive.Ints
