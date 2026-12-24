import Cost.Proof.Short.Cas
import Cost.Proof.Short.Given
/-! # The centre on whole numbers is within `2^-210` of the real centre -/
noncomputable section
set_option exponentiation.threshold 1100
set_option linter.unusedSectionVars false
namespace Cost.Short
open Classical Common Common.Negacyclic Common.Challenge Finset Real
variable {n m : ℕ}

/-! ## Rounding steps -/
theorem floor_near (x : ℝ) : |(⌊x⌋ : ℝ) - x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
theorem nat_floor_near {x : ℝ} (hx : 0 ≤ x) : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [Nat.floor_le hx, Nat.lt_floor_add_one x]
theorem ediv_near (N D : ℤ) (hD : 0 < D) : |((N / D : ℤ) : ℝ) - (N : ℝ) / D| ≤ 1 := by
  have h1 := Int.ediv_mul_le N hD.ne'
  have h2 := Int.lt_ediv_add_one_mul_self N hD
  have d : (0 : ℝ) < D := by exact_mod_cast hD
  have h1' : ((N / D : ℤ) : ℝ) * D ≤ N := by exact_mod_cast h1
  have h2' : (N : ℝ) < ((N / D : ℤ) + 1 : ℤ) * D := by exact_mod_cast h2
  push_cast at h2'
  have a1 : ((N / D : ℤ) : ℝ) ≤ N / D := by rw [le_div_iff₀ d]; exact h1'
  have a2 : (N : ℝ) / D < (N / D : ℤ) + 1 := by rw [div_lt_iff₀ d]; exact h2'
  rw [abs_le]; constructor <;> linarith
theorem ndiv_near (a b : ℕ) (hb : 0 < b) : |((a / b : ℕ) : ℝ) - (a : ℝ) / b| ≤ 1 := by
  have := ediv_near a b (by exact_mod_cast hb)
  push_cast at this ⊢
  rwa [show ((a / b : ℕ) : ℝ) = (((a : ℤ) / (b : ℤ) : ℤ) : ℝ) by rw [← Int.natCast_div]; push_cast; rfl]
theorem sqrt_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : |√x - √y| ≤ √|x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (by linarith)
  have s := Real.sqrt_le_sqrt h
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  rw [Real.le_sqrt (by linarith) (by linarith), sub_sq]
  have := Real.sq_sqrt hx; have := Real.sq_sqrt hy
  have := Real.sqrt_nonneg y
  nlinarith
theorem nat_sqrt_near (v : ℕ) {V e : ℝ} (hV : 0 ≤ V) (h : |(v : ℝ) - V| ≤ e) : |(Nat.sqrt v : ℝ) - √V| ≤ √e + 1 := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans h
  have s1 : (Nat.sqrt v : ℝ) ≤ √v := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' v)
  have s2 : √(v : ℝ) < Nat.sqrt v + 1 := by
    rw [Real.sqrt_lt' (by positivity)]; exact_mod_cast Nat.lt_succ_sqrt' v
  have t := sqrt_sub_le (Nat.cast_nonneg v) hV
  have t' : √|(v : ℝ) - V| ≤ √e := Real.sqrt_le_sqrt h
  rw [abs_le] at t ⊢; constructor <;> linarith

/-! ## The table of cas -/
theorem cas_mod (t : ℕ) : cas (t % 512) = cas t := by
  have e : (t : ℝ) = ((t % 512 : ℕ) : ℝ) + 512 * ((t / 512 : ℕ) : ℝ) := by exact_mod_cast (Nat.mod_add_div t 512).symm
  have a : π * t / 256 = π * ((t % 512 : ℕ) : ℝ) / 256 + ((t / 512 : ℕ) : ℝ) * (2 * π) := by rw [e]; ring
  simp only [cas, a, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
theorem entry_near (k j : Fin 256) : |(entry k j : ℝ) - 2 ^ 512 * casAt k j| ≤ 1 := by
  have := floor_near (2 ^ 512 * cas ((k : ℕ) * (2 * j + 1) % 512))
  simp only [entry, casInt, casAt]
  rwa [cas_mod] at this ⊢
theorem cas_le (t : ℕ) : |cas t| ≤ 2 := by
  unfold cas
  have := Real.abs_cos_le_one (π * t / 256); have := Real.abs_sin_le_one (π * t / 256)
  exact (abs_add_le _ _).trans (by linarith)
theorem entry_le (k j : Fin 256) : |(entry k j : ℝ)| ≤ 2 ^ 514 := by
  have h := entry_near k j
  have c := cas_le ((k : ℕ) * (2 * j + 1))
  have : |2 ^ 512 * casAt k j| ≤ 2 ^ 513 := by
    rw [abs_mul, abs_of_pos (by positivity)]; unfold casAt; nlinarith
  have := abs_sub_abs_le_abs_sub (entry k j : ℝ) (2 ^ 512 * casAt k j)
  norm_num at *; linarith
/-- A sum by the table is near the same sum by cas. -/
theorem sum_entry_near (z : Fin 256 → ℝ) (f : Fin 256 → Fin 256 × Fin 256) :
    |∑ t, z t * (entry (f t).1 (f t).2 : ℝ) - 2 ^ 512 * ∑ t, z t * casAt (f t).1 (f t).2| ≤ ∑ t, |z t| := by
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  rw [show z t * (entry (f t).1 (f t).2 : ℝ) - 2 ^ 512 * (z t * casAt (f t).1 (f t).2) =
    z t * ((entry (f t).1 (f t).2 : ℝ) - 2 ^ 512 * casAt (f t).1 (f t).2) by ring, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (entry_near _ _)

/-! ## The first column of the Gram matrix gives the spectrum -/
theorem norm_zeta (j : Fin 256) : ‖zeta j‖ = 1 := by rw [zeta, norm_pow, norm_om, one_pow]
theorem zeta_inv (j : Fin 256) : (zeta j)⁻¹ = starRingEnd ℂ (zeta j) := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, norm_zeta]; simp
theorem evalAt_conjPoly (c : Fin 256 → ℤ) (j : Fin 256) : evalAt (conj c) (zeta j) = starRingEnd ℂ (evalAt c (zeta j)) := by
  unfold evalAt
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg (Fin 256))]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.neg_apply, conj, neg_eq_zero, neg_neg, map_mul, map_intCast, map_pow]
  by_cases h : m = 0
  · subst h; simp
  · rw [if_neg h]
    have hv : ((-m : Fin 256) : ℕ) + m = 256 := by
      have : (m : ℕ) ≠ 0 := fun e => h (Fin.ext e)
      rw [Fin.val_neg']; have := m.isLt; omega
    have e : zeta j ^ ((-m : Fin 256) : ℕ) = -(starRingEnd ℂ (zeta j)) ^ (m : ℕ) := by
      have z0 : zeta j ≠ 0 := fun e => by have := norm_zeta j; rw [e, norm_zero] at this; exact zero_ne_one this
      have : zeta j ^ ((-m : Fin 256) : ℕ) * zeta j ^ (m : ℕ) = -1 := by rw [← pow_add, hv, zeta_pow_256]
      rw [← zeta_inv, inv_pow, eq_neg_iff_add_eq_zero, ← mul_left_inj' (pow_ne_zero (m : ℕ) z0), add_mul, this,
        inv_mul_cancel₀ (pow_ne_zero _ z0)]; ring
    rw [e]; push_cast; ring
theorem ev_cast (c : Fin 256 → ℤ) (j : Fin 256) : Challenge.ev (fun k => (c k : ℝ)) j = evalAt c (zeta j) := by
  unfold Challenge.ev evalAt; push_cast; rfl
theorem cast_mul (a b : Fin 256 → ℤ) : (fun k => ((mul a b k : ℤ) : ℝ)) = Challenge.conv a fun k => (b k : ℝ) := funext fun k => by
  simp only [mul, Challenge.conv]; push_cast
  exact sum_congr rfl fun e _ => by split_ifs <;> ring
theorem sum_casAt (x : Fin 256 → ℝ) (j : Fin 256) : ∑ k, x k * casAt k j = (Challenge.ev x j).re + (Challenge.ev x j).im := by
  have := hat_ev x j
  simp only [hat] at this
  rw [← sum_div] at this
  linarith
theorem sum_gram (cs : Fin n → Fin 256 → ℤ) (j : Fin 256) : ∑ k, (gram cs k : ℝ) * casAt k j = specSum cs j := by
  rw [sum_casAt]
  have e : Challenge.ev (fun k => (gram cs k : ℝ)) j = ∑ i, ((Complex.normSq (evalAt (cs i) (zeta j)) : ℝ) : ℂ) := by
    have : (fun k => (gram cs k : ℝ)) = ∑ i, fun k => ((mul (conj (cs i)) (cs i) k : ℤ) : ℝ) := funext fun k => by
      simp [gram, Finset.sum_apply]
    rw [this]
    simp only [Challenge.ev, Finset.sum_apply, Complex.ofReal_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have := congrArg (fun v => Challenge.ev v j) (cast_mul (conj (cs i)) (cs i))
    rw [show (∑ k, ((mul (conj (cs i)) (cs i) k : ℤ) : ℝ) * zeta j ^ (k : ℕ) : ℂ) =
      Challenge.ev (fun k => ((mul (conj (cs i)) (cs i) k : ℤ) : ℝ)) j by unfold Challenge.ev; push_cast; rfl, this, ev_conv, ev_cast,
      evalAt_conjPoly, mul_comm, Complex.mul_conj]
  rw [e, Complex.re_sum, Complex.im_sum]
  simp only [Complex.ofReal_re, Complex.ofReal_im, sum_const_zero, add_zero, specSum, spec, Complex.normSq_eq_norm_sq]

/-! ## The error of the centre of one polynomial -/
theorem hat_abs_le (x : Fin 256 → ℝ) (j : Fin 256) : |hat x j| ≤ (∑ k, |x k|) / 8 := by
  unfold hat
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_div]
  refine sum_le_sum fun k _ => ?_
  rw [abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
  have := cas_le ((k : ℕ) * (2 * j + 1))
  have : |x k| * |casAt k j| ≤ |x k| * 2 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  linarith
/-- Quotients of near numbers. -/
theorem quot_near {x x' d d' ex ed B : ℝ} (hd : 0 < d) (hd' : 0 < d') (hx : |x - x'| ≤ ex) (hdd : |d - d'| ≤ ed)
    (hB : |x'| ≤ B) : |x / d - x' / d'| ≤ ex / d + B * ed / (d * d') := by
  have e : x / d - x' / d' = (x - x') / d + x' * (d' - d) / (d * d') := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos hd]; exact div_le_div_of_nonneg_right hx hd.le
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos hd hd'), abs_sub_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul hB hdd (abs_nonneg _) ((abs_nonneg _).trans hB)) (by positivity)

/-- The precision at root `j`. -/
def precAt (s y : ℝ) (cs : Fin n → Fin 256 → ℤ) (j : Fin 256) : ℝ := 1 / s ^ 2 + specSum cs j / y ^ 2
section
variable {s y a : ℝ} (hs : 0 < s) (hs' : s ≤ 128) (hy : 800 ≤ y) (hy' : y ≤ 2 ^ 14) (cs : Fin n → Fin 256 → ℤ)
include hs hs' hy hy'
theorem precAt_ge (j : Fin 256) : 1 / s ^ 2 ≤ precAt s y cs j := by
  unfold precAt; have := specSum_nonneg cs j; have : 0 ≤ specSum cs j / y ^ 2 := by positivity
  linarith
theorem precAt_pos (j : Fin 256) : 0 < precAt s y cs j := lt_of_lt_of_le (by positivity) (precAt_ge hs hs' hy hy' cs j)
theorem inv_precAt (j : Fin 256) : 1 / precAt s y cs j ≤ s ^ 2 := by
  have h := precAt_ge hs hs' hy hy' cs j
  rw [div_le_iff₀ (precAt_pos hs hs' hy hy' cs j)]; rw [div_le_iff₀ (by positivity)] at h; linarith
theorem y_precAt (j : Fin 256) : y ^ 2 * precAt s y cs j = y ^ 2 / s ^ 2 + specSum cs j := by
  have : y ≠ 0 := by linarith
  unfold precAt; field_simp
theorem ratio39 : 39 ≤ y ^ 2 / s ^ 2 := by
  rw [le_div_iff₀ (by positivity)]; nlinarith
theorem D0_ge (j : Fin 256) : 2 ^ 512 * 39 ≤ 2 ^ 512 * (y ^ 2 * precAt s y cs j) := by
  rw [y_precAt hs hs' hy hy']; have := specSum_nonneg cs j; have := ratio39 hs hs' hy hy'; nlinarith
theorem gram_near (hG : ∑ k, |(gram cs k : ℝ)| ≤ 2 ^ 34) (j : Fin 256) :
    |(forth (gram cs) j : ℝ) - 2 ^ 512 * specSum cs j| ≤ 2 ^ 34 := by
  have := sum_entry_near (fun t => (gram cs t : ℝ)) fun t => (t, j)
  simp only at this
  rw [sum_gram] at this
  simp only [forth]; push_cast
  exact this.trans hG
theorem den_near (hG : ∑ k, |(gram cs k : ℝ)| ≤ 2 ^ 34) (j : Fin 256) :
    |(den (fix s y a) (gram cs) j : ℝ) - 2 ^ 512 * (y ^ 2 * precAt s y cs j)| ≤ 2 ^ 35 ∧
      2 ^ 517 ≤ (den (fix s y a) (gram cs) j : ℝ) := by
  have hr : |((fix s y a).r : ℝ) - 2 ^ 512 * (y ^ 2 / s ^ 2)| ≤ 1 := nat_floor_near (by positivity)
  have e1 := gram_near hs hs' hy hy' cs hG j
  have D := D0_ge hs hs' hy hy' cs j
  have v : |((((fix s y a).r : ℤ) + forth (gram cs) j : ℤ) : ℝ) - 2 ^ 512 * (y ^ 2 * precAt s y cs j)| ≤ 2 ^ 35 := by
    rw [y_precAt hs hs' hy hy']; push_cast
    have := abs_add_le (((fix s y a).r : ℝ) - 2 ^ 512 * (y ^ 2 / s ^ 2)) ((forth (gram cs) j : ℝ) - 2 ^ 512 * specSum cs j)
    rw [show ((fix s y a).r : ℝ) - 2 ^ 512 * (y ^ 2 / s ^ 2) + ((forth (gram cs) j : ℝ) - 2 ^ 512 * specSum cs j) =
      ((fix s y a).r : ℝ) + forth (gram cs) j - 2 ^ 512 * (y ^ 2 / s ^ 2 + specSum cs j) by ring] at this
    have h35 : (1 : ℝ) + 2 ^ 34 ≤ 2 ^ 35 := by norm_num
    exact (this.trans (add_le_add hr e1)).trans h35
  have pos : (0 : ℝ) ≤ ((((fix s y a).r : ℤ) + forth (gram cs) j : ℤ) : ℝ) := by rw [abs_le] at v; linarith
  have c : (den (fix s y a) (gram cs) j : ℝ) = ((((fix s y a).r : ℤ) + forth (gram cs) j : ℤ) : ℝ) := by
    unfold den
    rw [show (((((fix s y a).r : ℤ) + forth (gram cs) j).toNat : ℕ) : ℝ) = ((((((fix s y a).r : ℤ) + forth (gram cs) j).toNat : ℕ) : ℤ) : ℝ) by
      push_cast; rfl, Int.toNat_of_nonneg (by exact_mod_cast pos)]
  rw [c]
  refine ⟨v, ?_⟩
  rw [abs_le] at v; linarith
theorem forth_near (zb : Fin 256 → ℤ) (j : Fin 256) :
    |(forth zb j : ℝ) - 2 ^ 516 * hat (fun k => (zb k : ℝ)) j| ≤ ∑ k, |(zb k : ℝ)| := by
  have := sum_entry_near (fun t => (zb t : ℝ)) fun t => (t, j)
  simp only at this
  have e : 2 ^ 516 * hat (fun k => (zb k : ℝ)) j = 2 ^ 512 * ∑ t, (zb t : ℝ) * casAt t j := by
    rw [hat, mul_sum, mul_sum]; refine sum_congr rfl fun t _ => ?_; ring
  rw [e]; simp only [forth]; push_cast; exact this
theorem q1_near (hG : ∑ k, |(gram cs k : ℝ)| ≤ 2 ^ 34) (zb : Fin 256 → ℤ) (hZ : ∑ k, |(zb k : ℝ)| ≤ 2 ^ 46) (j : Fin 256) :
    |((forth zb j * 2 ^ 514 / (den (fix s y a) (gram cs) j : ℤ) : ℤ) : ℝ) -
      2 ^ 518 * (hat (fun k => (zb k : ℝ)) j / (y ^ 2 * precAt s y cs j))| ≤ 2 ^ 77 := by
  obtain ⟨hd, hd'⟩ := den_near (a := a) hs hs' hy hy' cs hG j
  set d := (den (fix s y a) (gram cs) j : ℝ)
  set D₀ := 2 ^ 512 * (y ^ 2 * precAt s y cs j)
  have D := D0_ge hs hs' hy hy' cs j
  have dp : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) hd'
  have dpos : (0 : ℤ) < (den (fix s y a) (gram cs) j : ℤ) := by
    have : 0 < den (fix s y a) (gram cs) j := by simp only [d] at dp; exact_mod_cast dp
    exact_mod_cast this
  have q := ediv_near (forth zb j * 2 ^ 514) _ dpos
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast] at q
  set H := hat (fun k => (zb k : ℝ)) j
  have fz := (forth_near hs hs' hy hy' zb j).trans hZ
  have hH : |2 ^ 514 * (2 ^ 516 * H)| ≤ 2 ^ 1073 := by
    have := hat_abs_le (fun k => (zb k : ℝ)) j
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    have : |H| ≤ 2 ^ 43 := this.trans (by rw [div_le_iff₀ (by norm_num)]; exact hZ.trans (by norm_num))
    calc (2 : ℝ) ^ 514 * (2 ^ 516 * |H|) ≤ 2 ^ 514 * (2 ^ 516 * 2 ^ 43) := by gcongr
      _ = 2 ^ 1073 := by norm_num
  have ex : |(forth zb j : ℝ) * 2 ^ 514 - 2 ^ 514 * (2 ^ 516 * H)| ≤ 2 ^ 560 := by
    rw [show (forth zb j : ℝ) * 2 ^ 514 - 2 ^ 514 * (2 ^ 516 * H) = 2 ^ 514 * ((forth zb j : ℝ) - 2 ^ 516 * H) by ring, abs_mul,
      abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ 514 * |(forth zb j : ℝ) - 2 ^ 516 * H| ≤ 2 ^ 514 * 2 ^ 46 := by gcongr
      _ = 2 ^ 560 := by norm_num
  have Dp : (0 : ℝ) < D₀ := lt_of_lt_of_le (by norm_num) D
  have qn := quot_near dp Dp ex hd hH
  have e : 2 ^ 514 * (2 ^ 516 * H) / D₀ = 2 ^ 518 * (H / (y ^ 2 * precAt s y cs j)) := by
    simp only [D₀]; have := precAt_pos hs hs' hy hy' cs j; have : y ≠ 0 := by linarith
    field_simp
  rw [e] at qn
  have b1 : (2 : ℝ) ^ 560 / d ≤ 2 ^ 43 := by rw [div_le_iff₀ dp]; calc (2 : ℝ) ^ 560 = 2 ^ 43 * 2 ^ 517 := by norm_num
                                                                       _ ≤ 2 ^ 43 * d := by gcongr
  have b2 : (2 : ℝ) ^ 1073 * 2 ^ 35 / (d * D₀) ≤ 2 ^ 74 := by
    rw [div_le_iff₀ (mul_pos dp Dp)]
    calc (2 : ℝ) ^ 1073 * 2 ^ 35 ≤ 2 ^ 74 * (2 ^ 517 * (2 ^ 512 * 39)) := by norm_num
      _ ≤ 2 ^ 74 * (d * D₀) := by gcongr
  have tri := abs_sub_le ((((forth zb j * 2 ^ 514 / (den (fix s y a) (gram cs) j : ℤ) : ℤ) : ℝ)))
    ((forth zb j : ℝ) * 2 ^ 514 / d) (2 ^ 518 * (H / (y ^ 2 * precAt s y cs j)))
  have fin : (1 : ℝ) + (2 ^ 43 + 2 ^ 74) ≤ 2 ^ 77 := by norm_num
  calc _ ≤ _ := tri
    _ ≤ 1 + (2 ^ 560 / d + 2 ^ 1073 * 2 ^ 35 / (d * D₀)) := add_le_add q qn
    _ ≤ 1 + (2 ^ 43 + 2 ^ 74) := by gcongr
    _ ≤ _ := fin
theorem root_near (hG : ∑ k, |(gram cs k : ℝ)| ≤ 2 ^ 34) (hU : ∀ j, a ^ 2 ≤ 1 / precAt s y cs j) (j : Fin 256) :
    |(root (fix s y a) (den (fix s y a) (gram cs) j) : ℝ) - 2 ^ 512 * √(1 / precAt s y cs j - a ^ 2)| ≤ 2 ^ 281 := by
  obtain ⟨hd, hd'⟩ := den_near (a := a) hs hs' hy hy' cs hG j
  have D := D0_ge hs hs' hy hy' cs j
  have Pp := precAt_pos hs hs' hy hy' cs j
  have iP := inv_precAt hs hs' hy hy' cs j
  set d := den (fix s y a) (gram cs) j
  set D₀ := 2 ^ 512 * (y ^ 2 * precAt s y cs j)
  have dp : (0 : ℝ) < d := lt_of_lt_of_le (by norm_num) hd'
  have dn : 0 < d := by exact_mod_cast dp
  have Dp : (0 : ℝ) < D₀ := lt_of_lt_of_le (by norm_num) D
  set Y := (fix s y a).Y
  set A := (fix s y a).A
  have hY : |(Y : ℝ) - 2 ^ 512 * y ^ 2| ≤ 1 := nat_floor_near (by positivity)
  have hA : |(A : ℝ) - 2 ^ 512 * a ^ 2| ≤ 1 := nat_floor_near (by positivity)
  set T := Y * 2 ^ 512 / d
  have t1 : |(T : ℝ) - (Y * 2 ^ 512 : ℕ) / d| ≤ 1 := ndiv_near _ _ dn
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at t1
  have ex : |(Y : ℝ) * 2 ^ 512 - 2 ^ 1024 * y ^ 2| ≤ 2 ^ 512 := by
    rw [show (Y : ℝ) * 2 ^ 512 - 2 ^ 1024 * y ^ 2 = 2 ^ 512 * ((Y : ℝ) - 2 ^ 512 * y ^ 2) by ring, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ 512 * |(Y : ℝ) - 2 ^ 512 * y ^ 2| ≤ 2 ^ 512 * 1 := by gcongr
      _ = _ := mul_one _
  have hB : |(2 : ℝ) ^ 1024 * y ^ 2| ≤ 2 ^ 1024 * y ^ 2 := le_of_eq (abs_of_pos (by positivity))
  have qn := quot_near dp Dp ex hd hB
  have e : (2 : ℝ) ^ 1024 * y ^ 2 / D₀ = 2 ^ 512 / precAt s y cs j := by
    simp only [D₀]; have : y ≠ 0 := by linarith
    field_simp
  rw [e] at qn
  have b1 : (2 : ℝ) ^ 512 / d ≤ 1 := by rw [div_le_iff₀ dp]; calc (2 : ℝ) ^ 512 ≤ 2 ^ 517 := by norm_num
                                                                  _ ≤ _ := by linarith
  have b2 : (2 : ℝ) ^ 1024 * y ^ 2 * 2 ^ 35 / (d * D₀) ≤ 2 ^ 44 := by
    rw [div_le_iff₀ (mul_pos dp Dp)]
    have : (2 : ℝ) ^ 1024 * y ^ 2 * 2 ^ 35 = 2 ^ 547 * (2 ^ 512 * y ^ 2) := by ring
    rw [this]
    have : 2 ^ 512 * y ^ 2 ≤ D₀ * s ^ 2 := by
      simp only [D₀]
      have : 1 ≤ precAt s y cs j * s ^ 2 := by rw [div_le_iff₀ Pp] at iP; linarith
      nlinarith [show (0 : ℝ) ≤ 2 ^ 512 * y ^ 2 by positivity]
    calc (2 : ℝ) ^ 547 * (2 ^ 512 * y ^ 2) ≤ 2 ^ 547 * (D₀ * s ^ 2) := by gcongr
      _ ≤ 2 ^ 547 * (D₀ * 2 ^ 14) := by have : s ^ 2 ≤ 2 ^ 14 := by nlinarith
                                        gcongr
      _ = 2 ^ 44 * (2 ^ 517 * D₀) := by ring
      _ ≤ 2 ^ 44 * (d * D₀) := by gcongr
  have tT : |(T : ℝ) - 2 ^ 512 / precAt s y cs j| ≤ 2 ^ 45 := by
    have := abs_sub_le (T : ℝ) ((Y : ℝ) * 2 ^ 512 / d) (2 ^ 512 / precAt s y cs j)
    calc _ ≤ _ := this
      _ ≤ 1 + (2 ^ 512 / d + 2 ^ 1024 * y ^ 2 * 2 ^ 35 / (d * D₀)) := add_le_add t1 qn
      _ ≤ 1 + (1 + 2 ^ 44) := by gcongr
      _ ≤ _ := by norm_num
  set V1 := 2 ^ 512 * (1 / precAt s y cs j - a ^ 2)
  have V10 : 0 ≤ V1 := mul_nonneg (by positivity) (sub_nonneg.2 (hU j))
  have tA : |((T - A : ℕ) : ℝ) - V1| ≤ 2 ^ 46 := by
    have e2 : V1 = 2 ^ 512 / precAt s y cs j - 2 ^ 512 * a ^ 2 := by simp only [V1]; ring
    by_cases h : A ≤ T
    · rw [Nat.cast_sub h, e2]
      rw [show (T : ℝ) - A - (2 ^ 512 / precAt s y cs j - 2 ^ 512 * a ^ 2) =
        ((T : ℝ) - 2 ^ 512 / precAt s y cs j) - ((A : ℝ) - 2 ^ 512 * a ^ 2) by ring]
      calc _ ≤ |(T : ℝ) - 2 ^ 512 / precAt s y cs j| + |(A : ℝ) - 2 ^ 512 * a ^ 2| := abs_sub _ _
        _ ≤ 2 ^ 45 + 1 := add_le_add tT hA
        _ ≤ _ := by norm_num
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg V10, e2]
      have hTA : (T : ℝ) < A := by exact_mod_cast (show T < A by omega)
      rw [abs_le] at tT hA
      have : (2 : ℝ) ^ 45 + 1 ≤ 2 ^ 46 := by norm_num
      linarith [tT.1, tT.2, hA.1, hA.2]
  set v := (T - A) * 2 ^ 512
  have tv : |(v : ℝ) - 2 ^ 512 * V1| ≤ 2 ^ 558 := by
    simp only [v]; rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      show ((T - A : ℕ) : ℝ) * 2 ^ 512 - 2 ^ 512 * V1 = 2 ^ 512 * (((T - A : ℕ) : ℝ) - V1) by ring, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ 512 * |((T - A : ℕ) : ℝ) - V1| ≤ 2 ^ 512 * 2 ^ 46 := by gcongr
      _ = _ := by norm_num
  have hsq := nat_sqrt_near v (mul_nonneg (by positivity) V10) tv
  have e3 : √(2 ^ 512 * V1) = 2 ^ 512 * √(1 / precAt s y cs j - a ^ 2) := by
    simp only [V1]; rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have e4 : √((2 : ℝ) ^ 558) = 2 ^ 279 := by
    rw [show (2 : ℝ) ^ 558 = (2 ^ 279) ^ 2 by rw [← pow_mul], Real.sqrt_sq (by positivity)]
  rw [e3, e4] at hsq
  exact hsq.trans (by norm_num)
/-- **The centre of one polynomial.** -/
theorem centrePoly_near (hG : ∑ k, |(gram cs k : ℝ)| ≤ 2 ^ 34) (ha : 7.5 ≤ a) (hU : ∀ j, a ^ 2 ≤ 1 / precAt s y cs j)
    (zb Xb : Fin 256 → ℤ) (hZ : ∑ k, |(zb k : ℝ)| ≤ 2 ^ 46) (hX : ∀ j, |(Xb j : ℝ)| ≤ 1152) (k : Fin 256) :
    |(centrePoly (fix s y a) (den (fix s y a) (gram cs)) zb Xb k : ℝ) / 2 ^ 256 -
      unhat (fun j => hat (fun k => (zb k : ℝ)) j / (y ^ 2 * precAt s y cs j) + √(1 / precAt s y cs j - a ^ 2) / 64 * Xb j) k|
      ≤ 1 / 2 ^ 219 := by
  set w := fun j => hat (fun k => (zb k : ℝ)) j / (y ^ 2 * precAt s y cs j) + √(1 / precAt s y cs j - a ^ 2) / 64 * Xb j
  set W : Fin 256 → ℤ := fun j => forth zb j * 2 ^ 514 / (den (fix s y a) (gram cs) j : ℤ) +
    (root (fix s y a) (den (fix s y a) (gram cs) j) : ℤ) * Xb j
  have hW : ∀ j, |(W j : ℝ) - 2 ^ 518 * w j| ≤ 2 ^ 292 := fun j => by
    have q := q1_near (a := a) hs hs' hy hy' cs hG zb hZ j
    have r := root_near hs hs' hy hy' cs hG hU j
    simp only [W, w]
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [show ((forth zb j * 2 ^ 514 / (den (fix s y a) (gram cs) j : ℤ) : ℤ) : ℝ) +
        (root (fix s y a) (den (fix s y a) (gram cs) j) : ℝ) * Xb j -
        2 ^ 518 * (hat (fun k => (zb k : ℝ)) j / (y ^ 2 * precAt s y cs j) + √(1 / precAt s y cs j - a ^ 2) / 64 * Xb j) =
      (((forth zb j * 2 ^ 514 / (den (fix s y a) (gram cs) j : ℤ) : ℤ) : ℝ) -
        2 ^ 518 * (hat (fun k => (zb k : ℝ)) j / (y ^ 2 * precAt s y cs j))) +
      Xb j * ((root (fix s y a) (den (fix s y a) (gram cs) j) : ℝ) - 2 ^ 512 * √(1 / precAt s y cs j - a ^ 2)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    calc _ ≤ (2 : ℝ) ^ 77 + 1152 * 2 ^ 281 := add_le_add q (mul_le_mul (hX j) r (abs_nonneg _) (by norm_num))
      _ ≤ _ := by norm_num
  have hw : ∀ j, |w j| ≤ 2 ^ 44 := fun j => by
    simp only [w]
    have Pp := precAt_pos hs hs' hy hy' cs j
    have yP : 39 ≤ y ^ 2 * precAt s y cs j := by rw [y_precAt hs hs' hy hy']; linarith [ratio39 hs hs' hy hy', specSum_nonneg cs j]
    have h1 : |hat (fun k => (zb k : ℝ)) j| ≤ 2 ^ 43 :=
      (hat_abs_le _ j).trans (by rw [div_le_iff₀ (by norm_num)]; exact hZ.trans (by norm_num))
    have h2 : |hat (fun k => (zb k : ℝ)) j / (y ^ 2 * precAt s y cs j)| ≤ 2 ^ 43 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < y ^ 2 * precAt s y cs j by linarith)]
      exact (div_le_self (abs_nonneg _) (by linarith)).trans h1
    have h3 : √(1 / precAt s y cs j - a ^ 2) ≤ 128 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have := inv_precAt hs hs' hy hy' cs j; nlinarith
    have h4 : |√(1 / precAt s y cs j - a ^ 2) / 64 * (Xb j : ℝ)| ≤ 2304 := by
      rw [abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      have := hX j
      calc √(1 / precAt s y cs j - a ^ 2) / 64 * |(Xb j : ℝ)| ≤ 128 / 64 * 1152 := by gcongr
        _ = 2304 := by norm_num
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (2 : ℝ) ^ 43 + 2304 := add_le_add h2 h4
      _ ≤ _ := by norm_num
  have hWb : ∀ j, |(W j : ℝ)| ≤ 2 ^ 563 := fun j => by
    have a1 := abs_sub_abs_le_abs_sub (W j : ℝ) (2 ^ 518 * w j)
    have a2 : |(2 : ℝ) ^ 518 * w j| ≤ 2 ^ 562 := by
      rw [abs_mul, abs_of_pos (pow_pos (by norm_num) _)]
      calc (2 : ℝ) ^ 518 * |w j| ≤ 2 ^ 518 * 2 ^ 44 := by gcongr; exact hw j
        _ = 2 ^ 562 := by norm_num
    calc |(W j : ℝ)| ≤ |(W j : ℝ) - 2 ^ 518 * w j| + |(2 : ℝ) ^ 518 * w j| := by linarith
      _ ≤ 2 ^ 292 + 2 ^ 562 := add_le_add (hW j) a2
      _ ≤ _ := by norm_num
  -- the sum by the table
  have s1 := sum_entry_near (fun t => (W t : ℝ)) fun t => (k, t)
  simp only at s1
  have sW : ∑ t, |(W t : ℝ)| ≤ 2 ^ 571 := by
    calc ∑ t, |(W t : ℝ)| ≤ ∑ _t : Fin 256, (2 : ℝ) ^ 563 := sum_le_sum fun t _ => hWb t
      _ = 2 ^ 571 := by simp; norm_num
  have s2 : |2 ^ 512 * ∑ t, (W t : ℝ) * casAt k t - 2 ^ 1034 * unhat w k| ≤ 2 ^ 813 := by
    have e : (2 : ℝ) ^ 1034 * unhat w k = 2 ^ 512 * ∑ t, 2 ^ 518 * w t * casAt k t := by
      simp only [unhat, mul_sum]; refine sum_congr rfl fun t _ => ?_; ring
    rw [e, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity)]
    have : |∑ t, ((W t : ℝ) * casAt k t - 2 ^ 518 * w t * casAt k t)| ≤ 2 ^ 301 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t, |(W t : ℝ) * casAt k t - 2 ^ 518 * w t * casAt k t| ≤ ∑ _t : Fin 256, (2 : ℝ) ^ 293 := sum_le_sum fun t _ => by
            rw [← sub_mul, abs_mul]
            calc |(W t : ℝ) - 2 ^ 518 * w t| * |casAt k t| ≤ 2 ^ 292 * 2 := mul_le_mul (hW t) (cas_le _) (abs_nonneg _) (by positivity)
              _ = 2 ^ 293 := by norm_num
        _ = 2 ^ 301 := by simp; norm_num
    calc (2 : ℝ) ^ 512 * |∑ t, ((W t : ℝ) * casAt k t - 2 ^ 518 * w t * casAt k t)| ≤ 2 ^ 512 * 2 ^ 301 := by gcongr
      _ = 2 ^ 813 := by norm_num
  have hh : |(home W k : ℝ) - 2 ^ 1034 * unhat w k| ≤ 2 ^ 814 := by
    have e : (home W k : ℝ) = ∑ t, (W t : ℝ) * (entry k t : ℝ) := by simp only [home]; push_cast; rfl
    rw [e]
    calc _ ≤ |∑ t, (W t : ℝ) * (entry k t : ℝ) - 2 ^ 512 * ∑ t, (W t : ℝ) * casAt k t| +
          |2 ^ 512 * ∑ t, (W t : ℝ) * casAt k t - 2 ^ 1034 * unhat w k| := abs_sub_le _ _ _
      _ ≤ 2 ^ 571 + 2 ^ 813 := add_le_add (s1.trans sW) s2
      _ ≤ _ := by norm_num
  have o := ediv_near (home W k) (2 ^ 778) (pow_pos (by norm_num) _)
  rw [Int.cast_pow, Int.cast_ofNat] at o
  have ecp : centrePoly (fix s y a) (den (fix s y a) (gram cs)) zb Xb k = home W k / 2 ^ 778 := rfl
  rw [ecp]
  have hc : (0 : ℝ) < 2 ^ 778 := pow_pos (by norm_num) _
  have e : (home W k : ℝ) / 2 ^ 778 - 2 ^ 256 * unhat w k = ((home W k : ℝ) - 2 ^ 1034 * unhat w k) / 2 ^ 778 := by
    rw [div_sub' hc.ne', ← mul_assoc, ← pow_add]
  have key : |(home W k : ℝ) / 2 ^ 778 - 2 ^ 256 * unhat w k| ≤ 2 ^ 36 := by
    rw [e, abs_div, abs_of_pos hc]
    calc |(home W k : ℝ) - 2 ^ 1034 * unhat w k| / 2 ^ 778 ≤ 2 ^ 814 / 2 ^ 778 := div_le_div_of_nonneg_right hh hc.le
      _ = 2 ^ 36 := by rw [div_eq_iff hc.ne', ← pow_add]
  have fin : |((home W k / 2 ^ 778 : ℤ) : ℝ) - 2 ^ 256 * unhat w k| ≤ 1 + 2 ^ 36 :=
    calc _ ≤ |((home W k / 2 ^ 778 : ℤ) : ℝ) - (home W k : ℝ) / 2 ^ 778| + |(home W k : ℝ) / 2 ^ 778 - 2 ^ 256 * unhat w k| :=
          abs_sub_le _ _ _
      _ ≤ 1 + 2 ^ 36 := add_le_add o key
  have hd : (0 : ℝ) < 2 ^ 256 := pow_pos (by norm_num) _
  have e2 : ((home W k / 2 ^ 778 : ℤ) : ℝ) / 2 ^ 256 - unhat w k =
      (((home W k / 2 ^ 778 : ℤ) : ℝ) - 2 ^ 256 * unhat w k) / 2 ^ 256 := div_sub' hd.ne'
  rw [e2, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  calc _ ≤ (1 : ℝ) + 2 ^ 36 := fin
    _ ≤ 1 / 2 ^ 219 * 2 ^ 256 := by norm_num
end
end Cost.Short
