import Ml87.Glaze.Centred.Proof.Check.Roots
import Ml87.Glaze.SetCounts.Statement.Counted
-- A copy of `Glaze.Counted.Proof.Ledger` and `Glaze.Counted.Proof.Rows`, cut to what `Ml87.Glaze.SetCounts` reads.
/-! # The peak of an admissible challenge -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open JointTest Glaze.Game.Centred Glaze.Proof JointTest.Proof Finset
variable {c : Chal} {τ θ : ℕ}

/-- `c c*`. -/
abbrev auto (c : Chal) : Fin 256 → ℤ := polyMul c (conjugate c)
theorem power_eq (c : Chal) (j) : power c j = ‖value (real c 1) j‖ ^ 2 := by
  rw [power, value, Glaze.root]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  congr 2
  · simp [Centred.real]
  · ring_nf
theorem value_auto (c : Chal) (j) : value (real (auto c) 1) j = (power c j : ℝ) := by
  have := value_norm c 1 j
  rwa [mul_one, ← power_eq] at this
theorem adjoint_auto (c : Chal) : SelfAdjoint (real (auto c) 1) := adjoint_of_real (value_auto c)
theorem re_value {a : Glaze.Elt} (h : SelfAdjoint a) (j : Fin 256) :
    (value a j).re = co a 0 + 2 * ∑ t : Fin 128 with t ≠ 0, co a t * Real.cos (Real.pi * t.val * (2 * j.val + 1) / 256) := by
  have re (k : ℕ) : (Glaze.root j ^ k).re = Real.cos (Real.pi * k * (2 * j + 1) / 256) := by
    rw [Glaze.root, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; ring
  have := halves (fun t => co a t * Real.cos (Real.pi * t * (2 * j + 1) / 256)) (fun t h0 h1 => by
    rw [co_back h h0 (by omega), Nat.cast_sub (by omega), show Real.pi * ((256 : ℕ) - t) * (2 * j + 1) / 256 =
      (j : ℕ) * (2 * Real.pi) + (Real.pi - Real.pi * t * (2 * j + 1) / 256) by push_cast; ring, add_comm,
      Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]; ring) (by simp [co_half h])
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero, mul_one] at this
  rw [← this, value, Complex.re_sum]
  exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, re, co_val]
theorem power_cos (c : Chal) (j : Fin 256) : power c j = co (real (auto c) 1) 0 +
    2 * ∑ t : Fin 128 with t ≠ 0, co (real (auto c) 1) t * Real.cos (Real.pi * t.val * (2 * j.val + 1) / 256) := by
  rw [← re_value (adjoint_auto c), value_auto, Complex.ofReal_re]
theorem power_rev (c : Chal) (j : Fin 256) : power c j.rev = power c j := by
  rw [power_cos, power_cos]
  congr 2
  refine sum_congr rfl fun t _ => ?_
  rw [Fin.val_rev, show 256 - (j.val + 1) = 255 - j.val by omega, Nat.cast_sub (by omega), show Real.pi * t.val * (2 * ((255 : ℕ) - j.val) + 1) / 256 =
    (t : ℕ) * (2 * Real.pi) - Real.pi * t.val * (2 * j.val + 1) / 256 by push_cast; ring, Real.cos_nat_mul_two_pi_sub]
theorem sum_power (c : Chal) : ∑ j, power c j = 256 * (∑ k, c k ^ 2 : ℤ) := by
  have := avg_value_sq (real c 1)
  rw [sq_real, Glaze.avg] at this
  simp only [power_eq]; linarith
theorem sum_power_sq (c : Chal) : ∑ j, power c j ^ 2 = 256 * (∑ k, auto c k ^ 2 : ℤ) := by
  have := avg_value_sq (real (auto c) 1)
  rw [sq_real, Glaze.avg] at this
  simp only [value_auto, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  linarith
theorem peak_sq (h : Admissible τ θ c) (j : Fin 256) : 10 ^ 4 * (power c j - τ) ^ 2 ≤ 128 * θ ^ 2 := by
  have b : (10 : ℝ) ^ 4 * ((∑ t, auto c t ^ 2 : ℤ) - τ ^ 2) ≤ θ ^ 2 := by exact_mod_cast h.2.1
  have e : ∑ j, (power c j - τ) ^ 2 = 256 * ((∑ t, auto c t ^ 2 : ℤ) - τ ^ 2) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, ← sum_mul, sum_power, sum_power_sq, h.1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have ne : j ≠ j.rev := fun q => by have := congrArg Fin.val q; rw [Fin.val_rev] at this; omega
  have := sum_le_sum_of_subset_of_nonneg (s := {j, j.rev}) (subset_univ _) (f := fun j => (power c j - τ) ^ 2) fun _ _ _ => sq_nonneg _
  rw [sum_pair ne, power_rev, e] at this
  linarith
theorem fit₂ : Admissible 60 5490 fun k => if k.val < 60 then (if k.val * k.val % 90 < 50 then 1 else -1) else 0 := by unfold Admissible; decide +kernel
theorem under_peak (h : Admissible 60 5490 c) (j : Fin 256) : power c j ≤ 682 := by
  have a := peak_sq h j
  push_cast at a
  nlinarith
/-- Equation (1′) at `t = m`, `m - 1`, … fixes one weight after the other. -/
theorem unique {κ : Class} (top : κ.top ≤ κ.m) (fold : ∀ z ∈ Icc 1 κ.top, κ.fold z ≠ 0) {γ γ' : ℕ → ℚ} (h : κ.Balanced γ) (h' : κ.Balanced γ') (z : ℕ) : z ∈ Icc 1 κ.top → γ z = γ' z := by
  induction z using Nat.strong_induction_on with | _ z ih => ?_
  intro hz
  obtain ⟨z1, z2⟩ := mem_Icc.1 hz
  have t : κ.m - z + 1 ∈ Icc 1 κ.m := mem_Icc.2 (by omega)
  have e := sub_eq_zero.2 ((h _ t).trans (h' _ t).symm)
  rw [← sum_sub_distrib, sum_eq_single_of_mem z hz fun y hy ne => ?_, ← sum_sub_distrib, sum_eq_single_of_mem 1 (mem_Icc.2 ⟨le_rfl, z1⟩) fun j _ ne => by simp [Class.weight, ne], ← mul_sub] at e
  · simp only [Class.weight, if_true, show κ.m - (κ.m - z + 1) = z - 1 by omega, Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, mul_one] at e
    exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 (fold z hz)))
  · rw [← sum_sub_distrib]
    refine sum_eq_zero fun j _ => ?_
    by_cases one : j = 1
    swap; · simp [Class.weight, one]
    subst one
    rcases lt_or_gt_of_ne ne with c | c
    · simp [Class.weight, ih y c hy]
    · rw [Nat.choose_eq_zero_of_lt (show κ.m - (κ.m - z + 1) < y - 1 by omega)]; simp

end Glaze.Game.Joined.Counted
