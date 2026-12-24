import Glaze.Proof.CombTable

/-! # The ripple of the comb keeps its bound at `D₀ = 0.0159925` -/
noncomputable section
namespace Glaze.Proof.Low
open Finset Real Table

def decay : ℝ := 1088018675503 / 2 ^ 40
def mass (k : ℕ) : ℕ := 1088018675503 ^ (k * k) * 2 ^ 100 / 2 ^ (40 * (k * k)) + 1
theorem mass_ok : ((List.range 64).map fun i => (bounds.getD i 0 + 47300) * mass (i + 1)).sum ≤ 13305 * 10 ^ 35 := by
  decide +kernel

theorem damped (i : ℕ) : exp (-freq (i + 1) ^ 2 * 0.0159925 ^ 2 / 2) ≤ decay ^ ((i + 1) * (i + 1)) := by
  have l := log_two_pos'
  set a : ℝ := (2 * π / log 2) ^ 2 * 0.0159925 ^ 2 / 2 with ha
  have a0 : 0.0105077932 ≤ a := by
    have : 9.0647201 ≤ 2 * π / log 2 := by
      rw [le_div_iff₀ l]
      have := log_two_near
      simp only [lnTwo, sc, abs_le] at this
      have p := pi_gt_d20
      norm_num at this p ⊢
      linarith [this.2]
    calc (0.0105077932 : ℝ) ≤ 9.0647201 ^ 2 * 0.0159925 ^ 2 / 2 := by norm_num
      _ ≤ a := by rw [ha]; gcongr
  have r : exp (-a) ≤ decay := by
    have s := Real.sum_le_exp_of_nonneg (x := 0.0105077932) (by norm_num) 7
    have m := exp_le_exp.2 a0
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by unfold decay; positivity)]
    refine le_trans ?_ (s.trans m)
    simp only [sum_range_succ, decay, Nat.factorial]
    norm_num
  calc exp (-freq (i + 1) ^ 2 * 0.0159925 ^ 2 / 2) = exp (-a) ^ ((i + 1) * (i + 1)) := by
        rw [← exp_nat_mul, ha, freq]; congr 1; push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le r _
theorem decay_le (k : ℕ) : decay ^ (k * k) ≤ mass k / 2 ^ 100 := by
  rw [le_div_iff₀ (by positivity), mass, decay, div_pow, ← pow_mul, div_mul_eq_mul_div]
  have := Nat.lt_floor_add_one (((1088018675503 ^ (k * k) * 2 ^ 100 : ℕ) : ℝ) / ((2 ^ (40 * (k * k)) : ℕ) : ℝ))
  rw [Nat.floor_div_eq_div] at this
  generalize 1088018675503 ^ (k * k) * 2 ^ 100 / 2 ^ (40 * (k * k)) = y at this ⊢
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at this ⊢
  exact this.le

theorem ripple_low : ripple combTable 0.0159925 ≤ (2 : ℝ) ^ (-40.5 : ℝ) := by
  have r0 : 0 ≤ decay := by unfold decay; positivity
  have r1 : decay ≤ 1 := by unfold decay; norm_num
  have q : decay ^ 65 ≤ 0.51 := by unfold decay; norm_num
  set f : ℕ → ℝ := fun k => ‖coeff combTable (k + 1)‖ * exp (-freq (k + 1) ^ 2 * 0.0159925 ^ 2 / 2)
  have f0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have tail : ∀ k, f (k + 64) ≤ 0.51 ^ 65 * 0.51 ^ k := fun k => by
    refine (mul_le_mul (coeff_le_one _) (damped (k + 64)) (exp_pos _).le zero_le_one).trans ?_
    rw [one_mul, ← pow_add]
    calc decay ^ ((k + 64 + 1) * (k + 64 + 1)) ≤ decay ^ (65 * (65 + k)) := pow_le_pow_of_le_one r0 r1 (by nlinarith)
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) q _
  have g : Summable fun k : ℕ => (0.51 : ℝ) ^ 65 * 0.51 ^ k := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have st : Summable fun k => f (k + 64) := .of_nonneg_of_le (fun _ => f0 _) tail g
  have t1 : ∑' k, f (k + 64) ≤ 1 / 2 ^ 61 := by
    refine (st.tsum_le_tsum tail g).trans ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have t2 : ∑ k ∈ range 64, f k ≤ 13305 * 10 ^ 35 / (2 ^ 64 * 177.445 * 2 ^ 100) := by
    have h : ((∑ i ∈ range 64, (bounds.getD i 0 + 47300) * mass (i + 1) : ℕ) : ℝ) ≤ 13305 * 10 ^ 35 := by
      have := mass_ok
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range] at this
      exact_mod_cast this
    refine le_trans (sum_le_sum fun k hk => ?_) ((le_of_eq (sum_div ..).symm).trans (div_le_div_of_nonneg_right
      (by push_cast at h; exact h) (by positivity)))
    refine (mul_le_mul (coeff_le (mem_range.1 hk)) ((damped k).trans (decay_le (k + 1))) (exp_pos _).le
      (by positivity)).trans (le_of_eq ?_)
    field_simp
  have le : ripple combTable 0.0159925 ≤ 1.4142 / 2 ^ 41 := by
    rw [ripple]
    change 2 * ∑' k, f k ≤ _
    rw [← ((summable_nat_add_iff 64).1 st).sum_add_tsum_nat_add 64]
    norm_num at t1 t2 ⊢
    linarith
  refine le.trans (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [← rpow_natCast ((2 : ℝ) ^ (-40.5 : ℝ)), ← rpow_mul two_pos.le,
    show (-40.5 : ℝ) * (2 : ℕ) = -(81 : ℕ) by norm_num, rpow_neg two_pos.le, rpow_natCast]
  norm_num

end Glaze.Proof.Low
