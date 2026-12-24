import MoulinMajority.AnyDepth.Proof.Values
/-! # Numbers and counts that the three forms share -/
noncomputable section
namespace MoulinMajority.StandardKem.OwnKeys.Values
open Finset MoulinMajority.AnyDepth
set_option exponentiation.threshold 6000

theorem bound_mono {q d h n x y : ℝ} (e : x ≤ y) : bound q d h n x ≤ bound q d h n y := by
  unfold bound searched
  gcongr
theorem root_at {j : ℕ} {c : ℝ} (c0 : 0 ≤ c) (h : ((1 : ℝ) / 2 ^ j) ^ 511 ≤ c ^ 512) : ((1 : ℝ) / 2 ^ j) ^ (511 / 512 : ℝ) ≤ c := by
  rw [show (511 / 512 : ℝ) = ((511 : ℕ) : ℝ) * ((512 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_mul (by positivity), Real.rpow_natCast]
  exact (Real.rpow_le_rpow (by positivity) h (by positivity)).trans_eq (Real.pow_rpow_inv_natCast c0 (by norm_num))
theorem value_le {x X r T : ℝ} (hx : x ≤ X) (r0 : 0 ≤ r) (hr : X + 1.26 / 2 ^ 83 ≤ r ^ 2) (hT : (4.001 / 2 ^ 48 + r) ^ 2 ≤ T) :
    bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (own (2 ^ 73)) x ≤ T :=
  bound_le (a := 1 / 2 ^ 48) (b := 1 / 2 ^ 89) (c := 5 * 2 ^ 80) (e := 2 ^ 87) (f := 1 / 2 ^ 69) (g := 1 / 2 ^ 74) (r := r)
    (by norm_num) (by norm_num) le_rfl le_rfl hx
    ⟨by norm_num, Nat.cast_nonneg _, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, r0⟩
    ⟨by norm_num, by norm_num [own], by norm_num [own], by norm_num, by norm_num [own], by norm_num [own], by norm_num,
      le_trans (add_le_add le_rfl (by norm_num [own])) hr, le_trans (pow_le_pow_left₀ (by positivity) (add_le_add (by norm_num) le_rfl) 2) hT⟩
theorem block_card {C N ρ c : ℕ} (hρ : ρ < C) (hc : c ≤ N) (N0 : 0 < N) : #{j : Fin (C * N) | j.val / N = ρ ∧ j.val % N < c} = c := by
  refine (card_bij (t := range c) (fun j _ => j.val % N) (fun j hj => mem_range.2 (mem_filter.1 hj).2.2) (fun i hi j hj e => Fin.ext ?_)
    fun i hi => ?_).trans (card_range c)
  · rw [← Nat.div_add_mod i.val N, ← Nat.div_add_mod j.val N, (mem_filter.1 hi).2.1, (mem_filter.1 hj).2.1, e]
  · have i1 : i < N := (mem_range.1 hi).trans_le hc
    have lt : N * ρ + i < C * N := by nlinarith
    have dv : (N * ρ + i) / N = ρ := by rw [Nat.mul_add_div N0, Nat.div_eq_of_lt i1, add_zero]
    have md : (N * ρ + i) % N = i := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i1]
    exact ⟨⟨_, lt⟩, mem_filter.2 ⟨mem_univ _, dv, md.trans_lt (mem_range.1 hi)⟩, md⟩
end MoulinMajority.StandardKem.OwnKeys.Values
