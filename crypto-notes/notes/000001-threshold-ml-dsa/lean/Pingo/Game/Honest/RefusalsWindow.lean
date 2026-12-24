import Pingo.Statement.Refusals
import Pingo.Coin.Main
import Common.Tools.Mean

/-! # Pingo, an honest run: the coin alone in the window -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Common
open Pingo.Coin
open scoped ENNReal

theorem rho_pos : 0 < rho := Real.rpow_pos_of_pos two_pos _
theorem rho_pow (n : ℕ) : rho ^ (256 * n) = 2⁻¹ ^ n := by
  rw [pow_mul, rho, ← Real.rpow_natCast _ 256, ← Real.rpow_mul zero_le_two]
  norm_num
theorem sum_geometric (a n : ℕ) : ∑ e ∈ range n, geometric (a + e : ℕ) = rho ^ a - rho ^ (a + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, geometric, zpow_natCast]; ring
theorem allWindows : AllWindows := by
  intro ρ mem
  dsimp only
  obtain ⟨h0, h1, h2, h3⟩ : ρ.v0 ≤ ρ.v1 ∧ ρ.v1 ≤ 256 * ρ.nE ∧ 256 * ρ.nE ≤ ρ.far ∧ ρ.far + 255 < 2 ^ 13 :=
    (by decide +kernel : ∀ r ∈ rows, r.v0 ≤ r.v1 ∧ r.v1 ≤ 256 * r.nE ∧ 256 * r.nE ≤ r.far ∧ r.far + 255 < 2 ^ 13) ρ mem
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h0
  have inj : Function.Injective fun e : ℕ => ((ρ.v0 + e : ℕ) : ℤ) := fun _ _ e => by dsimp only at e; omega
  let S : Finset ℤ := (range m).image fun e => ((ρ.v0 + e : ℕ) : ℤ)
  have e₁ : ρ.coinLaw.toOuterMeasure {e | ρ.InWindow e} = ∑ e ∈ range m, ρ.coinLaw ((ρ.v0 + e : ℕ) : ℤ) := by
    refine (PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ (t := S) (Set.ext fun e => and_congr_left fun he => ?_)).trans
      ((PMF.toOuterMeasure_apply_finset _ S).trans (sum_image inj.injOn))
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 he
    have d := (high.digit b.1.2).2
    have d' := (low.digit b.1.1).2
    have l : coin ρ.nE ρ.far b < 2 ^ 13 := by unfold coin digits; split_ifs <;> omega
    simp only [S, Set.mem_setOf_eq, Row.InWindow, Int.cast_natCast, ZMod.val_natCast, coe_image, Set.mem_image, mem_coe, mem_range,
      Nat.cast_inj]
    rw [Nat.mod_eq_of_lt l]
    exact ⟨fun h => ⟨coin ρ.nE ρ.far b - ρ.v0, by omega, by omega⟩, fun ⟨_, _, _⟩ => by omega⟩
  have near (e) (he : e ∈ range m) : Within (ρ.coinLaw ((ρ.v0 + e : ℕ) : ℤ)) (geometric (ρ.v0 + e : ℕ)) :=
    ripple.2 ρ mem _ (Int.natCast_nonneg _) (by have := mem_range.1 he; push_cast; omega)
  have p := rho_pos
  have lt : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have pos (e : ℤ) : 0 ≤ geometric e := mul_nonneg (by linarith) (zpow_pos p e).le
  have ε₀ : 0 ≤ eps := (Real.rpow_pos_of_pos two_pos _).le
  rw [e₁, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, hm]
  constructor
  · refine le_trans ?_ (sum_le_sum fun e he => (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).1 (near e he).1)
    rw [← mul_sum, sum_geometric]
  · refine (sum_le_sum fun e he => ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by linarith) (pos _)) (near e he).2).trans ?_
    rw [← mul_sum, sum_geometric]
theorem firstWindow : FirstWindow := by
  intro ρ h
  obtain ⟨lo, hi⟩ := allWindows ρ (List.mem_of_mem_head? h)
  obtain ⟨v0, v1⟩ : ρ.v0 = 396 ∧ ρ.v1 = 2612 := by cases h; exact ⟨rfl, rfl⟩
  rw [v0, v1] at lo hi
  have p := rho_pos
  have lt : rho < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have ε₀ : 0 ≤ eps := (Real.rpow_pos_of_pos two_pos _).le
  have ε₁ : eps ≤ 2⁻¹ ^ 10 := (Real.rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ ((-10 : ℤ) : ℝ) by norm_num)).trans_eq
    (by rw [Real.rpow_intCast]; norm_num)
  have x₀ : (rho ^ 396) ^ 64 = 2⁻¹ ^ 99 := by rw [← pow_mul, ← rho_pow]
  have x₁ : 0.342 ≤ rho ^ 396 := le_of_pow_le_pow_left₀ (n := 64) (by norm_num) (by positivity) (by rw [x₀]; norm_num)
  have x₂ : rho ^ 396 ≤ 0.3425 := le_of_pow_le_pow_left₀ (n := 64) (by norm_num) (by norm_num) (by rw [x₀]; norm_num)
  have x₃ : rho ^ 2612 ≤ 2⁻¹ ^ 10 := rho_pow 10 ▸ pow_le_pow_of_le_one p.le lt.le (by norm_num)
  have x₄ : 0 ≤ rho ^ 2612 := by positivity
  generalize rho ^ 2612 = y at *
  generalize rho ^ 396 = z at *
  norm_num at ε₁ x₃
  exact ⟨le_trans (by nlinarith) lo, hi.trans (by nlinarith)⟩
end Pingo.Honest
