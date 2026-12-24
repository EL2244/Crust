import Glaze.Game.Proof.Premises.Rows
import JointTest.Witness.Nonce
/-! # Glaze: an honest signer at the numbers of the row 8 of 8 -/
noncomputable section
namespace Glaze.Game.Witness
open Common hiding Vec
open Finset Real Glaze.Witness Glaze.Proof JointTest

/-- The row 8 of 8. -/
def eight : Row := ⟨8, 8, 115000, 20500, 89, 241, 13, 12, 1, none, []⟩
/-- Constant polynomials whose values have the size of a rest's values at the widths `(7.2, 1.475)`. -/
def sized : Pair := (fun i => if i.modNat = 0 then 115 else 0, fun i => if i.modNat = 0 then 24 else 0)
/-- The constant `κ = k` on the scale of the row. -/
def level (k : ℤ) : Fin 128 → ℤ := fun t => if t = 0 then k else 0

theorem eight_mem : eight ∈ rows := by simp [eight, rows]
theorem eight_scale : 657176 ≤ eight.scale ∧ eight.scale ≤ 657178 := by
  have l1 := log_two_gt_d9; have l2 := log_two_lt_d9
  have m : (eight.m₀ : ℝ) = 7 := by norm_num [Row.m₀, eight]
  rw [Row.scale, m, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith
theorem eight_dev (k : ℤ) (p : Fin 11) :
    0 < (eight.checked sized (level k)).dev p ∧
    (eight.checked sized (level k)).dev p ^ 2 = if p.val < 5 then 1653124744 else 46949506 := by
  have a : eight.dev.1 ^ 2 - 16 ^ 2 = 1653124744 := by
    simp only [Row.dev, eight]; rw [sq_sqrt (by positivity)]; norm_num
  have b : eight.dev.2 ^ 2 - 16 ^ 2 = 46949506 := by
    simp only [Row.dev, eight]; rw [sq_sqrt (by norm_num)]; norm_num
  simp only [Row.checked, a, b]
  split_ifs
  · exact ⟨by positivity, sq_sqrt (by norm_num)⟩
  · exact ⟨by positivity, sq_sqrt (by norm_num)⟩
theorem eight_reserve (k : ℤ) : (eight.checked sized (level k)).reserve = 1200 ^ 2 / 46949506 := by
  have a := (eight_dev k 0).2
  have b := (eight_dev k 5).2
  simp only [Row.checked] at a b ⊢
  norm_num at a b
  norm_num [a, b]
theorem eight_kappa (k : ℤ) : (eight.checked sized (level k)).kappa = const (k / eight.scale) := funext fun t => by
  have : selfAdjoint (level k) t = if t = 0 then k else 0 := by
    have := t.isLt
    simp only [selfAdjoint, level, Fin.ext_iff, Fin.val_zero]
    split_ifs <;> first | rfl | omega
  simp only [Row.checked, this, const]
  split <;> simp
theorem eight_poly (k : ℤ) (p : Fin 11) : (eight.checked sized (level k)).poly p = const (if p.val < 5 then 115 else 24) := funext fun t => by
  have D : eight.D = 1 := by decide +kernel
  have e {n : ℕ} (a : Fin n) : (finProdFinEquiv (a, t)).modNat = t := congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a, t))
  simp only [Row.checked, sized, D, e, const]
  split_ifs <;> simp
theorem eight_load (k : ℤ) :
    (eight.checked sized (level k)).load = fun _ => 5 * (115 ^ 2 / 1653124744) + 6 * (24 ^ 2 / 46949506) := funext fun j => by
  simp only [Checked.load, eight_poly, (eight_dev k _).2, value_const, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp [Fin.sum_univ_succ]
  ring
theorem eight_kappaSq (k : ℤ) : (eight.checked sized (level k)).kappaSq = fun _ => (k / eight.scale) ^ 2 := funext fun j => by
  simp only [Checked.kappaSq, eight_kappa, value_const, Complex.ofReal_re]

/-- On the row 8 of 8, at the deviations (40,659 and 6,852), the reserve (0.0307) and `B` (0.089) that the game derives from the row, all rounded here, the rest
`sized` passes the key check at `D₀ = 0.016` with `κ = 7160` on the scale of the row (about 0.0109). It is honest at some matrix and a challenge of 49 signs, with
`η = 2⁻¹¹⁰`. With `κ = 6900` (about 0.0105) the check refuses it. -/
def HonestAtRow : Prop := eight ∈ rows ∧ Short (level 7160) ∧ (eight.checked sized (level 7160)).Passes 49 44.76 0.016 ∧
  (∃ A, Honest (images A) (1 / 2 ^ 110) ((eight.checked sized (level 7160)).party (real challenge))) ∧
  ¬ (eight.checked sized (level 6900)).Passes 49 44.76 0.016
theorem honest_at_row : HonestAtRow := by
  obtain ⟨s1, s2⟩ := eight_scale
  have B := (Prem.rowFacts eight_mem).B.1
  have k1 : 0.01089 ≤ ((7160 : ℤ) : ℝ) / eight.scale := by rw [le_div_iff₀ (by linarith)]; push_cast; linarith
  have k2 : ((7160 : ℤ) : ℝ) / eight.scale ≤ 0.0109 := by rw [div_le_iff₀ (by linarith)]; push_cast; linarith
  have k3 : 0 ≤ ((6900 : ℤ) : ℝ) / eight.scale := by positivity
  have k4 : ((6900 : ℤ) : ℝ) / eight.scale ≤ 0.0105 := by rw [div_le_iff₀ (by linarith)]; push_cast; linarith
  have len : (eight.checked sized (level 7160)).len = eight.B := rfl
  have p : (eight.checked sized (level 7160)).Passes 49 44.76 0.016 := by
    refine ⟨eight_kappa _ ▸ selfAdjoint_const _, fun j => ?_, fun j => ?_, ?_, ?_⟩
    · rw [eight_kappa, value_const, Complex.ofReal_re]; exact le_trans (by norm_num) k1
    · rw [eight_kappaSq, eight_load, eight_reserve]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) k1 2)
    · rw [eight_kappaSq, avg_const, sd_const, len]; nlinarith
    · rw [eight_load, avg_const, sd_const, len]; nlinarith
  obtain ⟨A, hA⟩ := JointTest.Witness.good_exists
  refine ⟨eight_mem, fun t => ?_, p, ⟨A, (checks _ _ _ 49 44.76 A _ _ (by positivity) (by norm_num) (by norm_num) hA
    ⟨fun q => (eight_dev _ q).1, ?_, ?_, len ▸ le_trans (by norm_num) B⟩ (fun q => ?_) ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩
    challenge_admissible.2.2).1⟩, fun h => ?_⟩
  · unfold level; split <;> norm_num
  · rw [eight_reserve]; norm_num
  · rw [eight_reserve]; norm_num
  · rw [eight_reserve, (eight_dev _ q).2]
    split_ifs
    · rw [mul_pow, sq_sqrt (by norm_num)]; norm_num
    · norm_num
  · have a := h.2.2.1 0
    rw [eight_kappaSq, eight_load, eight_reserve] at a
    exact absurd (a.trans (pow_le_pow_left₀ k3 k4 2)) (by norm_num)

end Glaze.Game.Witness
