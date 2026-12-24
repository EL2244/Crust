import Pingo.Coin.Proof.Window
import Pingo.Coin.Proof.Lack
import Pingo.Coin.Witness.Tables

/-! # The window and the lack: premises that are met, and controls

On the first row an attempt with two honest signers and one cheater passes the window. The last case of the chain passes
if far lies at the window or at `256 n_E`, or if the totals may pass 7.5 nats. Each part of the lack is needed, and the bound
on its mass is finite and not zero. -/
noncomputable section
namespace Pingo.Coin.Witness
open Common Finset Classical Pingo.Coin.Proof
open scoped ENNReal

lemma small {x : ℤ} (h : |x| ≤ 2696) : (|x| : ℤ) * delta ≤ 7.3 := by
  have h' : ((|x| : ℤ) : ℝ) ≤ 2696 := by exact_mod_cast h
  have := Real.log_two_lt_d9
  have d : 2696 * delta ≤ 7.3 := by unfold delta; linarith
  exact (mul_le_mul_of_nonneg_right h' delta_pos.le).trans d

/-- **The premises of part (c) are met.** The coin is 767, the honest scores are 100 and -30, and the cheater's score is 150,
in `[-200, 200]`. The value 987 lies in the window `[396, 2612)`. -/
theorem window_met :
    let b : CoinBits first.nE := ((tops, tops), fun i => decide (i.val < 2))
    let ρ : Fin 3 → Score := ![8000, 4242, 17]
    let n : Fin 3 → ℤ := ![100, -30, 0]
    let o : Fin 3 → Score := ![shown 100 8000, shown (-30) 4242, shown 150 17]
    let H : Finset (Fin 3) := {0, 1}
    (∀ i ∈ H, o i = shown (n i) (ρ i)) ∧ ∑ j ∈ univ \ H, (o j + ρ j) = ((150 : ℤ) : Score) ∧
    (|∑ i ∈ H, n i + 200| : ℤ) * delta ≤ 7.3 ∧ (|∑ i ∈ H, n i + -200| : ℤ) * delta ≤ 7.3 ∧
    first.InWindow (total (masked (first.coin b) univ ρ) univ o) ∧
    (total (masked (first.coin b) univ ρ) univ o).val = 987 := by
  refine ⟨by decide +kernel, by decide +kernel, small (by decide +kernel), small (by decide +kernel), ?_, by decide +kernel⟩
  unfold Row.InWindow
  decide +kernel

/-- If the last case passes at an honest total `x` within 7.3 nats, part (c) fails for the row. -/
lemma not_window {r : Row} (x : ℤ) (hx : |x| ≤ 2696)
    (h : r.InWindow (r.coin ((zeros, zeros), fun _ => true) + x : ℤ)) : ¬ r.Window := by
  intro hw
  have e := total_eq (ι := Unit) (A := univ) (H := univ) (r.coin ((zeros, zeros), fun _ => true)) (ρ := fun _ => 0)
    (o := fun _ => shown x 0) (n := fun _ => x) (nC := 0) subset_rfl (fun _ _ => rfl) (by simp)
  have := (hw Unit univ univ ((zeros, zeros), fun _ => true) (fun _ => 0) (fun _ => shown x 0) (fun _ => x) 0 0 0 subset_rfl
    (fun _ _ => rfl) (by simp) le_rfl le_rfl (small (by simpa using hx)) (small (by simpa using hx))
    (by rw [e]; simpa using h)).1
  exact this.ne ((ones_eq_iff _ _).2 ⟨le_rfl, fun _ _ => rfl, fun i hi => absurd hi i.2.ne⟩)

/-- **Control.** With far at the window the last case passes. -/
theorem far_at_window : ¬ ({first with far := 512} : Row).Window :=
  not_window 0 (by norm_num) (by unfold Row.InWindow; decide +kernel)

/-- **Control.** With the plain chain, where `n_E` ones give `K = n_E`, the last case passes at an honest total of -461 units,
which is 1.25 nats. -/
theorem plain_chain : ¬ ({first with far := 256 * 12} : Row).Window :=
  not_window (-461) (by norm_num) (by unfold Row.InWindow; decide +kernel)

/-- **Control.** The bound on the totals is needed: on the first row the last case passes at a total of -2,765 units, which
is under 7.5 nats. -/
theorem total_bound_needed : first.InWindow (first.coin ((zeros, zeros), fun _ => true) + -2765 : ℤ) ∧
    2765 * delta < 7.5 := by
  have := Real.log_two_lt_d9
  refine ⟨by unfold Row.InWindow; decide +kernel, by unfold delta; linarith⟩

lemma coinInf_pos (e : ℤ) : 0 < coinInf e :=
  (ENNReal.ofReal_pos.2 (mul_pos (sub_pos.2 eps_lt_one) (geometric_pos e))).trans_le (within_coinInf e).1

/-- **Control.** The part of the lack from `K < 0` is needed. Take the honest total 397 and no cheater. At `v = 396`, in `𝒲`, the
coin would have to be -1. -/
theorem low_part_needed :
    ¬ upsilonInf (.pure 397) 396 ≤ first.upsilon (.pure 397) 396 + upsilonPart (Set.Ici (first.nE : ℤ)) (.pure 397) 396 := by
  rw [upsilon_apply, upsilonInf, upsilonPart, mean_pure, mean_pure, mean_pure, Row.coinLaw, coinLaw_apply, coinPart_eq,
    if_neg (by norm_num), if_neg (by decide +kernel), digitsLaw_zero _ _ (by decide +kernel)]
  simpa using (coinInf_pos _).ne'

/-- **Control.** The part from `K ≥ n_E` is needed. Take the honest total -461 and no cheater. At `v = 2611`, in `𝒲`, the coin
would have to be `3072 = 256 n_E`. -/
theorem high_part_needed :
    ¬ upsilonInf (.pure (-461)) 2611 ≤ first.upsilon (.pure (-461)) 2611 + upsilonPart (Set.Iio 0) (.pure (-461)) 2611 := by
  rw [upsilon_apply, upsilonInf, upsilonPart, mean_pure, mean_pure, mean_pure, Row.coinLaw, coinLaw_apply, coinPart_eq,
    if_neg (by decide +kernel), if_neg (by decide +kernel), digitsLaw_zero _ _ (by decide +kernel)]
  simpa using (coinInf_pos _).ne'

/-- **Control.** With no lack, `Υ_∞ ≤ Υ` fails on `𝒲`. -/
theorem lack_needed : ¬ ∀ (p : PMF ℤ) (top bottom v : ℤ), first.v0 - top ≤ v → v < first.v1 - bottom →
    upsilonInf p v ≤ first.upsilon p v := fun h =>
  low_part_needed ((h _ 0 0 396 (by decide +kernel) (by decide +kernel)).trans le_self_add)

/-- **The bound has content.** On the first row, with the honest total 0 and extreme totals `652 = v₀ + 256` and
`-716 = v₁ - 256 · 13`, the two terms are `δ⁺ = 1` and `δ⁻ = 2⁻¹³`. With extreme totals 0, both terms are zero, and so is the lack. -/
theorem lack_values : first.deltaPlus (.pure 0) 652 = 1 ∧ first.deltaMinus (.pure 0) (-716) = ENNReal.ofReal (2⁻¹ ^ 13) ∧
    ∑' v, first.lack (.pure 0) 0 0 v = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Row.deltaPlus, mean_pure, show (first.v0 : ℤ) - 652 - 0 = -(256 * (1 : ℕ)) by decide +kernel, zpow_neg, rho_chain]
    norm_num
  · rw [Row.deltaMinus, mean_pure, show (first.v1 : ℤ) - -716 - 0 = 256 * (13 : ℕ) by decide +kernel, rho_chain,
      show first.nE = 12 from rfl]
    norm_num
  · rw [tsum_lack, mean_pure, mean_pure, Ico_eq_empty_of_le (by decide +kernel), Ico_eq_empty_of_le (by decide +kernel)]
    simp

/-- **Formulas and ranges do not make the lack small.** The first row with a chain of one bit meets them all, and there
`δ⁻ ≥ 1/2 - 2⁻¹⁰` at the totals 0. -/
theorem short_chain : ({first with nE := 1} : Row).Values ∧ ({first with nE := 1} : Row).Sizes ∧
    ENNReal.ofReal (2⁻¹ - 2⁻¹ ^ 10) ≤ ({first with nE := 1} : Row).deltaMinus (.pure 0) 0 := by
  have v := rowValues first first_mem
  have s := rowSizes.2 first first_mem
  refine ⟨⟨v.Bt, v.v0, v.v1, v.far, v.nearest, v.half, v.theta, v.extra, v.length⟩,
    ⟨s.corrupt, s.active, s.deviation, by decide, s.window, by decide +kernel, s.stock, s.nonce, s.widths⟩, ?_⟩
  rw [Row.deltaMinus, mean_pure, ← rho_chain 10]
  exact ENNReal.ofReal_le_ofReal (sub_le_sub (by norm_num) (rho_anti (by decide +kernel)))

end Pingo.Coin.Witness
