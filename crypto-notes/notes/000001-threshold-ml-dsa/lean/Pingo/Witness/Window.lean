import Pingo.Witness.Small
import Pingo.Game.Looped
import Pingo.Game.Honest.RefusalsWindow
import Pingo.Scores.Main

/-! # Pingo: an honest attempt passes the window

In the game on attempts, with exact draws, a part that passes the key check at each signer and a matrix with even cosets, the sum of the
scores of an active set and the coin lies in the window with a chance of at least `ρ₀^v₀ - ρ₀^v₁ - 2⁻⁴⁰`, for all strings, void ones
included, and admissible challenges that are fixed before the draws. This is one in eight or more on a ramp, and one in twenty or more on each row. It is one attempt and not a run, and the
tests of Combine on the response and the hints have no bound here. -/
noncomputable section
namespace Pingo.Witness
open Classical Finset Real Common Pingo.Coin Scores JointTest
open scoped ENNReal

theorem total_passes {Γ : Family} (row : Γ.row ∈ rows) (A : Team Γ) {c : Challenge} (hc : Fit c) :
    .ofReal ((1 - eps) * (rho ^ Γ.row.v0 - rho ^ Γ.row.v1)) ≤
      mean (Γ.row.upsilon (honest ∅ A)) (fun v => ind ((Γ.row.v0 : ℤ) ≤ v ∧ v < Γ.row.v1)) + .ofReal (1 / 2 ^ 48) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Coin.rowSizes.2 _ row).window.1.le
  have inj : Function.Injective fun e : ℕ => ((Γ.row.v0 + e : ℕ) : ℤ) := fun _ _ e => by dsimp only at e; omega
  have l := (small_met row).1 A (fun _ => none) c hc
  have o (ω) : Open ∅ A (fun _ => none) ω c := by simp [Open]
  simp only [lackAt, if_pos (o _), top, bottom, inter_empty, sum_empty, add_sub_cancel_left, mean_const] at l
  have e1 : eps ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  have lt : rho < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  have pos (e : ℤ) : 0 ≤ (1 - eps) * geometric e := mul_nonneg (by linarith) (mul_nonneg (by linarith) (zpow_pos Honest.rho_pos e).le)
  rw [hm, ← Honest.sum_geometric, mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => pos _, ← hm]
  refine (sum_le_sum fun e he => (Game.Looped.le_upsilonInf _ (Relation.dev Γ.row) _).trans
    (((Coin.lack Γ.row (honest ∅ A)).1 0 0).1 _ (by omega) (by have := mem_range.1 he; omega))).trans ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (le_trans ?_ l)
  · rw [← sum_image (f := Γ.row.upsilon (honest ∅ A)) inj.injOn]
    refine le_trans (sum_le_sum fun v hv => ?_) (ENNReal.sum_le_tsum _)
    obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    beta_reduce
    rw [ind_pos (by have := mem_range.1 he; omega), mul_one]
  · rw [← sum_image (f := Γ.row.lack (honest ∅ A) 0 0) inj.injOn]; exact ENNReal.sum_le_tsum _

theorem shown_le {T : Test} {good n} (hm : T.Meets good n) {d k} (ok : good d k) (A tw c) (hc : ∀ i, Fit (c i)) (φ : ℤ → ℝ≥0∞) :
    mean (T.joint d k A tw c) (fun x => φ x.2.1) ≤ .ofReal n.k ^ #(T.crew A) * mean (T.total A) fun x => φ x.1 := by
  refine (mean_map (T.joint d k A tw c) (fun x => ((fun i => Common.image k.1.2 (x.1 i), x.2) : (T.crew A → Common.Vec 6 Fq) × ℤ × Bool))
    fun y => φ y.2.1).ge.trans ?_
  refine (ENNReal.tsum_le_tsum fun y : (T.crew A → Common.Vec 6 Fq) × ℤ × Bool => mul_le_mul_left (hm.shown d k ok A tw c hc y.1 y.2) _).trans_eq ?_
  rw [ENNReal.tsum_prod']
  simp only [mul_assoc, ENNReal.tsum_mul_left, ← indep_apply (fun _ : T.crew A => inside)]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, mean]

/-- **An honest attempt misses the window** with a chance of at most `1 - (ρ₀^v₀ - ρ₀^v₁) + 2⁻⁴⁰`. -/
theorem window_rate {Γ : Family} (row : Γ.row ∈ rows) (draws : Γ.draws = exact Γ.row Γ.tw) (h : Handed Γ) (some : 0 < Γ.row.active)
    {d k} (good : Good Γ ∅ h d k) (A : Team Γ) (tw) (c) (hc : ∀ i, Fit (c i)) :
    mean ((test Γ ∅ h some).joint d k A tw c) (fun x => ind ¬ ((Γ.row.v0 : ℤ) ≤ x.2.1 ∧ x.2.1 < Γ.row.v1)) ≤
      .ofReal (1 - (rho ^ Γ.row.v0 - rho ^ Γ.row.v1) + 1 / 2 ^ 40) := by
  have hm := Scores.meets Γ ∅ h some _ 2 _ row draws (by simp) (by norm_num) le_rfl (by norm_num) (by norm_num) (small_met row).1 (small_met row).2
  set T := test Γ ∅ h some
  let φ (v : ℤ) := ind ¬ ((Γ.row.v0 : ℤ) ≤ v ∧ v < Γ.row.v1)
  set K := (figures Γ.row (1 + 1 / 2 ^ 48) 2 (1 / 2 ^ 200)).k
  have a : mean (T.joint d k A tw c) (fun x => φ x.2.1) ≤ .ofReal K ^ #(T.crew A) * mean (Γ.row.upsilon (honest ∅ A)) φ := by
    rw [← Scores.Proof.map_fst_flaggedTotal, ← Scores.Proof.total_eq h some, mean_map]
    exact shown_le hm good A tw c hc φ
  obtain ⟨i, hi⟩ := (hm.crews A).1
  have b := total_passes row A (hc ⟨i, hi⟩)
  have s := mean_ind_add_not (Γ.row.upsilon (honest ∅ A)) fun v => (Γ.row.v0 : ℤ) ≤ v ∧ v < Γ.row.v1
  have k1 : 1 ≤ K := hm.ranges.1
  have k2 : K ^ #(T.crew A) ≤ 1 + 1 / 2 ^ 70 := by
    have size := Coin.rowSizes.2 _ row
    have : K ≤ 1 + 1 / 2 ^ 80 := by simp only [K, figures, cutFactor, cut, smoothFactor]; norm_num
    exact (pow_le_pow_right₀ k1 ((hm.crews A).2.trans (size.active.2.1.trans size.corrupt.2.2.2))).trans
      ((pow_le_pow_left₀ (by linarith) this 17).trans (by norm_num))
  have e0 : 0 ≤ eps := rpow_nonneg zero_le_two _
  have e1 : eps ≤ 2⁻¹ ^ 42 := (rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ ((-42 : ℤ) : ℝ) by norm_num)).trans_eq
    (by rw [rpow_intCast]; norm_num)
  have lt : rho ≤ 1 := (rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)).le
  have x1 : rho ^ Γ.row.v0 - rho ^ Γ.row.v1 ≤ 1 := (sub_le_self _ (pow_pos Honest.rho_pos _).le).trans (pow_le_one₀ Honest.rho_pos.le lt)
  have x0 : 0 ≤ rho ^ Γ.row.v0 - rho ^ Γ.row.v1 := sub_nonneg.2 (pow_le_pow_of_le_one Honest.rho_pos.le lt (Coin.rowSizes.2 _ row).window.1.le)
  generalize rho ^ Γ.row.v0 - rho ^ Γ.row.v1 = x at *
  rw [← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at b
  replace s := congrArg ENNReal.toReal s
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at s
  refine a.trans ?_
  rw [← ENNReal.ofReal_toReal (mean_ind_ne_top _ _), ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right k2 ENNReal.toReal_nonneg).trans ?_)
  have := ENNReal.toReal_nonneg (a := mean (Γ.row.upsilon (honest ∅ A)) fun v => ind ((Γ.row.v0 : ℤ) ≤ v ∧ v < Γ.row.v1))
  nlinarith [mul_le_mul e1 x1 x0 (by norm_num)]

/-- **The figures.** -/
theorem window_figures : ∀ ρ ∈ rows, let x := rho ^ ρ.v0 - rho ^ ρ.v1 - 1 / 2 ^ 40; 1 / 20 ≤ x ∧ (ρ.key = .ramp → 1 / 8 ≤ x) := by
  intro ρ row x
  obtain ⟨a, b, c⟩ := (by decide : ∀ ρ ∈ rows, ρ.v0 ≤ 1088 ∧ 256 * 9 ≤ ρ.v1 ∧ (ρ.key = .ramp → ρ.v0 ≤ 752)) ρ row
  have p := Honest.rho_pos
  have lt : rho ≤ 1 := (rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)).le
  have v1 : rho ^ ρ.v1 ≤ 2⁻¹ ^ 9 := Honest.rho_pow 9 ▸ pow_le_pow_of_le_one p.le lt b
  have x1 : 0.0525 ≤ rho ^ 1088 := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by
    rw [← pow_mul, show 1088 * 4 = 256 * 17 from rfl, Honest.rho_pow]; norm_num)
  have x2 : 0.13 ≤ rho ^ 752 := le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (by positivity) (by
    rw [← pow_mul, show 752 * 16 = 256 * 47 from rfl, Honest.rho_pow]; norm_num)
  replace x1 := x1.trans (pow_le_pow_of_le_one p.le lt a)
  refine ⟨by simp only [x]; linarith, fun r => ?_⟩
  replace x2 := x2.trans (pow_le_pow_of_le_one p.le lt (c r))
  simp only [x]; linarith
end Pingo.Witness
