import Ml87.Glaze.Centred.Game.Proof.Heavy.Plan
import Ml87.Glaze.Centred.Game.Proof.Heavy.MassCheck
import Ml87.Glaze.Centred.Game.Proof.Figures.Sound
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Masses` at the constants of ML-DSA-87.
/-! # The masses of the proposals -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace

variable {ρ : Row}

/-! ## One cheater -/
theorem turnedMass_le (hρ : ρ ∈ rows) {c : Chal} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {t b : ℝ} (t0 : 0 ≤ t) (hb : 4101 / 4096 * ρ.B ≤ b)
    {x : Entry} (hx : Sized ρ c x) :
    turnedMass ρ c σ t x ≤ .ofReal (exp (t * (0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2)) * ∫ y, exp (t * b * y) ∂Qty.bare) := by
  have hβ : ‖padded ρ c σ x‖ * ‖dir x‖ ≤ b := (Qty.norm_mul_le hρ hσ x c hx.1 hx.2).trans hb
  have β0 : 0 ≤ ‖padded ρ c σ x‖ * ‖dir x‖ := by positivity
  have s := Qty.shelled β0 hβ (Qty.tame_exp t0) (0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2)
  have := projLaw_prob 256 1
  rw [← mean_unif_equiv (Equiv.addLeft (x.j, x.j'))] at s
  refine (lintegral_prod_le _).trans (le_trans (le_of_eq ?_) (s.trans_eq ?_))
  · rw [Glaze.unif, lintegral_smul_measure, lintegral_count, smul_eq_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [unif_apply]
    refine congrArg _ (lintegral_congr fun u => ?_)
    have l := Qty.shell_lt (x.j + j.1) (x.j' + j.2)
    obtain ⟨e1, e2⟩ := Qty.tables _ l
    simp only [bound, e1, e2, Equiv.coe_addLeft, Prod.fst_add, Prod.snd_add]
    rw [← Qty.excess_mul (Qty.ends l).le β0, Qty.lo, Qty.hi]
    congr 3
    push_cast
    norm_num
    ring
  · rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal ((Qty.integrable_exp_bare _).const_mul _)
      (.of_forall fun _ => by positivity)]
    simp only [← exp_add, mul_add t _ (b * _), mul_assoc]

/-! ## The points -/
theorem point_unit (y : ℤ × Fin 128) : point y * unit = y.1 * log 2 + combTable y.2 := by
  rw [point, combTable, Qty.Honest.log_two_eq]; push_cast; ring
theorem sum_low {t : ℝ} (ht : 1 < t) : ∑' y, pointMass (Set.Iio 0) t y = .ofReal (Qty.lowTransform t) := by
  rw [← Qty.low_transform ht, Glaze.Proof.lintegral_tablePart _ _ (by fun_prop), ENNReal.tsum_prod']
  refine tsum_congr fun K => ?_
  simp only [pointMass, point_unit, Glaze.Proof.wt]
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos (by norm_num), Qty.Honest.ofReal_two_zpow]; simp
  · exact tsum_zero
theorem sum_from {I : Set ℤ} {n : ℕ} (hI : I ⊆ Set.Ici (n : ℤ)) {s : ℝ} (hs : s ≤ 0) :
    ∑' y, pointMass I s y ≤ .ofReal (2⁻¹ ^ n * exp (s * (n * log 2))) := by
  have e : ENNReal.ofReal (2⁻¹ ^ n) = 2 ^ (-(n : ℤ)) := by rw [← Qty.Honest.ofReal_two_zpow, zpow_neg, zpow_natCast, inv_pow]
  rw [ENNReal.ofReal_mul (by positivity), e, ← Qty.Honest.tsum_halves, ← ENNReal.tsum_mul_right, ENNReal.tsum_prod',
    tsum_subtype (Set.Ici (n : ℤ)) fun K => (2 : ℝ≥0∞) ^ (-(K + 1)) * .ofReal (exp (s * (n * log 2)))]
  refine ENNReal.tsum_le_tsum fun K => ?_
  by_cases h : K ∈ I
  · rw [Set.indicator_of_mem (hI h), tsum_fintype]
    refine (sum_le_card_nsmul _ _ (2 ^ (-(K + 1)) / 128 * .ofReal (exp (s * (n * log 2)))) fun J _ => ?_).trans_eq ?_
    · rw [pointMass, if_pos h, point_unit]
      have k : (n : ℝ) ≤ K := by exact_mod_cast Set.mem_Ici.1 (hI h)
      have := (combFigures'.2.1 J).1
      have := mul_le_mul_of_nonneg_right k Qty.log_two_pos.le
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonpos_left (by linarith) hs))) _
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, Nat.cast_ofNat, ENNReal.mul_div_cancel (by simp) (by simp)]
  · simp [pointMass, h]

/-! ## One proposal -/
theorem mass_le {C : Finset (Party ρ)} {e : Party ρ → Option Entry} {c : Chal} (P : Proposal) {S L X : ℝ} (S0 : 0 ≤ S) (L0 : 0 ≤ L)
    (X0 : 0 ≤ X) (hS : ∑' y, pointMass P.I (P.σ * P.t) y ≤ .ofReal S) (hL : P.scoresMass ≤ .ofReal L)
    (he : ∀ l ∈ C, ∃ x ∈ e l, Sized ρ c x) (hX : ∀ x, Sized ρ c x → turnedMass ρ c P.σ P.t x ≤ .ofReal X) :
    P.mass C e c ≤ .ofReal (S * (L * X ^ #C * exp (-(P.σ * P.t * (P.edge ρ * unit))))) := by
  rw [← mul_assoc, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul S0,
    ENNReal.ofReal_pow X0]
  refine mul_le_mul_left (mul_le_mul' (mul_le_mul' hS hL) (prod_le_pow_card _ _ _ fun l hl => ?_)) _
  obtain ⟨x, hx, s⟩ := he l hl
  rw [Option.mem_def.1 hx]
  exact hX x s
theorem exps_le {u v w m : ℝ} {h n : ℕ} {q : ℚ} (le : h * u + n * v + w ≤ q) (hq : q ≤ 4096) (m0 : 0 ≤ m) :
    exp u ^ h * (exp v * m) ^ n * exp w ≤ Qty.expUp q * m ^ n := by
  rw [mul_pow, ← mul_assoc, mul_right_comm, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
  exact mul_le_mul_of_nonneg_right (Qty.exp_le_expUp le hq) (pow_nonneg m0 n)

theorem masses : Masses := by
  intro ρ hρ
  have k : massCheck Qty.scaled ρ (tilt ρ) = true := massChecked hρ
  simp only [massCheck, ← Qty.coefs_eq, Qty.forceQ_eq, Proof.Table.forceN_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    -Nat.reducePow] at k
  generalize ⌈243 * (tilt ρ * Qty.scaleB ρ)⌉.toNat = a at k
  obtain ⟨⟨t2, t100, a0, a1, ta, m1⟩, k⟩ := k
  have low := Qty.le_lowUp ⟨t2, t100⟩
  have t2 : (2 : ℝ) < tilt ρ := by exact_mod_cast t2
  refine ⟨by exact_mod_cast t100, fun C h e c h1 hm hT he => ?_⟩
  obtain ⟨x1, x2, k⟩ := k h (List.mem_range'_1.2 ⟨h1, by omega⟩)
  obtain ⟨B1, B2⟩ : (Qty.lowB ρ : ℝ) ≤ ρ.B ∧ ρ.B ≤ Qty.topB ρ := Qty.B_mem hρ
  have l0 : (0 : ℝ) ≤ Qty.lowB ρ := Rat.cast_nonneg.2 (by linarith [(Qty.row_ranges ρ hρ).1])
  have hb : 4101 / 4096 * ρ.B ≤ Qty.scaleB ρ := by rw [Qty.scaleB]; push_cast; linarith
  have ta := (Rat.cast_le (K := ℝ)).2 ta
  have k := (Rat.cast_le (K := ℝ)).2 k
  have m := Qty.bare_le (u := tilt ρ * Qty.scaleB ρ) ⟨a0, a1⟩ (mul_nonneg (by linarith) (by linarith)) (by push_cast at ta; exact ta) (.inr m1)
  have m0 : (0 : ℝ) ≤ Qty.realUp Qty.coefs a := Rat.cast_nonneg.2 (by linarith)
  have one (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (x) (hx : Sized ρ c x) : turnedMass ρ c σ (tilt ρ) x ≤
      .ofReal (exp (tilt ρ * (0.0037 + ρ.B / 11 - σ * ρ.B ^ 2 / 2)) * Qty.realUp Qty.coefs a) :=
    (turnedMass_le hρ hσ (by linarith) hb hx).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left m (exp_pos _).le))
  have s0 : ∑' y, pointMass (Set.Iio 0) ((1 : ℤ) * tilt ρ) y ≤ .ofReal (Qty.lowUp (tilt ρ)) := by
    rw [Int.cast_one, one_mul, sum_low (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Rat.cast_natCast] using low)
  have s1 := sum_from (I := Set.Ici ρ.chain) (s := (-1 : ℤ) * tilt ρ) subset_rfl (by push_cast; linarith)
  have s2 := sum_from (I := Set.Ico 0 ρ.chain) (n := 0) (s := (1 : ℤ) * 0) Set.Ico_subset_Ici_self (mul_zero _).le
  have low0 : (0 : ℝ) ≤ Qty.lowUp (tilt ρ) := (Qty.lowTransform_nonneg (by push_cast; linarith)).trans low
  have lean (s : ℝ) : leaningMass ρ s ^ h ≤ .ofReal (exp ((s ^ 2 - s) * ρ.B ^ 2 / 2 + |s| * 0.0012) ^ h) :=
    (ENNReal.ofReal_pow (exp_pos _).le _).ge
  have p0 := mass_le (proposal ρ h 0) low0 (by positivity) (by positivity) s0 (lean _) he (one 1 (.inl rfl))
  have p1 := mass_le (proposal ρ h 1) (by positivity) (by positivity) (by positivity) s1 (lean _) he (one (-1) (.inr rfl))
  have p2 := mass_le (proposal ρ h 2) (L := h * 2⁻¹ ^ 77) (X := 1) (by positivity) (by positivity) zero_le_one s2
    (by rw [ENNReal.ofReal_mul h.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]; exact le_rfl) he fun x hx => (turnedMass_le hρ (.inl rfl) le_rfl le_rfl hx).trans_eq (by simp)
  refine ⟨fun j => ?_, ?_⟩
  · fin_cases j
    exacts [ne_top_of_le_ne_top ENNReal.ofReal_ne_top s0, ne_top_of_le_ne_top ENNReal.ofReal_ne_top s1,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top s2]
  have n : #C = ρ.T' - h := by omega
  have b1 := pow_le_pow_left₀ l0 B1 2
  have b2 := pow_le_pow_left₀ (l0.trans B1) B2 2
  have t0 : (0 : ℝ) ≤ tilt ρ := (tilt ρ).cast_nonneg
  have scaled {x y : ℝ} (le : x ≤ y) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le t0) (ρ.T' - h).cast_nonneg
  have u := Qty.unit_mem
  have v := Qty.Honest.units_near (ρ.level / 1000)
  have w := Qty.Honest.units_near 3.5
  rw [Fin.sum_univ_three]
  refine (add_le_add_three p0 p1 p2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), n]
  refine ENNReal.ofReal_le_ofReal (le_trans (add_le_add_three ?_ ?_ ?_) (by push_cast at k; exact k))
  · refine mul_le_mul_of_nonneg_left (exps_le ?_ x1 m0) low0
    have q1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 (show 0 ≤ (tilt ρ : ℝ) ^ 2 - tilt ρ by nlinarith)) h.cast_nonneg
    have q2 := mul_le_mul_of_nonneg_left (show ρ.level / 1000 - 1 / 10 ^ 11 ≤ ρ.start * unit by rw [Row.start]; linarith) t0
    simp only [proposal, Matrix.cons_val_zero, Proposal.edge, lowExp, if_pos, Nat.abs_cast]
    push_cast
    linarith [scaled b1, scaled B2]
  · rw [mul_assoc, mul_left_comm (exp _), ← exp_add]
    refine mul_le_mul_of_nonneg_left (exps_le ?_ x2 m0) (by positivity)
    have q1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2 (show 0 ≤ (tilt ρ : ℝ) ^ 2 + tilt ρ by positivity)) h.cast_nonneg
    have q2 := mul_le_mul_of_nonneg_left (show (ρ.start + Row.window - 1) * unit ≤ ρ.level / 1000 + 3.5 by
      rw [Row.start, Row.window]; linarith) t0
    have q3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left Qty.log_two_mem.1 ρ.chain.cast_nonneg) t0
    simp only [proposal, Matrix.cons_val_one, Matrix.cons_val_zero, Proposal.edge, highExp, abs_neg, Nat.abs_cast]
    push_cast
    linarith [scaled b2, scaled B2]
  · simp [proposal]

end Glaze.Game.Heavy
