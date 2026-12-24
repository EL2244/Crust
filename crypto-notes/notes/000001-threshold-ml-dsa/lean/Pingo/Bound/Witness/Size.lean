import Pingo.Bound.MainSize
import Pingo.Bound.Witness.Figures

/-! # Pingo: the sizes read the window, the chain of the coin, the deviation and the cut

Each control uses the term with no cheater. None shows that the bounds read the cheaters or the number 7.3. -/
noncomputable section
namespace Pingo.Bound.Witness
open Real Common Pingo.Coin Pingo.Scores Pingo.Relation Pingo.Bound.Size
open Glaze.Terms (bits)
open scoped ENNReal

/-- The row 5 of 9 on the affine plane. -/
def wide : Row := ⟨.family, 5, 9, 2, 3, 110000, 21750, 1127, 184, 14, 681959, 680, 2896, 5632,
  21633255463749630618, 17933775303031783204, 50⟩

/-- Control: if the window of this row begins at zero, `Z - 1` is at least `2⁻¹¹`. So the bound on the lack reads the window. -/
theorem windowNeeded : wide ∈ rows ∧ 1 + bits 11 ≤ rowZ {wide with v0 := 0} := by
  have mem : wide ∈ rows := by decide
  refine ⟨mem, ?_⟩
  set r : Row := {wide with v0 := 0} with hr
  have w := Relation.allTuned wide mem
  have fin : worst r lackMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ =>
    (Scores.Proof.lackMean_ne_top (r := r) ⟨w.1, w.2, w.3, w.4, w.5⟩ _ _).lt_top).ne
  have d := Scores.Proof.delta_mem
  have pt (n : ℤ) : ex n ≤ gate 0 n + rise (delta / 2) n := by
    rcases le_total 0 n with c | c
    · have a : 1 ≤ exp (delta * n) := one_le_exp (mul_nonneg (by linarith) (by exact_mod_cast c))
      have b : 1 ≤ exp (delta / 2 * n) := one_le_exp (mul_nonneg (by linarith) (by exact_mod_cast c))
      rw [gate, rise, sub_zero, ← ENNReal.ofReal_add (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast c
      exact le_add_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith)))
  have a : 1 ≤ mean (sumOf (pi1 (dev r)) 3) (gate 0) + mean (sumOf (pi1 (dev r)) 3) (rise (delta / 2)) := by
    rw [← mean_add, ← Scores.Proof.mean_exp_total (Fin 3) (dev r), honestTotal, indep_sum]
    exact mean_mono _ fun n _ => pt n
  have b : mean (sumOf (pi1 (dev r)) 3) (rise (delta / 2)) ≤ .ofReal (1 - 1 / 2 ^ 11) := by
    have t : 0 ≤ delta / 2 := by linarith
    rw [mean_rise]
    refine (pow_le_pow_left' ((plus_le (b := 681959) rfl (rise_mono t)).trans (rounded_rise t _ _)) 3).trans ?_
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
    refine ENNReal.ofReal_le_ofReal ((exp_le_exp.2 ?_).trans ((exp_neg_le (v := 0.0006) (by norm_num)).trans (by norm_num)))
    rw [show meanPlus 681959 = -2517393820 by decide +kernel, var]
    push_cast
    nlinarith
  have c : mean (sumOf (pi1 (dev r)) 3) (gate 0) ≤ worst r lackMean := by
    refine le_trans ?_ (Finset.le_sup (f := fun k => lackMean (Fin k) r (honestTotal (Fin (r.active - k)) (dev r)))
      (Finset.mem_range.2 (Nat.succ_pos _)))
    refine le_add_right (le_of_eq ?_)
    have z : sumOf (topLaw r) 0 = pure 0 := ext_mean fun g => by simp [sumOf, each]
    rw [tops, indep_sum, honestTotal, indep_sum, z, mean_pure', plus_eq]
    simp only [zero_add]
    rfl
  have e := ENNReal.toReal_mono (by finiteness) (a.trans (add_le_add c b))
  rw [ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at e
  rw [rowZ, Glaze.Proof.bits_lit]
  linarith

lemma no_cheater (p : PMF ℤ) : sumOf p 0 = pure 0 := ext_mean fun g => by simp [sumOf, each]

lemma minus_ge (r : Row) (h : ℕ) (b : ℤ) (hv : 256 * (r.nE + 1 : ℤ) ≤ r.v1 - b) :
    ENNReal.ofReal (2⁻¹ ^ r.nE) ≤ r.deltaMinus (honestTotal (Fin h) (dev r)) b + ENNReal.ofReal (2⁻¹ ^ (r.nE + 1)) := by
  have pt (n : ℤ) : ENNReal.ofReal (2⁻¹ ^ r.nE) ≤ ENNReal.ofReal (2⁻¹ ^ r.nE - rho ^ (r.v1 - b - n : ℤ)) +
      ENNReal.ofReal (2⁻¹ ^ (r.nE + 1)) * ex n := by
    have a : rho ^ (r.v1 - b - n : ℤ) ≤ 2⁻¹ ^ (r.nE + 1) * exp (delta * n) := by
      rw [rho_zpow, Size.half_pow, ← exp_add, exp_le_exp]
      have : (256 * (r.nE + 1) : ℝ) ≤ r.v1 - b := by exact_mod_cast hv
      push_cast; nlinarith [Scores.Proof.delta_pos]
    rw [ex, ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_add_le
  have := mean_mono (honestTotal (Fin h) (dev r)) fun n _ => pt n
  rwa [mean_const, mean_add, mean_mul, show mean _ ex = 1 from Scores.Proof.mean_exp_total (Fin h) (dev r), mul_one] at this

lemma z_ge (r : Row) (w : Tuned r) (hv : 256 * (r.nE + 1 : ℤ) ≤ r.v1) : 1 + 2⁻¹ ^ (r.nE + 1) ≤ rowZ r := by
  have fin : worst r lackMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ =>
    (Scores.Proof.lackMean_ne_top (r := r) w _ _).lt_top).ne
  have a := minus_ge r (r.active - 0) 0 (by simpa using hv)
  have c : r.deltaMinus (honestTotal (Fin (r.active - 0)) (dev r)) 0 ≤ worst r lackMean := by
    refine le_trans ?_ (Finset.le_sup (f := fun k => lackMean (Fin k) r (honestTotal (Fin (r.active - k)) (dev r)))
      (Finset.mem_range.2 (Nat.succ_pos _)))
    refine le_add_left (le_of_eq ?_)
    rw [bottoms, indep_sum, no_cheater, mean_pure']
  have e := ENNReal.toReal_mono (by finiteness) (a.trans (add_le_add_left c _))
  rw [ENNReal.toReal_add fin (by simp), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at e
  have q : (0 : ℝ) ≤ (worst r lackMean).toReal := ENNReal.toReal_nonneg
  rw [rowZ, pow_succ] at *
  nlinarith

/-- Controls, on each row. With a chain of eight bits for the coin, `Z - 1` is at least `2⁻⁹`. If the window ends at `256 (n_E + 1)`,
`Z - 1` is at least `2^{-(n_E + 1)}`. So the bound reads `n_E` and `v₁`. -/
theorem chainNeeded : ∀ ρ ∈ rows, 1 + 2⁻¹ ^ 9 ≤ rowZ {ρ with nE := 8} ∧
    1 + 2⁻¹ ^ (ρ.nE + 1) ≤ rowZ {ρ with v1 := 256 * (ρ.nE + 1)} := fun ρ h =>
  have w := Relation.allTuned ρ h
  ⟨z_ge {ρ with nE := 8} ⟨w.1, w.2, w.3, w.4, w.5⟩ (by exact_mod_cast (show ∀ ρ ∈ rows, 256 * (8 + 1) ≤ ρ.v1 by decide) ρ h),
    z_ge {ρ with v1 := 256 * (ρ.nE + 1)} ⟨w.1, w.2, w.3, w.4, w.5⟩ (by simp)⟩

/-- On the row 5 of 9 on the affine plane, a score beyond `30 B` from its mean has a positive chance. Control: with no cut on the
score, `δ⁻` at a least total of `-1000` passes `2⁻⁵⁷⁰`. -/
theorem cutNeeded : 0 < mean (pi1 (dev wide)) (fun n => ind (30 * dev wide < |(n : ℝ) * delta + dev wide ^ 2 / 2|)) ∧
    .ofReal (bits 570) < wide.deltaMinus (honestTotal (Fin 1) (dev wide)) (-1000) := by
  have d := Scores.Proof.delta_pos
  have B : 0 < dev wide := by
    have : (0 : ℝ) < wide.Bt := by norm_num [wide]
    unfold dev varpi; positivity
  constructor
  · rw [pi1, JointTest.Proof.mean_mix _ Scores.Proof.measurable_scoreLaw]
    have le (θ : ℝ) : (Set.Ioi (30 * dev wide + 2 * delta)).indicator 1 θ ≤
        mean (scoreLaw θ) (fun n => ind (30 * dev wide < |(n : ℝ) * delta + dev wide ^ 2 / 2|)) := by
      by_cases h : θ ∈ Set.Ioi (30 * dev wide + 2 * delta)
      · rw [Set.indicator_of_mem h, Pi.one_apply, ← mean_const (scoreLaw θ) 1]
        refine mean_mono _ fun n hn => (ind_pos ?_).ge
        have := (abs_lt.1 ((Scores.Proof.rounding θ).2.1 n hn)).1
        have h' : 30 * dev wide + 2 * delta < θ := h
        exact lt_of_lt_of_le (by nlinarith [sq_nonneg (dev wide)]) (le_abs_self _)
      · rw [Set.indicator_of_notMem h]; exact zero_le
    refine lt_of_lt_of_le ?_ (MeasureTheory.lintegral_mono le)
    rw [MeasureTheory.lintegral_indicator_one measurableSet_Ioi, pos_iff_ne_zero]
    intro z
    simpa using ProbabilityTheory.gaussianReal_absolutelyContinuous' (-dev wide ^ 2 / 2) (v := (dev wide ^ 2).toNNReal)
      (by simpa using B.ne') z
  · by_contra H
    have a := (minus_ge wide 1 (-1000) (by decide)).trans (add_le_add_left (not_lt.1 H) _)
    have p := Glaze.Proof.bits_pos 570
    rw [← ENNReal.ofReal_add p.le (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), show wide.nE = 14 from rfl] at a
    have c := a.trans (add_le_add_left (Proof.bits_floor (x := 570) 16 (by norm_num)) _)
    norm_num at c

/-- Control: at 36 times the deviation of the row 5 of 9 on the affine plane, far outside the ranges of proofs/pingo.md, the tail is at least one half. So the bound reads `B`. -/
theorem deviationMatters : 1 / 2 ≤ Scores.rowTail {wide with Bt := 36 * wide.Bt} := by
  set r : Row := {wide with Bt := 36 * wide.Bt} with hr
  have d := Scores.Proof.delta_mem
  have t : 0 ≤ delta / 2 := by linarith
  have fin : worst r tailMean ≠ ⊤ := ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun _ _ => ENNReal.add_lt_top.2
    ⟨(mean_ne_top _ fun _ => mean_ind_le_one _ _).lt_top, (mean_ne_top _ fun _ => mean_ind_le_one _ _).lt_top⟩).ne
  have pt (n : ℤ) : 1 ≤ ind ((n + 0 : ℤ) * delta < -7.3) + .ofReal (exp 3.65) * rise (delta / 2) n := by
    by_cases h : (n + 0 : ℤ) * delta < -7.3
    · rw [ind_pos h]; exact le_self_add
    · rw [rise, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      exact le_add_left (ENNReal.one_le_ofReal.2 (one_le_exp (by push_cast at h; linarith [not_lt.1 h])))
  have b : ENNReal.ofReal (exp 3.65) * mean (sumOf (pi1 (dev r)) 3) (rise (delta / 2)) ≤ 2⁻¹ ^ 1 := by
    rw [mean_rise]
    refine (mul_le_mul_right (pow_le_pow_left' ((plus_le (b := 24550524) rfl (rise_mono t)).trans (rounded_rise t _ _)) 3) _).trans ?_
    rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine ofReal_exp_le ?_
    rw [show meanPlus 24550524 = -3263900296681 by decide +kernel, var]
    push_cast
    nlinarith
  have a : 1 ≤ mean (sumOf (pi1 (dev r)) 3) (fun n => ind ((n + 0 : ℤ) * delta < -7.3)) + 2⁻¹ ^ 1 := by
    have := mean_mono (sumOf (pi1 (dev r)) 3) fun n _ => pt n
    rw [mean_const, mean_add, mean_mul] at this
    exact this.trans (add_le_add_right b _)
  have c : mean (sumOf (pi1 (dev r)) 3) (fun n => ind ((n + 0 : ℤ) * delta < -7.3)) ≤ worst r tailMean := by
    refine le_trans ?_ (Finset.le_sup (f := fun k => tailMean (Fin k) r (honestTotal (Fin (r.active - k)) (dev r)))
      (Finset.mem_range.2 (Nat.succ_pos _)))
    refine le_add_left (le_of_eq ?_)
    rw [bottoms, indep_sum, no_cheater, mean_pure', honestTotal, indep_sum]
    rfl
  have e := ENNReal.toReal_mono (by finiteness) (a.trans (add_le_add_left c _))
  rw [ENNReal.toReal_add fin (by simp), ENNReal.toReal_one, pow_one, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at e
  rw [Scores.rowTail]
  linarith

/-- On each row, the terms at the caps with the `Z` of the row meet the premises of `OwnLack`. -/
theorem ownMet : ∀ x ∈ lines, let t := capTerms x.1 (2 ^ 72 * (rowZ x.1 - 1)) 1 (2 ^ 180) x.2.order 26900 (bits 192)
    t.Z = rowZ x.1 ∧ t.OnRow x.1 ∧ t.OnLine x := by
  intro x hx t
  have z : t.Z = rowZ x.1 := by simp only [t, capTerms]; ring
  have r : t.OnRow x.1 := cap_onRow (line_row hx) (by linarith [(rowLack x hx).1]) le_rfl _ _ _
  exact ⟨z, r, ownLack x hx t r (z ▸ le_add_of_nonneg_right (Glaze.Proof.bits_pos _).le) rfl rfl⟩

end Pingo.Bound.Witness
