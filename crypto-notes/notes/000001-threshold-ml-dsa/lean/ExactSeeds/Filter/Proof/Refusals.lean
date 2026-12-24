import ExactSeeds.Filter.Proof.Base
import ExactSeeds.Filter.Proof.Rates
import ExactSeeds.Filter.Proof.Typical
/-! # The chances of the two refusals, with and with no shift -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset Common ExactSeeds.Proof
open Online (Setting)
open scoped BigOperators ENNReal
attribute [local irreducible] tops leakW leakY
theorem scaled_le {P X N u δ : ℝ} (P0 : 0 ≤ P) (X0 : 0 ≤ X) (N0 : 0 < N) (hδ : δ < 1) (h : 1 - δ ≤ u) :
    P * (X / N) ≤ P * u * (X / (N * (1 - δ))) := by
  have := sub_pos.2 hδ
  rw [mul_assoc, show u * (X / (N * (1 - δ))) = X / N * (u / (1 - δ)) by field_simp]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (div_nonneg X0 N0.le) ((one_le_div this).2 h)) P0
variable {S : Setting} {ρ : Row}
section Base
variable (F : Base S ρ)
include F

theorem kY_pos : 0 < kY ρ := by
  have : (ρ.r : ℝ) ≤ 196 := by exact_mod_cast F.radius
  exact pow_pos (by linarith) _
theorem stays_pos : 0 < stays S.σ ρ := lt_of_lt_of_le (by norm_num) F.stays
theorem kW_pos : 0 < kW S.σ ρ := (mul_pos_iff_of_pos_right (kY_pos F)).1 (stays_eq S.σ F.radius ▸ stays_pos F)
theorem kY_le_one : kY ρ ≤ 1 := by rw [kY, ← pow_five, ← part_out F.radius]; exact pr_le_one _ _
theorem low_lt : (16 * 523383 / q : ℝ) ^ 1536 ≤ 0.316 ∧ (1048183 / 1048576 : ℝ) ^ 1280 ≤ 0.619 := by
  have a : ((16 * 523383 / 8380417 : ℚ) ^ 1536 ≤ 0.316 ∧ (1048183 / 1048576 : ℚ) ^ 1280 ≤ 0.619) := by decide +kernel
  simp only [← Rat.cast_le (K := ℝ), Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_ofScientific] at a
  rwa [show (q : ℝ) = 8380417 by norm_num [q]]
theorem rates_lt : 0 ≤ aW S.σ ρ ∧ aW S.σ ρ < 1 ∧ 0 ≤ aY S.σ ρ ∧ aY S.σ ρ < 1 := by
  have s := F.stays
  have a : odds (fun d => Stays S.σ ρ d ∧ AllPass (leakW d.2 0)) ≤ 0.316 := by
    refine (pr_mono middleDraw (E' := fun d => AllPass (leakW d.2 0) ∧ True) fun _ _ h => ⟨h.2, trivial⟩).trans ?_
    refine (odds_both (fun w => AllPass (leakW w 0)) fun _ => True).trans_le ?_
    rw [pr_cells _ fun a => cell_pass a (zero_short 6), sixteen]
    exact (mul_le_of_le_one_right (by positivity) (pr_le_one _ _)).trans (low_lt F).1
  have b : odds (fun d => Stays S.σ ρ d ∧ S.σ.ClearY (leakY d.1 0)) ≤ 0.619 := by
    refine (pr_mono middleDraw (E' := fun d => True ∧ AllPass (leakY d.1 0)) fun _ _ h => ⟨trivial, clearY_pass h.2⟩).trans ?_
    refine (odds_both (fun _ => True) fun y => AllPass (leakY y 0)).trans_le ?_
    rw [part_pass (zero_short 5), pow_five]
    exact (mul_le_of_le_one_left (by positivity) (pr_le_one _ _)).trans (low_lt F).2
  rw [aW, aY, div_lt_one (stays_pos F)]
  refine and_assoc.1 ⟨?_, div_nonneg (pr_nonneg _ _) (stays_pos F).le, by linarith⟩
  split_ifs
  · exact ⟨div_nonneg (pr_nonneg _ _) (stays_pos F).le, (div_lt_one (stays_pos F)).2 (by linarith)⟩
  · exact ⟨pow_nonneg (by norm_num [q]) _, (low_lt F).1.trans_lt (by norm_num)⟩

variable {d : Vec 5 ℤ}
/-- A nonce on `Y'` passes with no overflow with a chance of at least `a_y (1 - X_y)`. -/
theorem nonce_passes (hd : ∀ i, |d i| ≤ 196) : kY ρ * aY S.σ ρ * (1 - (∑ i, x ρ.r (-d i) : ℤ) / (1048183 * (1 - S.σ.delta))) ≤
    pr (nonce 5) fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ S.σ.ClearY (leakY y d) := by
  have s := pr_split (nonce 5) (fun y => S.σ.ClearY (leakY y d)) fun y => ∃ i, HoleY ρ.r (y i)
  have h := (pr_mono (nonce 5) (E := fun y => S.σ.ClearY (leakY y d) ∧ ∃ i, HoleY ρ.r (y i)) fun _ _ h => ⟨clearY_pass h.1, h.2⟩).trans
    (part_hole F.radius hd)
  have c : kY ρ * aY S.σ ρ = pr (nonce 5) fun y => S.σ.ClearY (leakY y d) := by
    rw [aY, odds_nonce _ F.radius, stays_eq _ F.radius, mul_div_mul_left _ _ (kW_pos F).ne', mul_div_cancel₀ _ (kY_pos F).ne', pr_clearY _ hd]
  have X0 : (0 : ℝ) ≤ (∑ i, x ρ.r (-d i) : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => x_nonneg _ _)
  have d1 := rate_nonneg S.σ.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have d2 := mul_nonneg (rate_nonneg S.σ.kept (r := 631 / 1048183) (by norm_num) (by norm_num))
    (rate_nonneg S.σ.fresh (r := 631 / 1048183) (by norm_num) (by norm_num))
  rw [c, mul_sub, mul_one]
  refine le_trans (sub_le_iff_le_add'.2 (s.trans_le (add_le_add_left (h.trans ?_) _))) (pr_mono _ fun _ _ h => ⟨not_exists.1 h.2, h.1⟩)
  rw [pr_clearY _ hd, pow_five, mul_assoc _ (1 - _) (1 - _)]
  refine scaled_le (pow_nonneg (by norm_num) _) X0 (by norm_num) F.delta ?_
  rw [Slots.delta]; nlinarith

end Base
variable (F : Fit S ρ) (a : Tops) {e : Vec 6 ℤ} {d : Vec 5 ℤ}
include F
theorem cell_stays : pr (unif _) (fun w => tops w = a ∧ Kept S.σ.low ρ.r w) = kW S.σ ρ / 16 ^ 1536 := by
  rw [kW, pr_congr _ (E' := Kept S.σ.low ρ.r) fun _ _ => imp_iff_right F.both, pr_cells _ fun a => cell_kept S.σ.low a F.radius,
    cell_kept _ _ F.radius, mul_div_cancel_left₀ _ (by positivity)]
theorem cell_rate (he : ∀ k, |e k| ≤ 196) : pr (unif _) (fun w => tops w = a ∧ AllPass (leakW w e) ∧ ¬ S.σ.low.Over (near (leakW w 0))) =
    kW S.σ ρ / 16 ^ 1536 * aW S.σ ρ := by
  rw [aW, if_pos F.both, odds_low _ F.radius F.both, stays_eq _ F.radius, mul_div_mul_right _ _ (kY_pos F.base).ne', cell_clear _ _ he, ← sixteen,
    div_mul_div_comm, mul_comm (kW _ _), mul_div_mul_right _ _ (kW_pos F.base).ne', mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
/-- In one cell, a kept low part passes with a chance between `a_w (1 - X_w)` and `a_w`. -/
theorem kept_passes (he : ∀ k, |e k| ≤ 196) :
    let P := pr (unif _) fun w => (tops w = a ∧ Kept S.σ.low ρ.r w) ∧ AllPass (leakW w e)
    kW S.σ ρ / 16 ^ 1536 * aW S.σ ρ * (1 - (∑ k, x ρ.r (e k) : ℤ) / (523383 * (1 - S.σ.delta))) ≤ P ∧ P ≤ kW S.σ ρ / 16 ^ 1536 * aW S.σ ρ := by
  refine ⟨?_, (pr_mono _ fun _ _ h => ⟨h.1.1, h.2, h.1.2.2.2⟩).trans_eq (cell_rate F a he)⟩
  have s := pr_split (unif (Vec 6 Fq)) (fun w => tops w = a ∧ AllPass (leakW w e) ∧ ¬ S.σ.low.Over (near (leakW w 0))) fun w => ∃ k, HoleW ρ.r (w k)
  have h := (pr_mono (unif (Vec 6 Fq)) (E := fun w => (tops w = a ∧ AllPass (leakW w e) ∧ ¬ S.σ.low.Over (near (leakW w 0))) ∧ ∃ k, HoleW ρ.r (w k))
    fun _ _ h => ⟨h.1.1, h.1.2.1, h.2⟩).trans (cell_hole a F.radius he)
  have k := pr_mono (unif (Vec 6 Fq)) (E := fun w => (tops w = a ∧ AllPass (leakW w e) ∧ ¬ S.σ.low.Over (near (leakW w 0))) ∧ ¬ ∃ k, HoleW ρ.r (w k))
    (E' := fun w => (tops w = a ∧ Kept S.σ.low ρ.r w) ∧ AllPass (leakW w e)) fun w _ h =>
      ⟨⟨h.1.1, not_exists.1 h.2, fun k c => h.1.2.1 k (.inl ((leakW_fst w e k).trans c)), h.1.2.2⟩, h.1.2.1⟩
  have c := cell_clear S.σ.low a he
  have X0 : (0 : ℝ) ≤ (∑ k, x ρ.r (e k) : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => x_nonneg _ _)
  have d1 : S.σ.low.rate (631 / 523383) ≤ S.σ.delta := le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (rate_nonneg _ (by norm_num) (by norm_num))) (rate_nonneg _ (by norm_num) (by norm_num))
  have p : (0 : ℝ) ≤ (523383 / q) ^ 1536 := by positivity
  rw [← cell_rate F a he, mul_sub, mul_one]
  refine le_trans (sub_le_iff_le_add'.2 (s.trans_le (add_le_add_left (h.trans ?_) _))) k
  rw [c]
  exact scaled_le p X0 (by norm_num) F.delta (sub_le_sub_left d1 _)
/-- The chance of a kept draw in the cell `a` that is refused on the low part. -/
def refW (S : Setting) (ρ : Row) (a : Tops) (e : Vec 6 ℤ) : ℝ := odds fun z => Stays S.σ ρ z ∧ (tops z.2 = a ∧ ¬ AllPass (leakW z.2 e)) ∧ True
/-- The same for a refusal on the nonce. -/
def refY (S : Setting) (ρ : Row) (a : Tops) (e : Vec 6 ℤ) (d : Vec 5 ℤ) : ℝ :=
  odds fun z => Stays S.σ ρ z ∧ (tops z.2 = a ∧ AllPass (leakW z.2 e)) ∧ ¬ S.σ.ClearY (leakY z.1 d)
theorem refW_eq : refW S ρ a e = (kW S.σ ρ / 16 ^ 1536 - pr (unif _) fun w => (tops w = a ∧ Kept S.σ.low ρ.r w) ∧ AllPass (leakW w e)) * kY ρ := by
  rw [refW, odds_stays S.σ (fun w => tops w = a ∧ ¬ AllPass (leakW w e)) fun _ => True, ← cell_stays F a,
    pr_split _ (fun w => tops w = a ∧ Kept S.σ.low ρ.r w) fun w => AllPass (leakW w e), add_sub_cancel_left]
  simp only [and_true, imp_iff_right F.both]
  rw [part_out F.radius, pow_five, kY]
  exact congrArg (· * _) (pr_congr _ fun _ _ => ⟨fun ⟨k, a, p⟩ => ⟨⟨a, k⟩, p⟩, fun ⟨⟨a, k⟩, p⟩ => ⟨k, a, p⟩⟩)
theorem refY_eq : refY S ρ a e d = (pr (unif _) fun w => (tops w = a ∧ Kept S.σ.low ρ.r w) ∧ AllPass (leakW w e)) *
    (kY ρ - pr (nonce 5) fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ S.σ.ClearY (leakY y d)) := by
  rw [refY, odds_stays S.σ (fun w => tops w = a ∧ AllPass (leakW w e)) fun y => ¬ S.σ.ClearY (leakY y d), kY, ← pow_five, ← part_out F.radius,
    pr_split _ (fun y : Vec 5 ℤ => ∀ i, ¬ HoleY ρ.r (y i)) fun y => S.σ.ClearY (leakY y d), add_sub_cancel_left]
  simp only [imp_iff_right F.both]
  exact congrArg (· * _) (pr_congr _ fun _ _ => ⟨fun ⟨k, a, p⟩ => ⟨⟨a, k⟩, p⟩, fun ⟨⟨a, k⟩, p⟩ => ⟨k, a, p⟩⟩)
theorem zero_passes : (pr (unif _) fun w => (tops w = a ∧ Kept S.σ.low ρ.r w) ∧ AllPass (leakW w 0)) = kW S.σ ρ / 16 ^ 1536 * aW S.σ ρ :=
  (pr_congr _ fun w _ => by rw [and_assoc, kept_pass F.radius]).trans (cell_rate F a (zero_short 6))
theorem refW_zero : refW S ρ a 0 = stays S.σ ρ / 16 ^ 1536 * (1 - aW S.σ ρ) := by
  rw [refW_eq F, zero_passes F, stays_eq _ F.radius]
  generalize (16 : ℝ) ^ 1536 = n
  ring
theorem refY_zero : refY S ρ a 0 0 = stays S.σ ρ / 16 ^ 1536 * (aW S.σ ρ * (1 - aY S.σ ρ)) := by
  have c : kY ρ * aY S.σ ρ = pr (nonce 5) fun y => S.σ.ClearY (leakY y 0) := by
    rw [aY, odds_nonce _ F.radius, stays_eq _ F.radius, mul_div_mul_left _ _ (kW_pos F.base).ne', mul_div_cancel₀ _ (kY_pos F.base).ne',
      pr_clearY _ (zero_short 5)]
  rw [refY_eq F, zero_passes F, out_clear _ F.radius, ← c, stays_eq _ F.radius]
  generalize (16 : ℝ) ^ 1536 = n
  ring
theorem refW_le (he : ∀ k, |e k| ≤ 196) :
    refW S ρ a e ≤ (1 + aW S.σ ρ * ((∑ k, x ρ.r (e k) : ℤ) / (523383 * (1 - S.σ.delta))) / (1 - aW S.σ ρ)) * refW S ρ a 0 := by
  have n := (sub_pos.2 (rates_lt F.base).2.1).ne'
  rw [refW_zero F, refW_eq F, stays_eq _ F.radius]
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left (kept_passes F a he).1 _) (kY_pos F.base).le).trans_eq ?_
  generalize (16 : ℝ) ^ 1536 = n
  generalize ((∑ k, x ρ.r (e k) : ℤ) / (523383 * (1 - S.σ.delta)) : ℝ) = X
  field_simp
  ring
theorem refY_le (he : ∀ k, |e k| ≤ 196) (hd : ∀ i, |d i| ≤ 196) :
    refY S ρ a e d ≤ (1 + aY S.σ ρ * ((∑ i, x ρ.r (-d i) : ℤ) / (1048183 * (1 - S.σ.delta))) / (1 - aY S.σ ρ)) * refY S ρ a 0 0 := by
  have n := (sub_pos.2 (rates_lt F.base).2.2.2).ne'
  have p : (pr (nonce 5) fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ S.σ.ClearY (leakY y d)) ≤ kY ρ := by
    rw [kY, ← pow_five, ← part_out F.radius]; exact pr_mono _ fun _ _ => And.left
  rw [refY_zero F, refY_eq F, stays_eq _ F.radius]
  refine (mul_le_mul (kept_passes F a he).2 (sub_le_sub_left (nonce_passes F.base hd) _) (sub_nonneg.2 p)
    ((pr_nonneg _ _).trans (kept_passes F a he).2)).trans_eq ?_
  generalize (16 : ℝ) ^ 1536 = n
  generalize ((∑ i, x ρ.r (-d i) : ℤ) / (1048183 * (1 - S.σ.delta)) : ℝ) = X
  field_simp
  ring
end ExactSeeds.Filter.Proof
