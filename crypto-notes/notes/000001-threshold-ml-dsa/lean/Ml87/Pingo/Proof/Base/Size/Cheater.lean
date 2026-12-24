import Ml87.Pingo.Proof.Base.Scores.Cheaters
import Ml87.Pingo.Proof.Base.Size.Honest
-- A copy of `Pingo.Bound.Proof.Size.Cheater`, cut to what is used here.
/-! # The masses of a cheater's extreme score -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Bound.Size
open MeasureTheory Real Set Polynomial Common Glaze Pingo.Coin JointTest JointTest.Proof
open Pingo.Scores Pingo.Scores.Proof Pingo.Relation
open scoped ENNReal

lemma fine_checked : ∀ l < 16, let r : ℚ := fine l / 2 ^ 20
    2 ≤ r ∧ 0 ≤ Scores.Proof.level l ∧
      Scores.Proof.poly r 128 + odds 128 ≤ Scores.Proof.level l * odds 128 * 1.253314 * expLo (r ^ 2 / 2) := by
  decide +kernel

lemma reach_le_fine {l : ℕ} (h : l < 16) : reach 257 l ≤ fine l / 2 ^ 20 := by
  obtain ⟨a, c, d⟩ := fine_checked l h
  have := edge_le (n := 257) (by norm_num) (Rat.cast_nonneg.2 (zero_le_two.trans a)) ((tail_le a c d).trans_eq (level_cast l))
  push_cast at this
  exact this

lemma fine_range : ∀ l < 16, 16290660 ≤ fine l ∧ fine l ≤ fine 15 := by decide

/-- The bound on one cell. -/
def cellAt (E X R c : ℕ) : ℕ := 6376846072 * c * 2 * R * 2 ^ 96 *
  ((E ^ 2 - X ^ 2) ^ 2 * ((E ^ 2 - X ^ 2) ^ 2 * 672 + 112 * (254 * R) ^ 2 * X ^ 2 + 96 * (127 * R ^ 2) ^ 2 -
    224 * (127 * R ^ 2) * (E ^ 2 - X ^ 2)) + 7 * (254 * R) ^ 4 * (X ^ 2) ^ 2) * (E ^ 2 - X ^ 2) ^ 123 / (10 ^ 9 * 672 * E ^ 255) + 1

lemma cells_eq {α : Type} (E X S R c : ℕ) (next : (ℕ → ℕ) → α) : cells E X S R c next = next fun j => cellAt E (X + j * S) R c := by
  have less (a v D : ℕ) : a + D - (v + 1) * D = a - v * D := by rw [add_one_mul, Nat.add_sub_add_right]
  have cut (p B j q : ℕ) : ((p * 1048576 + 1) * B + j % 1048576 - B) / (1048576 * q) = p * B / q := by
    rw [add_one_mul, add_right_comm, Nat.add_sub_cancel, ← Nat.div_div_eq_div_mul, mul_right_comm, add_comm,
      Nat.add_mul_div_right _ _ (by norm_num), Nat.div_eq_of_lt (Nat.mod_lt _ (by norm_num)), zero_add]
  have share (p A c D g : ℕ) (hD : g ^ 2 ∣ D) (hE : g ∣ E) :
      p * (A * (D / g ^ 2) ^ 123) / (c * E ^ 9 * (E / g) ^ 246) = p * A * D ^ 123 / (c * E ^ 255) := by
    obtain ⟨e, rfl⟩ := hE
    obtain ⟨d, rfl⟩ := hD
    rcases g.eq_zero_or_pos with rfl | h
    · simp
    rw [Nat.mul_div_cancel_left _ (pow_pos h 2), Nat.mul_div_cancel_left _ h, ← Nat.mul_div_mul_left _ _ (pow_pos h 246)]
    congr 1 <;> ring
  simp only [cells, force_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, Nat.pow_eq, less]
  refine congrArg next (funext fun j => congrArg Nat.succ ((cut ..).trans (share _ _ _ _ _ ?_ (Nat.gcd_dvd_left ..))))
  exact Nat.dvd_sub (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left ..) 2) (pow_dvd_pow_of_dvd ((Nat.gcd_dvd_right ..).trans
    (dvd_add (Nat.gcd_dvd_left ..) ((Nat.gcd_dvd_right ..).mul_left j))) 2)

lemma cell_le {E X R : ℕ} (c : ℕ) (E0 : 0 < E) (hX : 3 * X ≤ 2 * E) (hR : 464 * R ≤ E) :
    2 ^ 128 * (.ofReal (c / 2 ^ 32) * projLaw 256 1 (Icc ((X : ℝ) / E - R / E) (X / E + R / E))) ≤ cellAt E X R c := by
  have e0 : (0 : ℝ) < E := by positivity
  have x1 : 3 * (X : ℝ) ≤ 2 * E := by exact_mod_cast hX
  have r1 : 464 * (R : ℝ) ≤ E := by exact_mod_cast hR
  have x0 : (0 : ℝ) ≤ X := X.cast_nonneg
  have r0 : (0 : ℝ) ≤ R := R.cast_nonneg
  obtain ⟨D, hD⟩ : ∃ D : ℕ, E ^ 2 - X ^ 2 = D := ⟨_, rfl⟩
  have d : (D : ℝ) = E ^ 2 - X ^ 2 := by
    rw [← hD, Nat.cast_sub (Nat.pow_le_pow_left (by omega) 2)]; push_cast; rfl
  have d1 : 5 / 9 * (E : ℝ) ^ 2 ≤ D := by nlinarith
  have d0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) d1
  have e1 : 1 - ((X : ℝ) / E) ^ 2 = D / E ^ 2 := by rw [d]; field_simp
  have u : 254 * ((X : ℝ) / E) / (D / E ^ 2) * (R / E) = 254 * R * X / D := by field_simp
  have v : 127 / ((D : ℝ) / E ^ 2) * (R / E) ^ 2 = 127 * R ^ 2 / D := by field_simp
  have hu : (254 * (R : ℝ) * X / D) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one d0).2 (by nlinarith [mul_le_mul r1 x1 (by positivity) e0.le]))
  have p := proj_cell (x := X / E) (r := R / E) (by positivity) (by rw [e1]; positivity) (by rw [e1, u]; exact hu)
  rw [e1, u, v] at p
  refine (mul_le_mul_right (mul_le_mul_right p _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast, cellAt, hD]
  refine ENNReal.ofReal_le_ofReal (le_div_succ (by positivity) ?_)
  have k := sub_le_cast (D ^ 2 * 672 + 112 * (254 * R) ^ 2 * X ^ 2 + 96 * (127 * R ^ 2) ^ 2) (224 * (127 * R ^ 2) * D)
  generalize D ^ 2 * 672 + 112 * (254 * R) ^ 2 * X ^ 2 + 96 * (127 * R ^ 2) ^ 2 - 224 * (127 * R ^ 2) * D = N at k
  have f : ((D : ℝ) / E ^ 2) ^ 127 = D ^ 4 * D ^ 123 / E ^ 254 := by rw [div_pow, ← pow_mul, ← pow_add]
  have g : (E : ℝ) ^ 255 = E * E ^ 254 := by rw [← pow_succ']
  have t0 : (0 : ℝ) ≤ D ^ 123 := by positivity
  have q0 : (0 : ℝ) < E ^ 254 := by positivity
  push_cast at k ⊢
  rw [f, g]
  generalize (D : ℝ) ^ 123 = T at t0
  generalize (E : ℝ) ^ 254 = Q at q0
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left k (sq_nonneg _)) _) (by positivity)) t0)
  field_simp
  ring

/-- The centre and the half width of cell `j`, times `E`. -/
def centre (A : ℕ) : ℕ → ℕ | 0 => (2 ^ 20 - A) * 2 ^ 23 | i + 1 => (3 * 2 ^ 19 - A) * 2 ^ 24 + i * 2 ^ 44
def width (A : ℕ) : ℕ → ℕ | 0 => (2 ^ 20 - A) * 2 ^ 23 | _ + 1 => 2 ^ 43

lemma ends_cast {A : ℕ} (h : A < 2 ^ 20) (j : ℕ) : (centre A j : ℝ) - width A j ≤ max 0 (((j : ℝ) - A / 2 ^ 20) * 2 ^ 44) ∧
    (centre A j : ℝ) + width A j = (j + 1 - A / 2 ^ 20) * 2 ^ 44 ∧ width A j ≤ 2 ^ 43 := by
  cases j with
  | zero =>
    refine ⟨by simp [centre, width], ?_, by simp only [width]; omega⟩
    simp only [centre, width]; rw [Nat.cast_mul, Nat.cast_sub h.le]; push_cast; ring
  | succ i =>
    refine ⟨le_max_of_le_right (le_of_eq ?_), ?_, le_rfl⟩ <;> simp only [centre, width] <;>
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)] <;> push_cast <;> ring

lemma chance_eq (l : ℕ) : chance l - chance (l + 1) = (start l - start (l + 1) : ℕ) / 2 ^ 32 := by
  rw [Nat.cast_sub (start_anti l.le_succ), chance, chance, ← sub_div, ranks]; norm_num

/-- A mean over the shell and the cosine. -/
lemma mean_free {f : ℕ × ℝ → ℤ} (hf : Measurable f) (g : ℤ → ℝ≥0∞) : mean (mix free fun y => pure (f y)) g =
    ∑ l ∈ Finset.range 16, .ofReal ((start l - start (l + 1) : ℕ) / 2 ^ 32) * ∫⁻ ω, g (f (l, ω)) ∂projLaw 256 1 := by
  have := projLaw_prob 256 1
  rw [mean_mix _ (measurable_pure hf)]
  simp only [mean_pure']
  rw [free, lintegral_prod (fun y => g (f y)) ((Measurable.of_discrete (f := g)).comp hf).aemeasurable, lintegral_countable', tsum_eq_sum]
  · exact Finset.sum_congr rfl fun l _ => by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), map_shell, chance_eq, mul_comm]
  · intro l hl
    have : 16 ≤ l := by simpa using hl
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), map_shell, chance_of_le this, chance_of_le (by omega)]
    simp

/-- The distribution `p` lies under the scores `⌊A/2²⁰ + b_l ω₊⌋`. -/
def Under (p : PMF ℤ) (b : ℕ) (A : ℤ) : Prop := ∀ g : ℤ → ℝ≥0∞, Monotone g → mean p g ≤ ∑ l ∈ Finset.range 16,
  .ofReal ((start l - start (l + 1) : ℕ) / 2 ^ 32) *
    ∫⁻ ω, g ⌊(A : ℝ) / 2 ^ 20 + (1025 * b * fine l : ℕ) / 2 ^ 44 * max ω 0⌋ ∂projLaw 256 1

lemma score_le (r : Row) {l : ℕ} (hl : l < 16) {w : ℝ} (w0 : 0 ≤ w) {c A : ℝ}
    (h : c / delta + 1 + 0.0236 * (r.Bt / 2 ^ 14) + 1 / 10 ^ 5 / delta ≤ A) :
    (c + mu r + stretch * dev r * reach 257 l * w) / delta ≤ A + (1025 * r.Bt * fine l : ℕ) / 2 ^ 44 * w := by
  have d := Scores.Proof.delta_pos
  have e : (c + mu r + stretch * dev r * reach 257 l * w) / delta =
      c / delta + 1 + 0.0236 * (r.Bt / 2 ^ 14) + 1 / 10 ^ 5 / delta + 1025 * r.Bt / 2 ^ 24 * w * reach 257 l := by
    rw [mu, dev, varpi, stretch]; field_simp; ring
  have := mul_le_mul_of_nonneg_left (reach_le_fine hl) (show 0 ≤ 1025 * (r.Bt : ℝ) / 2 ^ 24 * w by positivity)
  rw [e]; push_cast; linarith

lemma offsets (b : ℕ) : 1 + 0.0236 * ((b : ℝ) / 2 ^ 14) + 1 / 10 ^ 5 / delta ≤
    (2 ^ 20 + (236 * b * 2 ^ 6 / 10 ^ 4 + 1 : ℕ) + 3873) / 2 ^ 20 := by
  have a := le_div_succ (x := 0.0236 * (b : ℝ) * 2 ^ 6) (n := 236 * b * 2 ^ 6) (d := 10 ^ 4) (by norm_num) (by push_cast; linarith)
  have c : 1 / 10 ^ 5 / delta ≤ 3873 / 2 ^ 20 := by rw [div_le_iff₀ Scores.Proof.delta_pos]; linarith [delta_mem.1]
  linarith

lemma under_top (r : Row) : Under (topLaw r) r.Bt (offPlus r.Bt) := fun g hg => by
  refine (mean_free (measurable_high r) g).trans_le (Finset.sum_le_sum fun l hl => mul_le_mul_right (lintegral_mono fun ω =>
    hg (Int.floor_mono (score_le r (Finset.mem_range.1 hl) (le_max_right _ _) ?_))) _)
  have a : ((r.Bt ^ 2 * 6931471803 / (10 ^ 10 * 2 ^ 17) : ℕ) : ℝ) ≤ (r.Bt ^ 2 * 6931471803 : ℕ) / (10 ^ 10 * 2 ^ 17 : ℕ) :=
    Nat.cast_div_le
  have := mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (r.Bt : ℝ))
  have o := offsets r.Bt
  rw [neg_div, neg_div, half_sq (B := dev r) (b := r.Bt) rfl, offPlus, Int.cast_sub, Int.cast_natCast, Int.cast_add, Int.cast_add, Int.cast_natCast]
  generalize ((236 * r.Bt * 2 ^ 6 / 10 ^ 4 + 1 : ℕ) : ℝ) = u at o
  generalize ((r.Bt ^ 2 * 6931471803 / (10 ^ 10 * 2 ^ 17) : ℕ) : ℝ) = v at a
  push_cast at a ⊢
  linarith

lemma under_bottom (r : Row) {A : ℤ} (h : offMinus r.Bt ≤ A) : Under ((bottomLaw r).map Neg.neg) r.Bt A := fun g hg => by
  rw [mean_map]
  refine (mean_free (measurable_low' r) _).trans_le (Finset.sum_le_sum fun l hl => mul_le_mul_right ?_ _)
  conv_rhs => rw [← projLaw_neg, lintegral_map (by
    exact (Measurable.of_discrete (f := g)).comp (Measurable.floor (by fun_prop))) (by fun_prop)]
  refine lintegral_mono fun ω => hg ((neg_neg _).trans_le (Int.floor_mono (score_le r (Finset.mem_range.1 hl) (le_max_right _ _) ?_)))
  have a := le_div_succ (x := (r.Bt : ℝ) ^ 2 * log 2 / 2 ^ 17) (n := r.Bt ^ 2 * 6931471808) (d := 10 ^ 10 * 2 ^ 17) (by norm_num) (by
    push_cast; linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (sq_nonneg (r.Bt : ℝ))])
  have o := offsets r.Bt
  have h' := (Int.cast_le (R := ℝ)).2 h
  rw [offMinus, Int.cast_add, Int.cast_natCast, Int.cast_add, Int.cast_add, Int.cast_natCast] at h'
  rw [half_sq (B := dev r) (b := r.Bt) rfl]
  generalize ((236 * r.Bt * 2 ^ 6 / 10 ^ 4 + 1 : ℕ) : ℝ) = u at o h'
  generalize ((r.Bt ^ 2 * 6931471808 / (10 ^ 10 * 2 ^ 17) + 1 : ℕ) : ℝ) = v at a h'
  push_cast at h'
  linarith

lemma sum_chance : ∑ l ∈ Finset.range 16, ENNReal.ofReal ((start l - start (l + 1) : ℕ) / 2 ^ 32) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  simp only [← chance_eq, Finset.sum_range_sub', chance_zero, chance_of_le le_rfl, sub_zero, ENNReal.ofReal_one]

end Pingo.Bound.Size
