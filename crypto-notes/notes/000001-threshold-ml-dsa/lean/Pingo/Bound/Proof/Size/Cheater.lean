import Pingo.Bound.Proof.Size.Honest
import Pingo.Scores.Proof.Cheaters
/-! # The masses of a cheater's extreme score

In shell `l` the score lies under `⌊A/2²⁰ + b_l ω₊⌋` for rational numbers `A/2²⁰` and `b_l`, so each value belongs to a cell of cosines with
rational ends. -/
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

/-- The masses that shell `l` adds. -/
def shellPoly (b A l : ℕ) : ℕ[X] := poly (fun j => cellAt (1025 * b * fine l) (centre A j) (width A j) (start l - start (l + 1)))
  (2 * (1025 * b * fine l) / (3 * 2 ^ 44))

lemma shells_eq (b A n next) : ∀ x s, shells b A n next x s =
    next (x + (∑ l ∈ Finset.range n, shellPoly b A l).eval (2 ^ 132)) (s + (∑ l ∈ Finset.range n, shellPoly b A l).eval 1) := by
  induction n with
  | zero => intro x s; simp [shells]
  | succ n ih =>
    intro x s
    have : shells b A (n + 1) next x s = shells b A n next (x + (shellPoly b A n).eval (2 ^ 132)) (s + (shellPoly b A n).eval 1) := by
      change (force (1025 * b * fine n) fun E => force (start n - start (n + 1)) fun c =>
        cells E ((2 ^ 20 - A) * 2 ^ 23) 0 ((2 ^ 20 - A) * 2 ^ 23) c fun w₀ =>
        cells E ((3 * 2 ^ 19 - A) * 2 ^ 24) (2 ^ 44) (2 ^ 43) c fun w =>
          feed (fun j => Nat.rec (w₀ 0) (fun i _ => w i) j) 132 (2 * E / (3 * 2 ^ 44)) (shells b A n next) x s) = _
      have e : (fun j => cellAt (1025 * b * fine n) (centre A j) (width A j) (start n - start (n + 1))) = fun j => Nat.rec
          (cellAt (1025 * b * fine n) ((2 ^ 20 - A) * 2 ^ 23 + 0 * 0) ((2 ^ 20 - A) * 2 ^ 23) (start n - start (n + 1)))
          (fun i _ => cellAt (1025 * b * fine n) ((3 * 2 ^ 19 - A) * 2 ^ 24 + i * 2 ^ 44) (2 ^ 43) (start n - start (n + 1))) j :=
        funext fun j => by cases j <;> simp only [centre, width, Nat.rec_zero, Nat.rec_add_one, mul_zero, add_zero]
      simp only [force_eq, cells_eq, feed_eq, shellPoly, e]
    rw [this, ih, Finset.sum_range_succ, eval_add, eval_add]
    congr 1 <;> ring

lemma ends_cast {A : ℕ} (h : A < 2 ^ 20) (j : ℕ) : (centre A j : ℝ) - width A j ≤ max 0 (((j : ℝ) - A / 2 ^ 20) * 2 ^ 44) ∧
    (centre A j : ℝ) + width A j = (j + 1 - A / 2 ^ 20) * 2 ^ 44 ∧ width A j ≤ 2 ^ 43 := by
  cases j with
  | zero =>
    refine ⟨by simp [centre, width], ?_, by simp only [width]; omega⟩
    simp only [centre, width]; rw [Nat.cast_mul, Nat.cast_sub h.le]; push_cast; ring
  | succ i =>
    refine ⟨le_max_of_le_right (le_of_eq ?_), ?_, le_rfl⟩ <;> simp only [centre, width] <;>
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)] <;> push_cast <;> ring

/-- One shell: the negative cosines, the cells, and the cosines beyond them. -/
lemma shell_le {A E t : ℕ} (hA : A < 2 ^ 20) (E1 : 232 * 2 ^ 44 ≤ E) (ht : (A * 2 ^ 24 + E) / 2 ^ 44 ≤ t) (m : ℤ)
    {g : ℤ → ℝ≥0∞} (hg : Monotone g) : ∫⁻ ω, g (m + ⌊(A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * max ω 0⌋) ∂projLaw 256 1 ≤
      2⁻¹ * g m + ∑ j ∈ Finset.range (2 * E / (3 * 2 ^ 44)),
        projLaw 256 1 (Icc ((centre A j : ℝ) / E - width A j / E) (centre A j / E + width A j / E)) * g (m + j) +
      2⁻¹ ^ 98 * g (m + t) := by
  set n := 2 * E / (3 * 2 ^ 44) with hn
  have e1 : (232 : ℝ) * 2 ^ 44 ≤ E := by exact_mod_cast E1
  have e0 : (0 : ℝ) < E := lt_of_lt_of_le (by positivity) e1
  have a1 : (A : ℝ) / 2 ^ 20 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hA
  have a0 : (0 : ℝ) ≤ A / 2 ^ 20 := by positivity
  have n1 : 2 * (E : ℝ) / (3 * 2 ^ 44) ≤ n + 1 :=
    (le_div_succ (n := 2 * E) (d := 3 * 2 ^ 44) (by norm_num) (by push_cast; linarith)).trans_eq (Nat.cast_succ _)
  have pt (ω : ℝ) (h : |ω| ≤ 1) : g (m + ⌊(A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * max ω 0⌋) ≤ (Iio 0).indicator 1 ω * g m +
      ∑ j ∈ Finset.range n, (Icc ((centre A j : ℝ) / E - width A j / E) (centre A j / E + width A j / E)).indicator 1 ω * g (m + j) +
      (Ici 0.658).indicator 1 ω * g (m + t) := by
    rcases lt_or_ge ω 0 with c | c
    · rw [max_eq_right c.le, mul_zero, add_zero, Int.floor_eq_zero_iff.2 ⟨a0, a1⟩, add_zero, indicator_of_mem (mem_Iio.2 c),
        Pi.one_apply, one_mul, add_assoc]
      exact le_self_add
    rw [max_eq_left c]
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.2 (show 0 ≤ (A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * ω by positivity))
    have f1 := Int.floor_le ((A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * ω)
    have f2 := Int.lt_floor_add_one ((A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * ω)
    rw [hj] at f1 f2 ⊢
    push_cast at f1 f2
    rcases lt_or_ge j n with d | d
    · obtain ⟨l, r, -⟩ := ends_cast hA j
      refine le_add_right (le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 d))))
      rw [indicator_of_mem (mem_Icc.2 ⟨?_, ?_⟩), Pi.one_apply, one_mul]
      · rw [← sub_div, div_le_iff₀ e0]; exact l.trans (max_le (by positivity) (by linarith))
      · rw [← add_div, le_div_iff₀ e0]; linarith
    · have d' : (n : ℝ) ≤ j := by exact_mod_cast d
      have : j ≤ t := le_trans ((Nat.le_div_iff_mul_le (by norm_num)).2 (by
        have := mul_le_mul_of_nonneg_left (abs_le.1 h).2 e0.le
        exact_mod_cast show (j : ℝ) * 2 ^ 44 ≤ A * 2 ^ 24 + E by linarith)) ht
      rw [indicator_of_mem (mem_Ici.2 (le_of_mul_le_mul_left (by linarith) e0)), Pi.one_apply, one_mul]
      exact le_add_left (hg (by omega))
  refine (lintegral_mono_ae ((projLaw_ae_bound 256 1 zero_le_one).mono pt)).trans ?_
  have mi {s : Set ℝ} (h : MeasurableSet s) : Measurable fun ω => s.indicator (1 : ℝ → ℝ≥0∞) ω := measurable_one.indicator h
  rw [lintegral_add_right _ ((mi measurableSet_Ici).mul_const _), lintegral_add_left ((mi measurableSet_Iio).mul_const _),
    lintegral_finset_sum _ fun j _ => (mi measurableSet_Icc).mul_const _]
  simp only [lintegral_mul_const _ (mi measurableSet_Icc), lintegral_mul_const _ (mi measurableSet_Ici),
    lintegral_mul_const _ (mi measurableSet_Iio), lintegral_indicator_one measurableSet_Icc,
    lintegral_indicator_one measurableSet_Ici, lintegral_indicator_one measurableSet_Iio]
  gcongr
  exacts [proj_neg, proj_tail le_rfl]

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

/-- What `cheaterPack` passes on. One list of masses serves all offsets with the residue `a`. -/
lemma cheaterPack_spec {b K a : ℕ} {next : ℕ → ℕ → Bool} (b1 : 15 * 2 ^ 14 ≤ b) (h : cheaterPack b K a next = true) :
    ∃ P P', (∀ p (A : ℤ), Under p b A → (A % 2 ^ 20).toNat = a → A < 32 * 2 ^ 20 →
        Covers p P (A / 2 ^ 20) (2 ^ 128) (3 * 2 ^ 128) 0) ∧
      Tilts 0 P P' ∧ P.eval 1 < 2 ^ 129 ∧ P'.eval 1 < 2 ^ 129 ∧ next (P.eval (2 ^ K)) (P'.eval (2 ^ K)) = true := by
  rw [cheaterPack, shells_eq] at h
  obtain ⟨P', t, s, s', go⟩ := spread_spec
    (P := monomial 0 (2 ^ 127) + monomial (top b a) (2 ^ 30) + ∑ l ∈ Finset.range 16, shellPoly b a l)
    (by simpa only [eval_add, eval_monomial, pow_zero, mul_one, one_pow, ← pow_mul] using h)
  refine ⟨_, P', fun p A hp ha A1 => covers_of (by omega) t s' zero_le fun g K hg _ => ?_, t, s, s', go⟩
  have a1 : a < 2 ^ 20 := by omega
  have e (z : ℝ) : ⌊(A : ℝ) / 2 ^ 20 + z⌋ = A / 2 ^ 20 + ⌊(a : ℝ) / 2 ^ 20 + z⌋ := by
    have : (A : ℝ) = 2 ^ 20 * (A / 2 ^ 20 : ℤ) + a := by exact_mod_cast (by omega : A = 2 ^ 20 * (A / 2 ^ 20) + a)
    rw [← Int.floor_intCast_add]; congr 1; rw [this]; generalize ((A / 2 ^ 20 : ℤ) : ℝ) = u; ring
  have acts : act (∑ l ∈ Finset.range 16, shellPoly b a l) g (A / 2 ^ 20) = ∑ l ∈ Finset.range 16, act (shellPoly b a l) g (A / 2 ^ 20) := by
    induction Finset.range 16 using Finset.cons_induction with
    | empty => simp [act]
    | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]
  rw [zero_mul, mul_zero, add_zero, act_add, act_add, act_monomial, act_monomial, acts, Nat.cast_zero, add_zero,
    ← one_mul (_ + _ * g _), ← sum_chance, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (mul_le_mul_right (hp g hg) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨f1, f2⟩ := fine_range l (Finset.mem_range.1 hl)
  have E1 : 232 * 2 ^ 44 ≤ 1025 * b * fine l := le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left 1025 b1) f1)
  simp only [e]
  refine (mul_le_mul_right (mul_le_mul_right (shell_le (t := top b a) a1 E1
    (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ f2) _)) _ hg) _) _).trans ?_
  rw [add_right_comm, mul_add _ (_ + _), mul_add _ (_ * _), shellPoly, act_poly, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun j hj => ?_)
  · have h1 : (2 : ℝ≥0∞) ^ 128 * 2⁻¹ = (2 ^ 127 : ℕ) := by
      rw [pow_succ, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp)]; norm_num
    have h2 : (2 : ℝ≥0∞) ^ 128 * 2⁻¹ ^ 98 = (2 ^ 30 : ℕ) := by
      rw [show 128 = 30 + 98 from rfl, pow_add, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp)]; norm_num
    rw [← h1, ← h2]; ring
  · obtain ⟨-, r, w⟩ := ends_cast a1 j
    have j1 : (j + 1) * (3 * 2 ^ 44) ≤ 2 * (1025 * b * fine l) := (Nat.le_div_iff_mul_le (by norm_num)).1 (Finset.mem_range.1 hj)
    have x : centre a j ≤ (j + 1) * 2 ^ 44 := by
      have : (0 : ℝ) ≤ a / 2 ^ 20 * 2 ^ 44 + width a j := by positivity
      exact_mod_cast show (centre a j : ℝ) ≤ (j + 1) * 2 ^ 44 by linarith
    rw [← mul_assoc _ _ (g _), ← mul_assoc _ _ (g _)]
    exact mul_le_mul_left (cell_le _ (by omega) (by omega) (by omega)) _

end Pingo.Bound.Size
