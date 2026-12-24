import Ml87.Pingo.Proof.Base.Size.Cheater
import Ml87.Pingo.Proof.Base.Small.Program
/-! # The masses of a cheater's extreme score, with each cell of cosines in parts -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Room.Size
open MeasureTheory Real Set Polynomial Common Glaze Pingo.Coin Pingo.Bound.Size
open Pingo.Scores
open scoped ENNReal

lemma sumTo_eq (w : ℕ → ℕ) (x n : ℕ) : sumTo w x n = ∑ i ∈ Finset.range n, w (x + i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

lemma ends (A j : ℕ) : centre A 0 = (2 ^ 20 - A) * 2 ^ 23 ∧ width A 0 = (2 ^ 20 - A) * 2 ^ 23 ∧
    centre A (j + 1) = (3 * 2 ^ 19 - A) * 2 ^ 24 + j * 2 ^ 44 ∧ width A (j + 1) = 2 ^ 43 := ⟨rfl, rfl, rfl, rfl⟩

/-- The bound on cell `j`, as a sum over its `m` parts. -/
def parted (E A m c j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, cellAt (m * E) (m * (centre A j - width A j) + (2 * i + 1) * width A j) (width A j) c

/-- The masses that shell `l` adds. -/
def shellPoly (b A m l : ℕ) : ℕ[X] :=
  poly (parted (1025 * b * fine l) A m (start l - start (l + 1))) (2 * (1025 * b * fine l) / (3 * 2 ^ 44))

lemma shells_eq {A : ℕ} (hA : A < 2 ^ 20) (b m n next) : ∀ x s, shells b A m n next x s =
    next (x + (∑ l ∈ Finset.range n, shellPoly b A m l).eval (2 ^ 132)) (s + (∑ l ∈ Finset.range n, shellPoly b A m l).eval 1) := by
  induction n with
  | zero => intro x s; simp [shells]
  | succ n ih =>
    intro x s
    have : shells b A m (n + 1) next x s =
        shells b A m n next (x + (shellPoly b A m n).eval (2 ^ 132)) (s + (shellPoly b A m n).eval 1) := by
      change (force (1025 * b * fine n) fun E => force (start n - start (n + 1)) fun c =>
        cells (m * E) ((2 ^ 20 - A) * 2 ^ 23) ((2 ^ 20 - A) * 2 ^ 24) ((2 ^ 20 - A) * 2 ^ 23) c fun w₀ =>
        cells (m * E) (m * ((2 ^ 20 - A) * 2 ^ 24) + 2 ^ 43) (2 ^ 44) (2 ^ 43) c fun w =>
          feed (fun j => Nat.rec (sumTo w₀ 0 m) (fun i _ => sumTo w (i.mul m) m) j) 132 (2 * E / (3 * 2 ^ 44))
            (shells b A m n next) x s) = _
      simp only [force_eq, cells_eq, feed_eq, shellPoly]
      have e (E c : ℕ) : (fun j => (Nat.rec (sumTo (fun j => cellAt (m * E) ((2 ^ 20 - A) * 2 ^ 23 + j * ((2 ^ 20 - A) * 2 ^ 24))
          ((2 ^ 20 - A) * 2 ^ 23) c) 0 m) (fun i _ => sumTo (fun j => cellAt (m * E) (m * ((2 ^ 20 - A) * 2 ^ 24) + 2 ^ 43 + j * 2 ^ 44)
          (2 ^ 43) c) (i.mul m) m) j : ℕ)) = parted E A m c := funext fun j => by
        cases j with
        | zero =>
          refine (sumTo_eq ..).trans (Finset.sum_congr rfl fun i _ => ?_)
          rw [(ends A 0).1, (ends A 0).2.1, Nat.sub_self, show m * 0 + (2 * i + 1) * ((2 ^ 20 - A) * 2 ^ 23) =
            (2 ^ 20 - A) * 2 ^ 23 + (0 + i) * ((2 ^ 20 - A) * 2 ^ 24) by ring]
        | succ j =>
          refine (sumTo_eq ..).trans (Finset.sum_congr rfl fun i _ => ?_)
          rw [(ends A j).2.2.1, (ends A j).2.2.2,
            show (3 * 2 ^ 19 - A) * 2 ^ 24 + j * 2 ^ 44 - 2 ^ 43 = (2 ^ 20 - A) * 2 ^ 24 + j * 2 ^ 44 by omega, Nat.mul_eq,
            show m * ((2 ^ 20 - A) * 2 ^ 24 + j * 2 ^ 44) + (2 * i + 1) * 2 ^ 43 =
              m * ((2 ^ 20 - A) * 2 ^ 24) + 2 ^ 43 + (j * m + i) * 2 ^ 44 by ring]
      rw [e]
    rw [this, ih, Finset.sum_range_succ, eval_add, eval_add]
    congr 1 <;> ring

lemma proj_tail : projLaw 256 1 (Ici 0.647) ≤ 2⁻¹ ^ 95 := by
  rw [proj_apply measurableSet_Ici]
  have pt {y : ℝ} (hy : y ∈ Ici 0.647 ∩ Ioo (-1) 1) : (1 - y ^ 2) ^ 127 ≤ (1 - 0.647 ^ 2) ^ 127 :=
    pow_le_pow_left₀ (by nlinarith [hy.2.1, hy.2.2]) (by nlinarith [show 0.647 ≤ y from hy.1]) _
  have a := (setLIntegral_mono' (μ := volume) (measurableSet_Ici.inter measurableSet_Ioo)
    fun y hy => ENNReal.ofReal_le_ofReal (pt hy)).trans (lintegral_mono_set inter_subset_right)
  rw [setLIntegral_const, volume_Ioo] at a
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal wallis_le) a).trans ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- One shell: the negative cosines, the cells, and the cosines beyond them. -/
lemma shell_le {A E t : ℕ} (hA : A < 2 ^ 20) (E1 : 102 * 2 ^ 44 ≤ E) (ht : (A * 2 ^ 24 + E) / 2 ^ 44 ≤ t) (m : ℤ)
    {g : ℤ → ℝ≥0∞} (hg : Monotone g) : ∫⁻ ω, g (m + ⌊(A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * max ω 0⌋) ∂projLaw 256 1 ≤
      2⁻¹ * g m + ∑ j ∈ Finset.range (2 * E / (3 * 2 ^ 44)),
        projLaw 256 1 (Icc ((centre A j : ℝ) / E - width A j / E) (centre A j / E + width A j / E)) * g (m + j) +
      2⁻¹ ^ 95 * g (m + t) := by
  set n := 2 * E / (3 * 2 ^ 44) with hn
  have e1 : (102 : ℝ) * 2 ^ 44 ≤ E := by exact_mod_cast E1
  have e0 : (0 : ℝ) < E := lt_of_lt_of_le (by positivity) e1
  have a1 : (A : ℝ) / 2 ^ 20 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast hA
  have a0 : (0 : ℝ) ≤ A / 2 ^ 20 := by positivity
  have n1 : 2 * (E : ℝ) / (3 * 2 ^ 44) ≤ n + 1 :=
    (le_div_succ (n := 2 * E) (d := 3 * 2 ^ 44) (by norm_num) (by push_cast; linarith)).trans_eq (Nat.cast_succ _)
  have pt (ω : ℝ) (h : |ω| ≤ 1) : g (m + ⌊(A : ℝ) / 2 ^ 20 + E / 2 ^ 44 * max ω 0⌋) ≤ (Iio 0).indicator 1 ω * g m +
      ∑ j ∈ Finset.range n, (Icc ((centre A j : ℝ) / E - width A j / E) (centre A j / E + width A j / E)).indicator 1 ω * g (m + j) +
      (Ici 0.647).indicator 1 ω * g (m + t) := by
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
    lintegral_finsetSum _ fun j _ => (mi measurableSet_Icc).mul_const _]
  simp only [lintegral_mul_const _ (mi measurableSet_Icc), lintegral_mul_const _ (mi measurableSet_Ici),
    lintegral_mul_const _ (mi measurableSet_Iio), lintegral_indicator_one measurableSet_Icc,
    lintegral_indicator_one measurableSet_Ici, lintegral_indicator_one measurableSet_Iio]
  gcongr
  exacts [proj_neg, proj_tail]

/-- An interval in equal parts. -/
lemma measure_parts (μ : Measure ℝ) (a d : ℝ) (m : ℕ) :
    μ (Icc a (a + (m + 1 : ℕ) * d)) ≤ ∑ i ∈ Finset.range (m + 1), μ (Icc (a + i * d) (a + (i + 1) * d)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    refine (measure_mono fun y hy => ?_).trans ((measure_union_le _ _).trans (add_le_add_left ih _))
    rcases le_total y (a + (m + 1 : ℕ) * d) with c | c
    · exact .inl ⟨hy.1, c⟩
    · exact .inr ⟨c, hy.2.trans_eq (by push_cast; ring)⟩

lemma parted_le {E A m j : ℕ} (c : ℕ) (hA : A < 2 ^ 20) (hm : 232 * 2 ^ 44 ≤ m * E) (hj : (j + 1) * (3 * 2 ^ 44) ≤ 2 * E) :
    2 ^ 128 * (.ofReal (c / 2 ^ 32) * projLaw 256 1 (Icc ((centre A j : ℝ) / E - width A j / E) (centre A j / E + width A j / E))) ≤
      parted E A m c j := by
  obtain ⟨-, r, w⟩ := ends_cast hA j
  have x : centre A j + width A j ≤ (j + 1) * 2 ^ 44 := by
    have : (0 : ℝ) ≤ A / 2 ^ 20 * 2 ^ 44 := by positivity
    exact_mod_cast show (centre A j : ℝ) + width A j ≤ (j + 1) * 2 ^ 44 by linarith
  have le : width A j ≤ centre A j := by
    cases j with
    | zero => exact le_rfl
    | succ j => rw [(ends A j).2.2.1, (ends A j).2.2.2]; omega
  rw [parted]
  generalize centre A j = X at x le ⊢
  generalize width A j = R at x le w ⊢
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' le
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by rcases m with _ | m <;> omega⟩
  have E0 : 0 < E := by omega
  have e0 : (0 : ℝ) < E := by positivity
  have p := measure_parts (projLaw 256 1) ((L : ℝ) / E) (2 * R / ((m + 1 : ℕ) * E)) m
  rw [show ((L + R : ℕ) : ℝ) / E - R / E = L / E by push_cast; ring,
    show ((L + R : ℕ) : ℝ) / E + R / E = L / E + (m + 1 : ℕ) * (2 * R / ((m + 1 : ℕ) * E)) by push_cast; field_simp; ring,
    Nat.add_sub_cancel, Nat.cast_sum]
  refine (mul_le_mul_right (mul_le_mul_right p _) _).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => le_trans (le_of_eq ?_) (cell_le (E := (m + 1) * E)
    (X := (m + 1) * L + (2 * i + 1) * R) (R := R) c (by positivity) ?_ (by omega))
  · rw [show ((L : ℝ) / E + i * (2 * R / ((m + 1 : ℕ) * E))) =
        ((m + 1) * L + (2 * i + 1) * R : ℕ) / ((m + 1) * E : ℕ) - R / ((m + 1) * E : ℕ) by push_cast; field_simp; ring,
      show ((L : ℝ) / E + (i + 1) * (2 * R / ((m + 1 : ℕ) * E))) =
        ((m + 1) * L + (2 * i + 1) * R : ℕ) / ((m + 1) * E : ℕ) + R / ((m + 1) * E : ℕ) by push_cast; field_simp; ring]
  · have i1 : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.1 hi)
    have a : (2 * i + 1) * R ≤ (m + 1) * (2 * R) := by nlinarith
    have b : 3 * (L + 2 * R) ≤ 2 * E := by omega
    nlinarith [Nat.mul_le_mul_left (m + 1) b]

/-- What `cheaterPack` passes on. -/
lemma cheaterPack_spec {b K a m : ℕ} {next : ℕ → ℕ → Bool} (b1 : 108200 ≤ b) (hm : 15 * 2 ^ 14 ≤ m * b) (a1 : a < 2 ^ 20)
    (h : cheaterPack b K a m next = true) :
    ∃ P P', (∀ p (A : ℤ), Under p b A → (A % 2 ^ 20).toNat = a → A < 32 * 2 ^ 20 →
        Covers p P (A / 2 ^ 20) (2 ^ 128) (3 * 2 ^ 128) 0) ∧
      Tilts 0 P P' ∧ P.eval 1 < 2 ^ 129 ∧ P'.eval 1 < 2 ^ 129 ∧ next (P.eval (2 ^ K)) (P'.eval (2 ^ K)) = true := by
  rw [cheaterPack, shells_eq a1] at h
  obtain ⟨P', t, s, s', go⟩ := spread_spec
    (P := monomial 0 (2 ^ 127) + monomial (top b a) (2 ^ 33) + ∑ l ∈ Finset.range 16, shellPoly b a m l)
    (by simpa only [eval_add, eval_monomial, pow_zero, mul_one, one_pow, ← pow_mul] using h)
  refine ⟨_, P', fun p A hp ha A1 => covers_of (by omega) t s' zero_le fun g K hg _ => ?_, t, s, s', go⟩
  have e (z : ℝ) : ⌊(A : ℝ) / 2 ^ 20 + z⌋ = A / 2 ^ 20 + ⌊(a : ℝ) / 2 ^ 20 + z⌋ := by
    have : (A : ℝ) = 2 ^ 20 * (A / 2 ^ 20 : ℤ) + a := by exact_mod_cast (by omega : A = 2 ^ 20 * (A / 2 ^ 20) + a)
    rw [← Int.floor_intCast_add]; congr 1; rw [this]; generalize ((A / 2 ^ 20 : ℤ) : ℝ) = u; ring
  have acts : act (∑ l ∈ Finset.range 16, shellPoly b a m l) g (A / 2 ^ 20) =
      ∑ l ∈ Finset.range 16, act (shellPoly b a m l) g (A / 2 ^ 20) := by
    induction Finset.range 16 using Finset.cons_induction with
    | empty => simp [act]
    | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]
  rw [zero_mul, mul_zero, add_zero, act_add, act_add, act_monomial, act_monomial, acts, Nat.cast_zero, add_zero,
    ← one_mul (_ + _ * g _), ← sum_chance, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine (mul_le_mul_right (hp g hg) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  obtain ⟨f1, f2⟩ := fine_range l (Finset.mem_range.1 hl)
  have E1 : 102 * 2 ^ 44 ≤ 1025 * b * fine l := le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left 1025 b1) f1)
  have E2 : 232 * 2 ^ 44 ≤ m * (1025 * b * fine l) := by
    rw [show m * (1025 * b * fine l) = 1025 * (m * b) * fine l by ring]
    exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.mul_le_mul_left 1025 hm) f1)
  simp only [e]
  refine (mul_le_mul_right (mul_le_mul_right (shell_le (t := top b a) a1 E1
    (Nat.div_le_div_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ f2) _)) _ hg) _) _).trans ?_
  rw [add_right_comm, mul_add _ (_ + _), mul_add _ (_ * _), shellPoly, act_poly, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun j hj => ?_)
  · have h1 : (2 : ℝ≥0∞) ^ 128 * 2⁻¹ = (2 ^ 127 : ℕ) := by
      rw [pow_succ, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp)]; norm_num
    have h2 : (2 : ℝ≥0∞) ^ 128 * 2⁻¹ ^ 95 = (2 ^ 33 : ℕ) := by
      rw [show 128 = 33 + 95 from rfl, pow_add, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp)]; norm_num
    rw [← h1, ← h2]; ring
  · rw [← mul_assoc _ _ (g _), ← mul_assoc _ _ (g _)]
    exact mul_le_mul_left (parted_le _ a1 E2 ((Nat.le_div_iff_mul_le (by norm_num)).1 (Finset.mem_range.1 hj))) _

end Pingo.Room.Size
