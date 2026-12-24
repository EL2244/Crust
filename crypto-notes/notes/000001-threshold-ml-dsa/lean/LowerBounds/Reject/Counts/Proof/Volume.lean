import LowerBounds.Reject.Widths.Statement
/-! # The volume of a cube below a level of the sum

The points of `[-m, m]^n` whose sum is at most `s` have the volume `Σ_i (-1)^i C(n, i) (s + n m - 2 m i)₊^n / n!` (the formula of
Irwin and Hall), by induction on `n`: integrating out one coordinate raises the power and takes one more difference. -/
noncomputable section
namespace LowerBounds.Reject.Counts
open MeasureTheory Set Finset

/-- `(s₊)^n / n!`, with the value 1 at `n = 0` for `s ≥ 0`. -/
def pw (n : ℕ) (s : ℝ) : ℝ := if 0 ≤ s then s ^ n / n.factorial else 0

/-- The `k`-th difference of `pw n` with step `L`. -/
def ih (k n : ℕ) (L s : ℝ) : ℝ := ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((-1) ^ i * pw n (s - i * L))

/-- The points of the cube whose sum is at most `s`. -/
def below (n : ℕ) (m s : ℝ) : Set (Fin n → ℝ) := {w | (∀ j, |w j| ≤ m) ∧ ∑ j, w j ≤ s}

theorem pw_mono (n : ℕ) : Monotone (pw n) := fun a b h => by
  unfold pw
  split_ifs with h1 h2 h2
  · gcongr
  · exact absurd (h1.trans h) h2
  · positivity
  · exact le_rfl

theorem integral_pw_zero (n : ℕ) (s : ℝ) : ∫ x in (0 : ℝ)..s, pw n x = pw (n + 1) s := by
  rcases le_or_gt 0 s with h | h
  · rw [intervalIntegral.integral_congr (g := fun x => x ^ n / n.factorial) fun x hx => by
      rw [uIcc_of_le h] at hx; exact if_pos hx.1]
    rw [intervalIntegral.integral_div, integral_pow, pw, if_pos h, Nat.factorial_succ]
    push_cast; field_simp; simp
  · rw [pw, if_neg (not_le.2 h), intervalIntegral.integral_symm, intervalIntegral.integral_of_le h.le,
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo (f := pw n) (g := fun _ => (0 : ℝ))
        fun x hx => if_neg (not_le.2 hx.2)]
    simp

theorem integral_pw (n : ℕ) (a b : ℝ) : ∫ x in a..b, pw n x = pw (n + 1) b - pw (n + 1) a := by
  rw [← integral_pw_zero, ← integral_pw_zero, intervalIntegral.integral_interval_sub_left
    (pw_mono n).intervalIntegrable (pw_mono n).intervalIntegrable]

theorem ih_succ (k n : ℕ) (L s : ℝ) : ih (k + 1) n L s = ih k n L s - ih k n L (s - L) := by
  unfold ih
  rw [sum_choose_succ_mul (fun i _ => (-1 : ℝ) ^ i * pw n (s - i * L)) k, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show s - ((i + 1 : ℕ) : ℝ) * L = s - L - i * L by push_cast; ring]
  ring

theorem pw_integrable (n : ℕ) (c a b : ℝ) : IntervalIntegrable (fun t => pw n (c - t)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => pw_mono n (by linarith)

theorem ih_sub (k n : ℕ) (L c t : ℝ) :
    ih k n L (c - t) = ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((-1) ^ i * pw n (c - i * L - t)) :=
  sum_congr rfl fun i _ => by rw [sub_right_comm]

theorem ih_integrable (k n : ℕ) (L c a b : ℝ) : IntervalIntegrable (fun t => ih k n L (c - t)) volume a b := by
  simp only [ih_sub]
  have := IntervalIntegrable.sum (range (k + 1)) (μ := volume) (a := a) (b := b)
    (f := fun i t => (k.choose i : ℝ) * ((-1) ^ i * pw n (c - i * L - t)))
    fun i _ => ((pw_integrable n _ a b).const_mul _).const_mul _
  rwa [Finset.sum_fn] at this

theorem integral_ih (k n : ℕ) (m c : ℝ) :
    ∫ t in (-m)..m, ih k n (2 * m) (c - t) = ih (k + 1) (n + 1) (2 * m) (c + m) := by
  rw [ih_succ]
  simp only [ih_sub k n]
  unfold ih
  rw [intervalIntegral.integral_finsetSum fun i _ => ((pw_integrable n _ _ _).const_mul _).const_mul _,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (pw n), integral_pw, ← mul_sub, ← mul_sub]
  congr 3 <;> ring_nf

theorem measurableSet_below (n : ℕ) (m s : ℝ) : MeasurableSet (below n m s) := by
  refine MeasurableSet.inter (s₁ := {w : Fin n → ℝ | ∀ j, |w j| ≤ m}) ?_
    (measurableSet_le (Finset.measurable_sum _ fun j _ => measurable_pi_apply j) measurable_const)
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const

theorem volume_cube (n : ℕ) (m : ℝ) : volume {w : Fin n → ℝ | ∀ j, |w j| ≤ m} = ENNReal.ofReal (2 * m) ^ n := by
  rw [show {w : Fin n → ℝ | ∀ j, |w j| ≤ m} = Set.Icc (fun _ => -m) fun _ => m by
    ext w; simp [Set.mem_Icc, Pi.le_def, abs_le, forall_and], Real.volume_Icc_pi]
  simp [two_mul]

theorem le_cube {n : ℕ} {m : ℝ} {S : Set (Fin n → ℝ)} (h : ∀ w ∈ S, ∀ j, |w j| ≤ m) :
    volume S ≤ ENNReal.ofReal (2 * m) ^ n := (measure_mono h).trans_eq (volume_cube n m)

theorem below_ne_top (n : ℕ) (m s : ℝ) : volume (below n m s) ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (le_cube fun _ h => h.1)

theorem volume_below_succ (n : ℕ) (m s : ℝ) :
    volume (below (n + 1) m s) = ∫⁻ t in Set.Icc (-m) m, volume (below n m (s - t)) := by
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hm := measurableSet_below (n + 1) m s
  rw [← e.symm.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply ((MeasurableEquiv.measurable _) hm), ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Set.Icc (-m) m
  · rw [indicator_of_mem ht]
    congr 1; ext v
    simp [below, MeasurableEquiv.piFinSuccAbove, Fin.forall_fin_succ, Fin.sum_univ_succ, abs_le.2 ht, le_sub_iff_add_le']
  · rw [indicator_of_notMem ht]
    convert measure_empty (μ := (volume : Measure (Fin n → ℝ)))
    ext v
    have : ¬|t| ≤ m := fun h => ht (abs_le.1 h)
    simp [below, MeasurableEquiv.piFinSuccAbove, Fin.forall_fin_succ, this]

/-- **The formula of Irwin and Hall.** -/
theorem volume_below {m : ℝ} (hm : 0 ≤ m) : ∀ (n : ℕ) (s : ℝ), (volume (below n m s)).toReal = ih n n (2 * m) (s + n * m)
  | 0, s => by
    by_cases h : 0 ≤ s
    · rw [show below 0 m s = Set.univ by ext w; simp [below, h]]; simp [ih, pw, h, volume_pi]
    · rw [show below 0 m s = ∅ by ext w; simp [below, h]]; simp [ih, pw, h]
  | n + 1, s => by
    have h : ∀ t, volume (below n m (s - t)) = ENNReal.ofReal (ih n n (2 * m) (s + n * m - t)) := fun t => by
      rw [show s + n * m - t = s - t + n * m by ring, ← volume_below hm n, ENNReal.ofReal_toReal (below_ne_top _ _ _)]
    have h0 : ∀ t, 0 ≤ ih n n (2 * m) (s + n * m - t) := fun t => by
      rw [show s + n * m - t = s - t + n * m by ring, ← volume_below hm n]; exact ENNReal.toReal_nonneg
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : -m ≤ m)).1
      (ih_integrable n n (2 * m) (s + n * m) (-m) m)
    rw [volume_below_succ]
    simp_rw [h]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0), ENNReal.toReal_ofReal (integral_nonneg h0),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_ih]
    congr 1; push_cast; ring

theorem ih_scale (n : ℕ) {L : ℝ} (hL : 0 < L) (u : ℝ) : ih n n L (L * u) = L ^ n * ih n n 1 u := by
  unfold ih
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : pw n (L * u - i * L) = L ^ n * pw n (u - i * 1) := by
    rw [show L * u - i * L = L * (u - i * 1) by ring]
    unfold pw
    simp only [mul_nonneg_iff_of_pos_left hL]
    split_ifs
    · rw [mul_pow, mul_div_assoc]
    · rw [mul_zero]
  rw [this]; ring

theorem ih_mono (n : ℕ) : Monotone (ih n n 1) := fun a b h => by
  have e := fun s => volume_below (m := 1 / 2) (by norm_num) n (s - n * (1 / 2))
  simp only [sub_add_cancel, show (2 : ℝ) * (1 / 2) = 1 by norm_num] at e
  rw [← e, ← e]
  exact ENNReal.toReal_mono (below_ne_top _ _ _) (measure_mono fun w hw => ⟨hw.1, hw.2.trans (by linarith)⟩)

/-- The share of the cube of half-width `m` whose sum lies within `r`. -/
def share (n : ℕ) (r m : ℝ) : ℝ := ih n n 1 (n / 2 + r / (2 * m)) - ih n n 1 (n / 2 - r / (2 * m))

/-- A wider cube keeps a smaller share, so the factor at a width `x ≥ m` is at most the kept fraction of the boxes at `x`
times the share at `m`. -/
theorem realFactor_le {T : ℕ} {β r m x : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hm : 0 < m) (hx : m ≤ x) :
    Widths.realFactor β (fun _ : Fin T => x) r ≤ (x / (x + β)) ^ T * share T r m := by
  have hx0 : 0 < x := hm.trans_le hx
  set S := {w : Fin T → ℝ | (∀ j, |w j| ≤ x) ∧ |∑ j, w j| < r}
  have h1 : volume S + volume (below T x (-r)) ≤ volume (below T x r) := by
    rw [← measure_union (Set.disjoint_left.2 fun w h h' => by linarith [(abs_lt.1 h.2).1, h'.2]) (measurableSet_below _ _ _)]
    exact measure_mono (union_subset (fun w h => ⟨h.1, (abs_lt.1 h.2).2.le⟩) fun w h => ⟨h.1, by linarith [h.2]⟩)
  have h2 := ENNReal.toReal_mono (below_ne_top _ _ _) h1
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top (below_ne_top _ _ _) (le_self_add.trans h1)) (below_ne_top _ _ _),
    volume_below hx0.le, volume_below hx0.le,
    show -r + T * x = 2 * x * (T / 2 - r / (2 * x)) by field_simp; ring,
    show r + T * x = 2 * x * (T / 2 + r / (2 * x)) by field_simp; ring,
    ih_scale _ (by positivity), ih_scale _ (by positivity)] at h2
  have h3 : r / (2 * x) ≤ r / (2 * m) := by gcongr
  have h4 := ih_mono T (show (T : ℝ) / 2 + r / (2 * x) ≤ T / 2 + r / (2 * m) by linarith)
  have h5 := ih_mono T (show (T : ℝ) / 2 - r / (2 * m) ≤ T / 2 - r / (2 * x) by linarith)
  have h6 : (volume S).toReal ≤ (2 * x) ^ T * share T r m := by
    have := mul_le_mul_of_nonneg_left (sub_le_sub h4 h5) (show 0 ≤ (2 * x) ^ T by positivity)
    unfold share; linarith [mul_sub ((2 * x) ^ T) (ih T T 1 (T / 2 + r / (2 * x))) (ih T T 1 (T / 2 - r / (2 * x)))]
  unfold Widths.realFactor
  rw [prod_const, card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← mul_pow]; congr 2; field_simp

/-- At any width the factor is at most the kept fraction of the boxes. -/
theorem realFactor_le_kept {T : ℕ} {β r x : ℝ} (hβ : 0 ≤ β) (hx : 0 < x) :
    Widths.realFactor β (fun _ : Fin T => x) r ≤ (x / (x + β)) ^ T := by
  unfold Widths.realFactor
  rw [prod_const, card_univ, Fintype.card_fin]
  have h : (volume {w : Fin T → ℝ | (∀ j, |w j| ≤ x) ∧ |∑ j, w j| < r}).toReal ≤ (2 * x) ^ T := by
    refine (ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (le_cube (m := x) fun _ h => h.1)).trans (le_of_eq ?_)
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]; congr 1; field_simp

end LowerBounds.Reject.Counts
