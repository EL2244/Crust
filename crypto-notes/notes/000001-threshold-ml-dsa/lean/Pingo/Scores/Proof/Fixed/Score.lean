import Pingo.Scores.Proof.Fixed.ScoreCoins
import Common.Tools.Renyi

/-! # The price of the score -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory ProbabilityTheory Real Classical Pingo.Coin Pingo.Scores.Proof
open Common
open scoped ENNReal

section Sets
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem real_le_of_ae {s t : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem gap_le {A B C D : Set Ω} (hD : MeasurableSet D) (K : Set Ω)
    (h : ∀ᵐ x ∂μ, (x ∈ A → x ∈ C) ∧ (x ∈ D → x ∈ B) ∧ (x ∈ D → x ∈ C)) : μ.real (A ∩ K) ≤ μ.real (B ∩ K) + (μ.real C - μ.real D) := by
  have a := measureReal_inter_add_sdiff (μ := μ) (s := C) hD
  have b : μ.real D ≤ μ.real (C ∩ D) := real_le_of_ae (h.mono fun x hx d => ⟨hx.2.2 d, d⟩)
  have c : μ.real (A ∩ K) ≤ μ.real (B ∩ K ∪ C \ D) := real_le_of_ae (h.mono fun x hx e => by
    by_cases d : x ∈ D
    exacts [.inl ⟨hx.2.1 d, e.2⟩, .inr ⟨hx.1 e.1, d⟩])
  linarith [measureReal_union_le (μ := μ) (B ∩ K) (C \ D)]

theorem split_three {f : Ω → ℤ} (hf : Measurable f) (k : ℤ) (K : Set Ω) :
    μ.real ({x | f x = k} ∩ K) + μ.real ({x | k < f x} ∩ K) + μ.real ({x | f x < k} ∩ K) = μ.real K := by
  have a := measureReal_inter_add_sdiff (μ := μ) (s := K) (hf (MeasurableSet.of_discrete (s := {n | n < k})))
  have b := measureReal_inter_add_sdiff (μ := μ) (s := K \ f ⁻¹' {n | n < k}) (hf (MeasurableSet.of_discrete (s := {n | k < n})))
  rw [show (K \ f ⁻¹' {n | n < k}) ∩ f ⁻¹' {n | k < n} = {x | k < f x} ∩ K from Set.ext fun x => by
      simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_preimage, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, h.1.le.not_gt⟩, h.1⟩⟩,
    show (K \ f ⁻¹' {n | n < k}) \ f ⁻¹' {n | k < n} = {x | f x = k} ∩ K from Set.ext fun x => by
      simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_preimage, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨by omega, h.1.1⟩, fun h => ⟨⟨h.2, by omega⟩, by omega⟩⟩] at b
  rw [show K ∩ f ⁻¹' {n | n < k} = {x | f x < k} ∩ K from Set.inter_comm _ _] at a
  linarith

/-- An outer cell. -/
theorem outer {V : ℝ → ℝ} (hV : Ramp V) {s : ℝ} (s1 : s ≤ 0.51) {lo T S hi K : Set Ω} (mlo : MeasurableSet lo) (mT : MeasurableSet T)
    (mK : MeasurableSet K) (h : ∀ᵐ x ∂μ, (x ∈ lo → x ∈ S) ∧ (x ∈ S → x ∈ hi) ∧ (x ∈ lo → x ∈ T) ∧ (x ∈ T → x ∈ hi))
    (m0 : μ.real lo = tailOf V (s - slip)) (m1 : μ.real T = tailOf V s) (m2 : μ.real hi = tailOf V (s + slip))
    (drop : s < 0.996 / 2 ^ 36 → ∀ᵐ x ∂μ, x ∈ hi → x ∉ K) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 2⁻¹ ^ 87) :
    (μ.real T = 0 → μ.real (S ∩ K) = 0) ∧ |μ.real (S ∩ K) - μ.real (T ∩ K)| ≤ 3.02 * slip ∧
    ∃ χ, χ ≤ 1.525 * 2 ^ 20 * slip ^ 2 * max s 0 ∧ χ * s ≤ 9.15 * slip ^ 2 ∧
      (μ.real (S ∩ K) / (1 - p)) ^ (16383 + 1) / μ.real T ^ 16383 ≤ μ.real T + ((16383 : ℕ) + 1) * (μ.real (S ∩ K) / (1 - p) - μ.real T) +
        ((16383 : ℕ) + 1) * μ.real (T \ K) + 0.513 * ((16383 : ℕ) + 1) ^ 2 * χ := by
  have sp : 0 < slip := by unfold slip; positivity
  have e := measureReal_inter_add_sdiff (μ := μ) (s := T) mK
  have empty : μ.real (S ∩ K) = 0 → μ.real (T ∩ K) = 0 → (μ.real T = 0 → μ.real (S ∩ K) = 0) ∧
      |μ.real (S ∩ K) - μ.real (T ∩ K)| ≤ 3.02 * slip ∧ ∃ χ, χ ≤ 1.525 * 2 ^ 20 * slip ^ 2 * max s 0 ∧ χ * s ≤ 9.15 * slip ^ 2 ∧
      (μ.real (S ∩ K) / (1 - p)) ^ (16383 + 1) / μ.real T ^ 16383 ≤ μ.real T + ((16383 : ℕ) + 1) * (μ.real (S ∩ K) / (1 - p) - μ.real T) +
        ((16383 : ℕ) + 1) * μ.real (T \ K) + 0.513 * ((16383 : ℕ) + 1) ^ 2 * χ := fun a b => by
    refine ⟨fun _ => a, by rw [a, b, sub_self, abs_zero]; positivity, 0, by positivity, by rw [zero_mul]; positivity, ?_⟩
    rw [a, zero_div, zero_pow (by norm_num), zero_div]
    nlinarith [measureReal_nonneg (μ := μ) (s := T)]
  rcases lt_or_ge s (0.996 / 2 ^ 36) with c | c
  · have z : ∀ {U : Set Ω}, (∀ᵐ x ∂μ, x ∈ U → x ∈ hi) → μ.real (U ∩ K) = 0 := fun k =>
      le_antisymm ((real_le_of_ae (t := ∅) ((k.and (drop c)).mono fun x hx u => hx.2 (hx.1 u.1) u.2)).trans_eq measureReal_empty)
        measureReal_nonneg
    exact empty (z (h.mono fun _ hx => hx.2.1)) (z (h.mono fun _ hx => hx.2.2.2))
  obtain ⟨n1, n2⟩ := hV.tail_near c s1
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) c
  have g1 := gap_le mT K (A := S) (B := T) (C := hi) (h.mono fun _ hx => ⟨hx.2.1, id, hx.2.2.2⟩)
  have g2 := gap_le mlo K (A := T) (B := S) (C := T) (h.mono fun _ hx => ⟨id, hx.1, hx.2.2.1⟩)
  rw [m2, m1] at g1; rw [m0, m1] at g2
  have l1 := hV.tail_le s; have l3 := hV.tail_cube s
  rw [max_eq_left s0.le] at l1 l3
  rw [← m1] at g1 g2 n1 n2 l1 l3
  set E := μ.real T
  set z := slip / s with hz
  have z0 : 0 < z := by positivity
  have zs : z * s = slip := div_mul_cancel₀ _ s0.ne'
  rw [mul_div_assoc, ← hz] at n1 n2
  have a0 := measureReal_nonneg (μ := μ) (s := S ∩ K); have b0 := measureReal_nonneg (μ := μ) (s := T ∩ K)
  have c0 := measureReal_nonneg (μ := μ) (s := T \ K)
  rcases (measureReal_nonneg (μ := μ) (s := T)).eq_or_lt with E0 | E0
  · exact empty (by nlinarith) (by linarith)
  have z1 : z ≤ 1.0051 / 2 ^ 21 := by
    rw [hz, div_le_iff₀ s0]; refine le_trans ?_ (mul_le_mul_of_nonneg_left c (by positivity)); unfold slip; norm_num
  have z2 : 2⁻¹ ^ 57 ≤ z := by
    rw [hz, le_div_iff₀ s0]; refine (mul_le_mul_of_nonneg_left s1 (by positivity)).trans ?_; unfold slip; norm_num
  have q : (0 : ℝ) < 1 - p := by linarith [show (2⁻¹ : ℝ) ^ 87 < 1 by norm_num]
  have pz : p ≤ z / 1000 := p1.trans (le_trans (by norm_num) (div_le_div_of_nonneg_right z2 (by norm_num)))
  have zE : z * E ≤ 1.003 * slip := by nlinarith
  refine ⟨fun k => absurd k E0.ne', abs_le.2 ⟨by nlinarith, by nlinarith⟩, (3.02 * z) ^ 2 * E, ?_, ?_,
    cell_ramp E0 (by positivity) c0 (by positivity) (by norm_num at z1 ⊢; linarith) ?_ ?_⟩
  · rw [max_eq_left s0.le, ← zs]; nlinarith [mul_le_mul_of_nonneg_left l3 (sq_nonneg z), mul_pos (mul_pos z0 z0) (pow_pos s0 3)]
  · rw [← zs] at zE ⊢; nlinarith [mul_le_mul_of_nonneg_left zE (mul_pos z0 s0).le, mul_pos z0 s0]
  · rw [div_le_iff₀ q]
    have : p * (1 + 3.02 * z) ≤ 0.01 * z := by nlinarith [show z ≤ 1 by linarith [show (1.0051 : ℝ) / 2 ^ 21 ≤ 1 by norm_num]]
    nlinarith [mul_le_mul_of_nonneg_right this E0.le]
  · refine le_trans ?_ (le_div_self a0 q (by linarith))
    nlinarith [mul_pos z0 E0]
end Sets

theorem term_le {A E : ℝ} (hA : 0 ≤ A) (hE : 0 ≤ E) (h : E = 0 → A = 0) :
    ENNReal.ofReal A ^ (16384 : ℝ) / ENNReal.ofReal E ^ (16384 - 1 : ℝ) = .ofReal (A ^ (16383 + 1) / E ^ 16383) := by
  rw [show (16384 : ℝ) - 1 = (16383 : ℕ) by norm_num, show (16384 : ℝ) = (16383 + 1 : ℕ) by norm_num, ENNReal.rpow_natCast,
    ENNReal.rpow_natCast]
  rcases hE.eq_or_lt with z | p
  · rw [h z.symm, ENNReal.ofReal_zero, zero_pow (Nat.succ_ne_zero _), zero_pow (Nat.succ_ne_zero _), ENNReal.zero_div, zero_div,
      ENNReal.ofReal_zero]
  · rw [ENNReal.ofReal_div_of_pos (pow_pos p _), ENNReal.ofReal_pow hA, ENNReal.ofReal_pow hE]

/-- The words are not at an extreme corner. -/
def Inner (u : ℤ × ℤ × ℤ) : Prop :=
  let top := (u.1 / 2 ^ 44, u.2.1 / 2 ^ 44, u.2.2 / 2 ^ 44)
  top ≠ (2 ^ 26 - 1, 2 ^ 26 - 1, 0) ∧ top ≠ (0, 0, 2 ^ 36 - 1)

theorem top_iff (v : ℝ) (m : ℤ) : ⌊2 ^ 80 * v⌋ / 2 ^ 44 = m ↔ v ∈ Set.Ico (m / 2 ^ 36 : ℝ) ((m + 1) / 2 ^ 36) := by
  rw [show (2 ^ 44 : ℤ) = (2 ^ 44 : ℕ) by norm_cast, ← Int.floor_div_natCast, Int.floor_eq_iff, Set.mem_Ico,
    div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ 36), lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 36), show 2 ^ 80 * v / (2 ^ 44 : ℕ) = v * 2 ^ 36 by push_cast; ring]

theorem corner_le (i j : ℤ) : coins.real {x | ((wordsOf_scorecoins x).1 / 2 ^ 44, (wordsOf_scorecoins x).2.1 / 2 ^ 44, (wordsOf_scorecoins x).2.2 / 2 ^ 44) = (i, i, j)} ≤
    2⁻¹ ^ 88 := by
  have e : ∀ {a b c d : ℝ}, a < b → 0 ≤ d → even a b (Set.Ico c (c + d)) ≤ .ofReal (d / (b - a)) := fun {a b c d} h hd => by
    rw [even, cond_apply measurableSet_Ico, Real.volume_Ico, ENNReal.ofReal_div_of_pos (sub_pos.2 h), ENNReal.div_eq_inv_mul]
    exact mul_le_mul_right ((measure_mono Set.inter_subset_right).trans_eq (by rw [Real.volume_Ico, add_sub_cancel_left])) _
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono (t := (Set.Ico (i / 2 ^ 36 - 2⁻¹ ^ 11 : ℝ)
    (i / 2 ^ 36 - 2⁻¹ ^ 11 + 1 / 2 ^ 36) ×ˢ Set.Ico (i / 2 ^ 36 - 2⁻¹ ^ 11 : ℝ) (i / 2 ^ 36 - 2⁻¹ ^ 11 + 1 / 2 ^ 36)) ×ˢ
      Set.Ico (j / 2 ^ 36 : ℝ) (j / 2 ^ 36 + 1 / 2 ^ 36)) fun x hx => ?_).trans ?_)
  · simp only [Set.mem_setOf_eq, wordsOf_scorecoins, Prod.mk.injEq, top_iff, Set.mem_Ico, add_div] at hx
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hx
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  · rw [coins, Measure.prod_prod, Measure.prod_prod]
    refine (mul_le_mul' (mul_le_mul' (e (by norm_num) (by positivity)) (e (by norm_num) (by positivity)))
      (e one_pos (by positivity))).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; congr 1; norm_num

theorem dropped_le : coins.real {x | Inner (wordsOf_scorecoins x)}ᶜ ≤ 2⁻¹ ^ 87 := by
  refine (measureReal_mono fun x hx => ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (corner_le (2 ^ 26 - 1) 0) (corner_le 0 (2 ^ 36 - 1))).trans (by norm_num)))
  by_contra n
  exact hx ⟨fun c => n (.inl c), fun c => n (.inr c)⟩

theorem near_end {V : ℝ → ℝ} (hV : Ramp V) {s a b w : ℝ} (hs : s < 0.996 / 2 ^ 36) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < V (s + slip - a - b)) (hw : w ≤ V (s + slip - a - b)) : a < 1 / 2 ^ 36 ∧ b < 1 / 2 ^ 36 ∧ w < 1 / 2 ^ 36 := by
  have l := hV.le (s + slip - a - b)
  have p : 0 < s + slip - a - b := by
    by_contra n; rw [max_eq_right (not_lt.1 n)] at l; linarith
  rw [max_eq_left p.le] at l
  unfold slip at *; norm_num at *
  refine ⟨by linarith, by linarith, by linarith⟩

theorem budget : 1 + 16384 * 2⁻¹ ^ 87 + 0.513 * 16384 ^ 2 * (4860 * slip ^ 2) ≤ exp (16383 * 2 ^ (-86.5 : ℝ)) := by
  have a : 1.41 * 2⁻¹ ^ 87 ≤ (2 : ℝ) ^ (-86.5 : ℝ) := by
    rw [show (-86.5 : ℝ) = 1 / 2 + -(87 : ℕ) by norm_num, rpow_add two_pos, rpow_neg zero_le_two, rpow_natCast, ← inv_pow,
      ← sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) (by positivity)
  refine le_trans ?_ (add_one_le_exp _)
  unfold slip; norm_num at a ⊢; linarith

theorem corner_up {x : (ℝ × ℝ) × ℝ} (hx : InRange x) (a : 2⁻¹ ^ 11 - x.1.1 < 1 / 2 ^ 36) (b : 2⁻¹ ^ 11 - x.1.2 < 1 / 2 ^ 36)
    (c : x.2 < 1 / 2 ^ 36) : ¬ Inner (wordsOf_scorecoins x) := fun n => n.1 (by
  obtain ⟨⟨-, a'⟩, ⟨-, b'⟩, c', -⟩ := hx
  simp only [wordsOf_scorecoins, Prod.mk.injEq, top_iff, Set.mem_Ico]
  norm_num at a b c a' b' ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, c', c⟩)

theorem corner_down {x : (ℝ × ℝ) × ℝ} (hx : InRange x) (a : x.1.1 + 2⁻¹ ^ 11 < 1 / 2 ^ 36) (b : x.1.2 + 2⁻¹ ^ 11 < 1 / 2 ^ 36)
    (c : 1 - x.2 < 1 / 2 ^ 36) : ¬ Inner (wordsOf_scorecoins x) := fun n => n.2 (by
  obtain ⟨⟨a', -⟩, ⟨b', -⟩, -, c'⟩ := hx
  simp only [wordsOf_scorecoins, Prod.mk.injEq, top_iff, Set.mem_Ico]
  norm_num at a b c a' b' ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, c'⟩)

theorem three_values {θ θ' : ℝ} {k : ℤ} (h : k - 0.6 ≤ θ / delta - offset) (h' : θ' / delta - offset ≤ k + 0.6) {x : (ℝ × ℝ) × ℝ}
    (hx : InRange x) : k - 1 ≤ score θ x ∧ score θ' x ≤ k + 1 := by
  obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c⟩ := hx
  norm_num at a a' b b'
  constructor <;> by_contra n
  · have := (toGrid_lt c _).1 (not_le.1 n); have l := ramp_fall.le ((k - 1 : ℤ) - (θ / delta + nu x.1))
    rw [max_eq_right (by rw [nu]; push_cast; linarith)] at l; linarith [c.2]
  · have := (lt_toGrid c _).1 (not_le.1 n); have l := ramp_rise.le (θ' / delta + nu x.1 - (k + 1 : ℤ))
    rw [max_eq_right (by rw [nu]; push_cast; linarith)] at l; linarith [c.1]

theorem chi_sum {t a b z : ℝ} (hz : 0 ≤ z) (a1 : a ≤ 1.525 * 2 ^ 20 * z * max (t + 2⁻¹ ^ 10) 0) (a2 : a * (t + 2⁻¹ ^ 10) ≤ 9.15 * z)
    (b1 : b ≤ 1.525 * 2 ^ 20 * z * max (-t + 2⁻¹ ^ 10) 0) (b2 : b * (-t + 2⁻¹ ^ 10) ≤ 9.15 * z) : a + b ≤ 4700 * z := by
  rcases le_total t (2⁻¹ ^ 10) with c | c <;> rcases le_total (-t) (2⁻¹ ^ 10) with d | d
  · rw [max_eq_left (by linarith)] at a1 b1; norm_num at *; nlinarith
  · rw [max_eq_right (by linarith), mul_zero] at a1; norm_num at *
    rcases le_total b 0 with e | e <;> nlinarith
  · rw [max_eq_right (by linarith), mul_zero] at b1; norm_num at *
    rcases le_total a 0 with e | e <;> nlinarith
  · norm_num at c d; linarith

theorem middle {t E E1 E2 : ℝ} (h : |t| ≤ 1 / 2) (s : E + E1 + E2 = 1) (l1 : E1 ≤ 1.003 * max (t + 2⁻¹ ^ 10) 0)
    (l2 : E2 ≤ 1.003 * max (-t + 2⁻¹ ^ 10) 0) : 0.49 ≤ E := by
  have := abs_le.1 h
  rcases le_total (t + 2⁻¹ ^ 10) 0 with a | a <;> rcases le_total (-t + 2⁻¹ ^ 10) 0 with b | b <;>
    simp only [max_eq_left, max_eq_right, a, b] at l1 l2 <;> norm_num at * <;> linarith

theorem middle_cell {A E b p : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (E0 : 0.49 ≤ E) (E1 : E ≤ 1) (p0 : 0 ≤ p) (p1 : p ≤ 2⁻¹ ^ 87)
    (h : |A - (E - b)| ≤ 6.04 * slip) : (A / (1 - p)) ^ (16383 + 1) / E ^ 16383 ≤ E + ((16383 : ℕ) + 1) * (A / (1 - p) - E) +
      ((16383 : ℕ) + 1) * b + 0.513 * ((16383 : ℕ) + 1) ^ 2 * (157 * slip ^ 2) := by
  have sp : 0 < slip := by unfold slip; positivity
  have ss : slip ≤ 1 / 10 ^ 6 := by unfold slip; norm_num
  have ps : p ≤ slip / 1000 := p1.trans (by unfold slip; norm_num)
  have q : 0 < 1 - p := by linarith
  have h := abs_le.1 h
  have k := mul_le_mul_of_nonneg_left E0 sp.le
  refine (cell_ramp (n := 16383) (r := 12.5 * slip) (by linarith) (div_nonneg hA q.le) hb (by positivity) (by unfold slip; norm_num)
    ?_ (le_trans (by linarith) (le_div_self hA q (by linarith)))).trans ?_
  · rw [div_le_iff₀ q]
    have : p * (E + 12.5 * slip * E) ≤ slip / 1000 * 2 := mul_le_mul ps (by nlinarith) (by positivity) (by positivity)
    linarith
  · have : (12.5 * slip) ^ 2 * E ≤ 157 * slip ^ 2 := by nlinarith [sq_nonneg slip]
    gcongr

theorem scorePrice : ScorePrice := by
  intro X θ h
  set K : Set ((ℝ × ℝ) × ℝ) := {x | Inner (wordsOf_scorecoins x)}
  let sc (x : (ℝ × ℝ) × ℝ) : ℤ := Squares.scored X (wordsOf_scorecoins x).1 (wordsOf_scorecoins x).2.1 (wordsOf_scorecoins x).2.2
  have msc : Measurable sc := (Measurable.of_discrete (f := fun u : ℤ × ℤ × ℤ => Squares.scored X u.1 u.2.1 u.2.2)).comp
    measurable_wordsOf
  have mK : MeasurableSet K := measurable_wordsOf (MeasurableSet.of_discrete (s := {u | Inner u}))
  have mex := measurable_score_right
  set p := coins.real Kᶜ
  have p0 : 0 ≤ p := measureReal_nonneg
  have p1 : p ≤ 2⁻¹ ^ 87 := dropped_le
  have pK : coins.real K = 1 - p := by have := measureReal_add_measureReal_compl (μ := coins) mK; rw [probReal_univ] at this; linarith
  have q : (0 : ℝ) < 1 - p := by linarith [show (2⁻¹ : ℝ) ^ 87 < 1 by norm_num]
  have d := delta_pos
  have sp : 0 < slip := by unfold slip; positivity
  have ss : slip ≤ 1 / 10 ^ 6 := by unfold slip; norm_num
  have hA : ∀ n, dithered X n = .ofReal (coins.real ({x | sc x = n} ∩ K) / (1 - p)) := fun n => by
    have cK : coins K = .ofReal (1 - p) := by rw [← pK, ofReal_measureReal]
    rw [ENNReal.ofReal_div_of_pos q, ofReal_measureReal, div_eq_mul_inv, ← cK]
    refine (given_map_apply (test := Inner) ((words_law _).trans_ne (cK.trans_ne (ENNReal.ofReal_pos.2 q).ne')) _ n).trans ?_
    rw [words_law, words_law]; rfl
  have hE : ∀ n, scoreLaw θ n = .ofReal (coins.real {x | score θ x = n}) := fun n => by
    rw [← mean_ind_eq, mean_scoreLaw, ofReal_measureReal, ← lintegral_indicator_one (s := {x | score θ x = n})
      (mex θ (measurableSet_singleton n))]
    exact lintegral_congr fun x => by by_cases e : score θ x = n <;> simp [ind, e]
  set y := θ / delta - offset with hy
  set k := round y
  have t := abs_le.1 (abs_sub_round y)
  have up : (θ + delta * slip) / delta = y + offset + slip := by rw [add_div, mul_div_cancel_left₀ _ d.ne', hy]; ring
  have dn : (θ - delta * slip) / delta = y + offset - slip := by rw [sub_div, mul_div_cancel_left₀ _ d.ne', hy]; ring
  have order : ∀ x, score (θ - delta * slip) x ≤ sc x ∧ sc x ≤ score (θ + delta * slip) x ∧
      score (θ - delta * slip) x ≤ score θ x ∧ score θ x ≤ score (θ + delta * slip) x := fun x =>
    ⟨(sandwich h x).1, (sandwich h x).2, (rounding _).2.2.2 x _ (by nlinarith), (rounding _).2.2.2 x _ (by nlinarith)⟩
  have ends : ∀ᵐ x ∂coins, k - 1 ≤ score (θ - delta * slip) x ∧ score (θ + delta * slip) x ≤ k + 1 := ae_inRange.mono fun x hx =>
    three_values (by rw [dn]; linarith) (by rw [up]; linarith) hx
  have mlt : ∀ θ', MeasurableSet {x | k < score θ' x} := fun θ' => mex θ' (MeasurableSet.of_discrete (s := {n | k < n}))
  have mgt : ∀ θ', MeasurableSet {x | score θ' x < k} := fun θ' => mex θ' (MeasurableSet.of_discrete (s := {n | n < k}))
  obtain ⟨z1, g1, χ1, c1, c1', t1⟩ := outer (μ := coins) ramp_rise (s := y - k + 2⁻¹ ^ 10) (by norm_num; linarith)
    (S := {x | k < sc x}) (hi := {x | k < score (θ + delta * slip) x}) (mlt (θ - delta * slip)) (mlt θ) mK
    (.of_forall fun x => ⟨fun a => lt_of_lt_of_le a (order x).1, fun a => lt_of_lt_of_le a (order x).2.1,
      fun a => lt_of_lt_of_le a (order x).2.2.1, fun a => lt_of_lt_of_le a (order x).2.2.2⟩)
    (by rw [above, dn]; congr 1; ring) (above θ k) (by rw [above, up]; congr 1; ring)
    (fun s => ae_inRange.mono fun x r hx => by
      obtain ⟨⟨-, a⟩, ⟨-, b⟩, c⟩ := id r
      have w := (lt_toGrid c k).1 hx
      rw [show (θ + delta * slip) / delta + nu x.1 - k = y - k + 2⁻¹ ^ 10 + slip - (2⁻¹ ^ 11 - x.1.1) - (2⁻¹ ^ 11 - x.1.2) by
        rw [up, nu]; ring] at w
      obtain ⟨e1, e2, e3⟩ := near_end ramp_rise s (by linarith) (by linarith) (c.1.trans_lt w) w.le
      exact corner_up r e1 e2 e3) p0 p1
  obtain ⟨z2, g2, χ2, c2, c2', t2⟩ := outer (μ := coins) ramp_fall (s := k - y + 2⁻¹ ^ 10) (by norm_num; linarith)
    (S := {x | sc x < k}) (hi := {x | score (θ - delta * slip) x < k}) (mgt (θ + delta * slip)) (mgt θ) mK
    (.of_forall fun x => ⟨fun a => lt_of_le_of_lt (order x).2.1 a, fun a => lt_of_le_of_lt (order x).1 a,
      fun a => lt_of_le_of_lt (order x).2.2.2 a, fun a => lt_of_le_of_lt (order x).2.2.1 a⟩)
    (by rw [below, up]; congr 1; ring) (below θ k) (by rw [below, dn]; congr 1; ring)
    (fun s => ae_inRange.mono fun x r hx => by
      obtain ⟨⟨a, -⟩, ⟨b, -⟩, c⟩ := id r
      have w := (toGrid_lt c k).1 hx
      rw [show k - ((θ - delta * slip) / delta + nu x.1) = k - y + 2⁻¹ ^ 10 + slip - (x.1.1 + 2⁻¹ ^ 11) - (x.1.2 + 2⁻¹ ^ 11) by
        rw [dn, nu]; ring] at w
      obtain ⟨e1, e2, e3⟩ := near_end ramp_fall s (by linarith) (by linarith) ((sub_pos.2 c.2).trans_le w) w
      exact corner_down r e1 e2 e3) p0 p1
  have s1 := split_three (μ := coins) msc k K
  have s2 := split_three (μ := coins) (mex θ) k K
  have s3 := split_three (μ := coins) (mex θ) k Kᶜ
  have i0 := measureReal_inter_add_sdiff (μ := coins) (s := {x | score θ x = k}) mK
  have i1 := measureReal_inter_add_sdiff (μ := coins) (s := {x | k < score θ x}) mK
  have i2 := measureReal_inter_add_sdiff (μ := coins) (s := {x | score θ x < k}) mK
  have l1 := (above θ k).trans_le (ramp_rise.tail_le _); have l2 := (below θ k).trans_le (ramp_fall.tail_le _)
  simp only [← Set.diff_eq] at s3
  rw [pK] at s1 s2
  have g1 := abs_le.1 g1; have g2 := abs_le.1 g2
  have sum : coins.real {x | score θ x = k} + coins.real {x | k < score θ x} + coins.real {x | score θ x < k} = 1 := by linarith
  rw [← hy] at l1 l2
  rw [← neg_sub y] at l2 c2 c2'
  have mid := middle (abs_sub_round y) sum l1 l2
  have t0 := middle_cell (A := coins.real ({x | sc x = k} ∩ K)) (b := coins.real ({x | score θ x = k} \ K)) measureReal_nonneg
    measureReal_nonneg mid measureReal_le_one p0 p1 (abs_le.2 ⟨by linarith, by linarith⟩)
  have chi := chi_sum (sq_nonneg slip) c1 c1' c2 c2'
  have cellA : ∀ {n : ℤ} {U : Set ((ℝ × ℝ) × ℝ)} {f : (ℝ × ℝ) × ℝ → ℤ} (L : Set _), (∀ᵐ x ∂coins, f x = n ↔ x ∈ U) →
      coins.real ({x | f x = n} ∩ L) = coins.real (U ∩ L) := fun L e =>
    le_antisymm (real_le_of_ae (e.mono fun _ a b => ⟨a.1 b.1, b.2⟩)) (real_le_of_ae (e.mono fun _ a b => ⟨a.2 b.1, b.2⟩))
  have A1 := cellA (f := sc) (n := k + 1) (U := {x | k < sc x}) K (ends.mono fun x e => by
    have := order x; simp only [Set.mem_setOf_eq]; omega)
  have A2 := cellA (f := sc) (n := k - 1) (U := {x | sc x < k}) K (ends.mono fun x e => by
    have := order x; simp only [Set.mem_setOf_eq]; omega)
  have E1 := cellA (f := score θ) (n := k + 1) (U := {x | k < score θ x}) Set.univ (ends.mono fun x e => by
    have := order x; simp only [Set.mem_setOf_eq]; omega)
  have E2 := cellA (f := score θ) (n := k - 1) (U := {x | score θ x < k}) Set.univ (ends.mono fun x e => by
    have := order x; simp only [Set.mem_setOf_eq]; omega)
  rw [Set.inter_univ, Set.inter_univ] at E1 E2
  have nn : ∀ U : Set ((ℝ × ℝ) × ℝ), 0 ≤ coins.real U / (1 - p) := fun U => div_nonneg measureReal_nonneg q.le
  have pos : ∀ U V : Set ((ℝ × ℝ) × ℝ), 0 ≤ (coins.real U / (1 - p)) ^ (16383 + 1) / coins.real V ^ 16383 := fun U V =>
    div_nonneg (pow_nonneg (nn U) _) (pow_nonneg measureReal_nonneg _)
  rw [renyi, tsum_eq_sum (s := {k, k + 1, k - 1}) fun n hn => by
    rw [hA, cellA (U := ∅) K (ends.mono fun x e => by
      have := order x; simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_empty_iff_false, iff_false] at hn ⊢; omega),
      Set.empty_inter, measureReal_empty, zero_div, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num), ENNReal.zero_div],
    Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
  simp only [hA, hE, A1, A2, E1, E2]
  rw [term_le (nn _) measureReal_nonneg fun z => by linarith, term_le (nn _) measureReal_nonneg fun z => by rw [z1 z, zero_div],
    term_le (nn _) measureReal_nonneg fun z => by rw [z2 z, zero_div], ← ENNReal.ofReal_add (pos _ _) (pos _ _),
    ← ENNReal.ofReal_add (pos _ _) (add_nonneg (pos _ _) (pos _ _))]
  refine ENNReal.ofReal_le_ofReal ((add_le_add t0 (add_le_add t1 t2)).trans (le_trans ?_ budget))
  have one : coins.real ({x | sc x = k} ∩ K) / (1 - p) + coins.real ({x | k < sc x} ∩ K) / (1 - p) +
      coins.real ({x | sc x < k} ∩ K) / (1 - p) = 1 := by rw [← add_div, ← add_div, s1, div_self q.ne']
  push_cast; linarith [sq_nonneg slip]

end Pingo.Scores.Fixed
