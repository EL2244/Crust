import Ml87.Glaze.Centred.Game.Proof.Fixed.EndsApart
import Ml87.Glaze.Centred.Game.Proof.Fixed.RadiusLevel
import Glaze.Game.Proof.Fixed.RadiusCount
-- A copy of `Glaze.Centred.Game.Proof.Fixed.RadiusCell` at the constants of ML-DSA-87.
/-! # The radii of a shell with one rounding, and the words that give it -/
noncomputable section
namespace Glaze.Game.Fixed.Radius
open MeasureTheory Real Prem Finset Classical
variable {s : ℕ} {k : ℤ}

def cellOf (r : ℝ) : ℤ := round (2 ^ 10 * r)
/-- The point at which the rounding steps up to `k`. -/
def step (k : ℤ) : ℝ := (k - 1 / 2) / 2 ^ 10
def lo (s : ℕ) (k : ℤ) : ℝ := max (endAt s) (step k)
def hi (s : ℕ) (k : ℤ) : ℝ := min (endAt (s + 1)) (step (k + 1))
/-- The cell meets the shell. -/
def Live (s : ℕ) (k : ℤ) : Prop := step k < endAt (s + 1) ∧ endAt s < step (k + 1)
/-- The cell meets `[12, 21]`. -/
def Mid (k : ℤ) : Prop := 12288 ≤ k ∧ k ≤ 21504
def mass (s : ℕ) (k : ℤ) : ℝ := level s (hi s k) - level s (lo s k)
/-- The relative error of the chance of a rounding. -/
def slack (s : ℕ) (k : ℤ) : ℝ := if Live s k then (if Mid k then 2.03 else 49) * 2⁻¹ ^ 64 / (hi s k - lo s k) else 0

theorem measurable_cellOf : Measurable cellOf := by
  unfold cellOf; simp only [round_eq]; exact Measurable.floor (by fun_prop)
theorem cellOf_eq {r : ℝ} : cellOf r = k ↔ step k ≤ r ∧ r < step (k + 1) := by
  rw [cellOf, round_eq, Int.floor_eq_iff, step, step]
  push_cast
  constructor <;> exact fun h => ⟨by linarith [h.1], by linarith [h.2]⟩
theorem step_succ (k : ℤ) : step (k + 1) = step k + 2⁻¹ ^ 10 := by rw [step, step]; push_cast; ring
theorem step_apart (h : s ≤ 63) (k : ℤ) : endAt s + 2⁻¹ ^ 18 ≤ step k ∨ step k + 2⁻¹ ^ 18 ≤ endAt s := by
  have := le_abs.1 (endsApart s h (k - 1))
  rw [step]
  push_cast at this
  exact this.symm.imp (fun c => by linarith) fun c => by linarith
theorem mid_of_mem {r : ℝ} (h : r ∈ Set.Icc (12 : ℝ) 21) : Mid (cellOf r) := by
  obtain ⟨a, b⟩ := (cellOf_eq (r := r)).1 rfl
  rw [step] at a b
  push_cast at b
  exact ⟨Int.le_of_sub_one_lt (by exact_mod_cast (show (12288 - 1 : ℝ) < cellOf r by linarith [h.1])),
    Int.le_of_lt_add_one (by exact_mod_cast (show (cellOf r : ℝ) < 21504 + 1 by linarith [h.2]))⟩
theorem mem_cell {r : ℝ} : r ∈ Set.Ico (lo s k) (hi s k) ↔ r ∈ Set.Ico (endAt s) (endAt (s + 1)) ∧ cellOf r = k := by
  simp only [lo, hi, Set.mem_Ico, max_le_iff, lt_min_iff, cellOf_eq]; tauto
theorem live_of_mem {r : ℝ} (h : r ∈ Set.Ico (endAt s) (endAt (s + 1))) : Live s (cellOf r) :=
  have := (cellOf_eq (r := r)).1 rfl
  ⟨this.1.trans_lt h.2, h.1.trans_lt this.2⟩
theorem live_of_near (h : s < 63) {x r : ℝ} (a : endAt s ≤ x) (b : x ≤ endAt (s + 1)) (d : |r - x| ≤ 2⁻¹ ^ 64) : Live s (cellOf r) := by
  obtain ⟨p, q⟩ := (cellOf_eq (r := r)).1 rfl
  obtain ⟨d1, d2⟩ := abs_le.1 d
  constructor
  · rcases step_apart (s := s + 1) h (cellOf r) with c | c <;> linarith
  · rcases step_apart h.le (cellOf r + 1) with c | c <;> linarith

theorem length_mem (h : s < 63) (l : Live s k) : 2⁻¹ ^ 18 ≤ hi s k - lo s k ∧
    (hi s k - lo s k = 2⁻¹ ^ 10 ∨ k = cellOf (endAt s) ∨ k = cellOf (endAt (s + 1))) := by
  obtain ⟨a, b⟩ := l
  have a' := (step_apart (s := s + 1) h k).resolve_left fun c => by norm_num at c; linarith
  have b' := (step_apart h.le (k + 1)).resolve_right fun c => by norm_num at c; linarith
  have e := step_succ k
  have f := ends_far h
  have n : (2⁻¹ : ℝ) ^ 18 ≤ 2⁻¹ ^ 10 := by norm_num
  rw [lo, hi]
  rcases le_total (endAt s) (step k) with c | c <;> rcases lt_or_ge (endAt (s + 1)) (step (k + 1)) with d | d
  · rw [max_eq_right c, min_eq_left d.le]; exact ⟨by linarith, .inr (.inr (cellOf_eq.2 ⟨a.le, d⟩).symm)⟩
  · rw [max_eq_right c, min_eq_right d]; exact ⟨by linarith, .inl (by linarith)⟩
  · rw [max_eq_left c, min_eq_left d.le]; exact ⟨by linarith, .inr (.inr (cellOf_eq.2 ⟨a.le, d⟩).symm)⟩
  · rw [max_eq_left c, min_eq_right d]; exact ⟨by linarith, .inr (.inl (cellOf_eq.2 ⟨c, b⟩).symm)⟩

theorem level_ends (h : s < 63) (k : ℤ) : 0 ≤ level s (lo s k) ∧ level s (hi s k) ≤ 1 :=
  ⟨(level_low s).ge.trans (level_mono h (le_max_left ..)), (level_mono h (min_le_left ..)).trans_eq (level_high h)⟩

/-- The words with one rounding have nearly the chance of the cell, and an even spread over the cell moves them little. -/
theorem cell (h : s < 63) (l : Live s k) {N : ℕ} (hN : (N : ℝ) = 2 ^ 128) {x rad : Fin N → ℝ} (x0 : ∀ u, 0 ≤ x u)
    (hx : ∀ u, level s (x u) = u.val / 2 ^ 128) (near : ∀ u, |rad u - x u| ≤ 2⁻¹ ^ 64) {U : Finset (Fin N)}
    (hU : ∀ u, u ∈ U ↔ cellOf (rad u) = k) :
    0 < mass s k ∧ mass s k ≤ 132 * (hi s k - lo s k) ∧ 0 < #U ∧ |#U / 2 ^ 128 - mass s k| ≤ slack s k * mass s k ∧
      ∀ u ∈ U, ∀ r ∈ Set.Ico (lo s k) (hi s k), ∀ A : ℝ, rank U u ≤ A → A ≤ rank U u + 1 →
        level s r = level s (lo s k) + A / #U * mass s k → |r - x u| ≤ if Mid k then 1.01 * 2⁻¹ ^ 64 else 2⁻¹ ^ 57 := by
  obtain ⟨len, -⟩ := length_mem h l
  obtain ⟨v0, v1⟩ := level_ends h k
  have e := step_succ k
  have la : step k ≤ lo s k := le_max_right ..
  have hb : hi s k ≤ step (k + 1) := min_le_right ..
  have a := (ends_mem h.le).1
  have b := (ends_mem (s := s + 1) h).2.1
  have l1 := l.1
  have l2 := l.2
  have mid (c : Mid k) : 11.99 ≤ step k - 2⁻¹ ^ 64 ∧ step (k + 1) + 2⁻¹ ^ 64 ≤ 21.01 := by
    have c1 : (12288 : ℝ) ≤ k := by exact_mod_cast c.1
    have c2 : (k : ℝ) ≤ 21504 := by exact_mod_cast c.2
    rw [e, step]; constructor <;> norm_num <;> linarith
  obtain ⟨m, M, m1, m2, M1, M2, sl⟩ := slope h (p := step k - 2⁻¹ ^ 64) (q := step (k + 1) + 2⁻¹ ^ 64)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have m0 : 0 < m := lt_of_lt_of_le (by norm_num) m1
  have d0 : (0 : ℝ) < 2⁻¹ ^ 64 := by positivity
  have d1 : (2⁻¹ : ℝ) ^ 64 ≤ 2⁻¹ ^ 18 := by norm_num
  have d2 : (2⁻¹ : ℝ) ^ 64 ≤ 2⁻¹ ^ 10 := by norm_num
  obtain ⟨q1, q2⟩ := sl (lo s k) (hi s k) (by linarith) (by linarith) (by linarith)
  obtain ⟨w0, w1⟩ := sl (step k - 2⁻¹ ^ 64) (step k) le_rfl (by linarith) (by linarith)
  have w2 := (sl (step k) (step k + 2⁻¹ ^ 64) (by linarith) (by linarith) (by linarith)).2
  have w3 := (sl (step (k + 1) - 2⁻¹ ^ 64) (step (k + 1)) (by linarith) (by linarith) (by linarith)).2
  have w4 := (sl (step (k + 1)) (step (k + 1) + 2⁻¹ ^ 64) (by linarith) (by linarith) le_rfl).2
  rw [sub_sub_cancel] at w0 w1 w3
  rw [add_sub_cancel_left] at w2 w4
  have M0 : m ≤ M := le_of_mul_le_mul_right (w0.trans w1) d0
  have wide := mul_le_mul_of_nonneg_left len m0.le
  have place (u) (hu : u ∈ U) : step k - 2⁻¹ ^ 64 ≤ x u ∧ x u < step (k + 1) + 2⁻¹ ^ 64 := by
    obtain ⟨c1, c2⟩ := cellOf_eq.1 ((hU u).1 hu)
    obtain ⟨n1, n2⟩ := abs_le.1 (near u)
    exact ⟨by linarith, by linarith⟩
  have val (u : Fin N) : (u.val : ℝ) = 2 ^ 128 * level s (x u) := by rw [hx]; ring
  obtain ⟨n0, n1, n2⟩ := spread (U := U) (lo := 2 ^ 128 * level s (lo s k)) (hi := 2 ^ 128 * level s (hi s k)) (e := 2 ^ 64 * M)
    (by linarith) (by linarith) (by linarith) (by linarith) (fun u hu => by
      obtain ⟨c1, c2⟩ := place u hu
      have c1 := level_mono h c1
      have c2 := level_lt h (x0 u) c2
      have u0 : (0 : ℝ) ≤ u.val := Nat.cast_nonneg _
      have u1 : (u.val : ℝ) < 2 ^ 128 := by rw [← hN]; exact_mod_cast u.2
      have := val u
      rw [lo, hi]
      constructor
      · rcases max_choice (endAt s) (step k) with c | c <;> rw [c]
        · rw [level_low]; linarith
        · linarith
      · rcases min_choice (endAt (s + 1)) (step (k + 1)) with c | c <;> rw [c]
        · rw [level_high h]; linarith
        · linarith) fun u c1 c2 => by
      have := val u
      have p1 := level_mono h la
      have p2 := level_mono h hb
      have r1 : step k + 2⁻¹ ^ 64 ≤ x u := le_of_level h (x0 u) (by linarith)
      have r2 : x u < step (k + 1) - 2⁻¹ ^ 64 := (level_mono h).reflect_lt (by linarith)
      obtain ⟨n1, n2⟩ := abs_le.1 (near u)
      exact (hU u).2 (cellOf_eq.2 ⟨by linarith, by linarith⟩)
  have len0 : 0 < hi s k - lo s k := by linarith
  rw [mass]
  refine ⟨by nlinarith, q2.trans (mul_le_mul_of_nonneg_right (by linarith) len0.le), n0, ?_, fun u hu r hr A a1 a2 eq => ?_⟩
  · rw [slack, if_pos l, div_mul_eq_mul_div, mul_div_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_div_iff₀ len0).2 q1) (by split_ifs <;> positivity))
    obtain ⟨n3, n4⟩ := abs_le.1 n1
    split_ifs with c
    · obtain ⟨m3, M3⟩ := M2 (mid c).1 (mid c).2
      rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  · have n3 := n2 u hu A a1 a2
    obtain ⟨c1, c2⟩ := place u hu
    have far : m * |r - x u| ≤ |level s r - level s (x u)| := by
      rcases le_total r (x u) with c | c
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 c), abs_sub_comm]
        exact (sl _ _ (by linarith [hr.1]) c c2.le).1.trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.2 c)]
        exact (sl _ _ c1 c (by linarith [hr.2])).1.trans (le_abs_self _)
    rw [val u, ← mul_sub, mul_left_comm, ← mul_add, ← eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)] at n3
    refine le_of_mul_le_mul_left (far.trans ?_) m0
    split_ifs with c
    · obtain ⟨m3, M3⟩ := M2 (mid c).1 (mid c).2
      linarith
    · linarith

end Glaze.Game.Fixed.Radius
