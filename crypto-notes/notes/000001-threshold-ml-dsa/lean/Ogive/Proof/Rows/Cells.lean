import Ogive.Proof.Rows.NormalRun
import Ogive.Proof.Integers.Logs
import Ogive.Proof.Plan.Fit
/-! # One cell of a row, by intervals -/
noncomputable section
namespace Ogive.Ints.Normal
open Real
open RimeCapped.Num

/-- Passes on bounds on the exponential at each point near x. -/
def withExp (x : ℚ) (k : ℚ → ℚ → Bool) : Bool :=
  decide (-100 ≤ x ∧ x ≤ 100) && fix (expDown (x - 1 / 2 ^ 300)) fun lo => fix (expUp (x + 1 / 2 ^ 300)) fun hi => k lo hi
theorem withExp_spec {x : ℚ} {k : ℚ → ℚ → Bool} (h : withExp x k = true) :
    ∃ lo hi : ℚ, k lo hi = true ∧ (0 : ℝ) ≤ lo ∧ ∀ z : ℝ, |z - x| ≤ 1 / 2 ^ 300 → lo ≤ exp z ∧ exp z ≤ hi := by
  simp only [withExp, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have c : ((1 / 2 ^ 300 : ℚ) : ℝ) = 1 / 2 ^ 300 := by simp only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  have s : (1 / 2 ^ 300 : ℚ) ≤ 1 := by decide +kernel
  generalize (1 / 2 ^ 300 : ℚ) = e at *
  rw [← c]
  have l : -(x - e) < 2 ^ 64 := by linarith [h.1.1]
  refine ⟨_, _, h.2, ?_, fun z hz => ⟨(expDown_le l).trans (exp_le_exp.2 ?_), exp_le_of_le ?_ (by linarith [h.1.2])⟩⟩
  · rw [expDown, Rat.cast_inv]; exact inv_nonneg.2 ((exp_pos _).le.trans (exp_le_expUp l))
  · push_cast; linarith [(abs_le.1 hz).1]
  · push_cast; linarith [(abs_le.1 hz).2]

/-- Rational numbers for u₁, B and Λ/3, and bounds on ϱ and on √(2π) (1 - ϱ). -/
structure Data where (u B L rL rU cL cU : ℚ)
def factor (ρ : Row) : ℝ := √(2 * π) * (1 - ρ.ϱ)
structure Data.For (d : Data) (ρ : Row) : Prop where
  step : |ρ.u₁ - d.u| ≤ 1 / 2 ^ 328
  (bound : ρ.B = d.B) (level : ρ.Λ / 3 = d.L) (wide : 1 / 20 ≤ ρ.B)
  ratio : (0 : ℝ) ≤ d.rL ∧ d.rL ≤ ρ.ϱ ∧ ρ.ϱ ≤ d.rU
  factor : d.cL ≤ factor ρ ∧ factor ρ ≤ d.cU
def Data.edge (d : Data) (k : ℤ) : ℚ := (k * d.u - (d.L + d.B ^ 2 / 2)) / d.B

theorem step_pos (ρ : Row) : 0 < ρ.u₁ := div_pos (log_pos one_lt_two) (by positivity)
theorem ratio_lt (ρ : Row) : ρ.ϱ < 1 := exp_lt_one_iff.2 (neg_neg_of_pos (step_pos ρ))
theorem factor_pos (ρ : Row) : 0 < factor ρ := mul_pos (by positivity) (sub_pos.2 (ratio_lt ρ))
theorem steps_near {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} (hk : k.natAbs ≤ 100) : |k * ρ.u₁ - k * d.u| ≤ 1 / 2 ^ 320 := by
  have a : |(k : ℝ)| ≤ 100 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hk
  have b : (100 : ℝ) * (1 / 2 ^ 328) ≤ 1 / 2 ^ 320 := by
    have : (100 : ℚ) * (1 / 2 ^ 328) ≤ 1 / 2 ^ 320 := by decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul a h.step (abs_nonneg _) (by norm_num)).trans b
theorem edge_near {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} (hk : k.natAbs ≤ 100) : |edge ρ k - d.edge k| ≤ 1 / 2 ^ 305 := by
  have p : 0 < ρ.B := lt_of_lt_of_le (by norm_num) h.wide
  have b : (1 : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 305 * (1 / 20) := by
    have : (1 : ℚ) / 2 ^ 320 ≤ 1 / 2 ^ 305 * (1 / 20) := by decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
  have e : edge ρ k - d.edge k = (k * ρ.u₁ - k * d.u) / ρ.B := by
    simp only [edge, Data.edge, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat, ← h.bound, ← h.level]
    ring
  rw [e, abs_div, abs_of_pos p, div_le_iff₀ p]
  exact (steps_near h hk).trans (b.trans (mul_le_mul_of_nonneg_left h.wide (by positivity)))

section
variable (ρ : Row) (k : ℤ)
/-- The areas over the cell k and over the cell moved by B, and the weight of the second. -/
def plain : ℝ := area (edge ρ (k + 1)) - area (edge ρ k)
def moved : ℝ := area (edge ρ (k + 1) + ρ.B) - area (edge ρ k + ρ.B)
def tilt : ℝ := exp (k * ρ.u₁ - ρ.Λ / 3)
/-- What stays in the cell and what leaves it, times the factor. -/
def stays : ℝ := tilt ρ k * moved ρ k - ρ.ϱ * plain ρ k
def leaves : ℝ := plain ρ k - tilt ρ k * moved ρ k
end
theorem cell_eq (a b : ℝ) : cell a b = (area b - area a) / √(2 * π) := by rw [cell, area_sub, intervalIntegral.integral_div]
theorem mass_eq (c : Closed) (ρ : Row) (h : 0 < ρ.bnd) (k : ℤ) : mass ρ k = (stays ρ k + leaves ρ (k - 1)) / factor ρ := by
  have r := (sub_pos.2 (ratio_lt ρ)).ne'
  have s : √(2 * π) ≠ 0 := by positivity
  simp only [c ρ h k, stay, cell_eq, stays, leaves, plain, moved, tilt, factor, sub_add_cancel]
  field_simp
  ring
theorem edge_mono {ρ : Row} (h : 0 < ρ.B) (k : ℤ) : edge ρ k ≤ edge ρ (k + 1) := by
  have := step_pos ρ
  unfold edge
  push_cast
  gcongr
  linarith

/-- The areas a and a' at the lower end of the cell k. -/
def At (ρ : Row) (k : ℤ) (a a' : ℚ) : Prop := |area (edge ρ k) - a| ≤ 1 / 2 ^ 300 ∧ |area (edge ρ k + ρ.B) - a'| ≤ 1 / 2 ^ 300
def withEnd (d : Data) (k : ℤ) (next : ℚ → ℚ → Bool) : Bool :=
  decide (k.natAbs ≤ 100) && fix (d.edge k) fun x => withArea x fun a => withArea (x + d.B) fun a' => next a a'
theorem withEnd_spec {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} {next : ℚ → ℚ → Bool} (t : withEnd d k next = true) :
    ∃ a a', next a a' = true ∧ At ρ k a a' := by
  simp only [withEnd, fix_eq, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨a, t1, ha⟩ := withArea_spec t.2
  obtain ⟨a', t2, ha'⟩ := withArea_spec t1
  refine ⟨a, a', t2, ha _ (edge_near h t.1), ha' _ ?_⟩
  rw [Rat.cast_add, ← h.bound, add_sub_add_right_eq_sub]
  exact edge_near h t.1
/-- From the areas at the lower end of the cell k to those at its upper end, with bounds on what stays and on what leaves. -/
def withCell (d : Data) (k : ℤ) (a a' : ℚ) (next : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → Bool) : Bool :=
  decide (k.natAbs ≤ 100) && withEnd d (k + 1) fun b b' => withExp (k * d.u - d.L) fun wL wU =>
    fix (b - a - 2 * (1 / 2 ^ 300)) fun dL => fix (b - a + 2 * (1 / 2 ^ 300)) fun dU =>
    fix (wL * (b' - a' - 2 * (1 / 2 ^ 300))) fun pL => fix (wU * (b' - a' + 2 * (1 / 2 ^ 300))) fun pU =>
    next b b' (pL - d.rU * dU) (pU - d.rL * dL) (dL - pU) (dU - pL)
theorem mul_mem {w x wL wU xL xU : ℝ} (h0 : 0 ≤ wL) (h1 : wL ≤ w) (h2 : w ≤ wU) (x0 : 0 ≤ x) (x1 : xL ≤ x) (x2 : x ≤ xU) :
    wL * xL ≤ w * x ∧ w * x ≤ wU * xU :=
  ⟨(mul_le_mul_of_nonneg_left x1 h0).trans (mul_le_mul_of_nonneg_right h1 x0), mul_le_mul h2 x2 x0 ((h0.trans h1).trans h2)⟩
theorem withCell_spec {d : Data} {ρ : Row} (h : d.For ρ) {k : ℤ} {a a' : ℚ} (ha : At ρ k a a') {next : ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → Bool}
    (t : withCell d k a a' next = true) : ∃ b b' sL sU tL tU, next b b' sL sU tL tU = true ∧ At ρ (k + 1) b b' ∧
      (sL ≤ stays ρ k ∧ stays ρ k ≤ sU) ∧ tL ≤ leaves ρ k ∧ leaves ρ k ≤ tU := by
  simp only [withCell, Bool.and_eq_true, decide_eq_true_eq] at t
  obtain ⟨b, b', t1, hb⟩ := withEnd_spec h t.2
  obtain ⟨wL, wU, t2, w0, hw⟩ := withExp_spec t1
  simp only [fix_eq] at t2
  have p : 0 < ρ.B := lt_of_lt_of_le (by norm_num) h.wide
  have s : (1 : ℝ) / 2 ^ 320 ≤ 1 / 2 ^ 300 := by
    have : (1 : ℚ) / 2 ^ 320 ≤ 1 / 2 ^ 300 := by decide +kernel
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 this
  obtain ⟨w1, w2⟩ := hw (k * ρ.u₁ - ρ.Λ / 3) (by
    rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast, ← h.level, sub_sub_sub_cancel_right]; exact (steps_near h t.1).trans s)
  have c : ((1 / 2 ^ 300 : ℚ) : ℝ) = 1 / 2 ^ 300 := by simp only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  refine ⟨b, b', _, _, _, _, t2, hb, ?_⟩
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  generalize (1 / 2 ^ 300 : ℚ) = e at *
  rw [← c, abs_le] at a1 a2 b1 b2
  have d1 : (b - a - 2 * e : ℝ) ≤ plain ρ k ∧ plain ρ k ≤ b - a + 2 * e := by unfold plain; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
  have d2 : (b' - a' - 2 * e : ℝ) ≤ moved ρ k ∧ moved ρ k ≤ b' - a' + 2 * e := by unfold moved; constructor <;> linarith [a2.1, a2.2, b2.1, b2.2]
  have m1 := mul_mem h.ratio.1 h.ratio.2.1 h.ratio.2.2 (area_mono (edge_mono p k)) d1.1 d1.2
  have m2 := mul_mem w0 w1 w2 (area_mono (add_le_add_left (edge_mono p k) ρ.B)) d2.1 d2.2
  change _ ≤ ρ.ϱ * plain ρ k ∧ ρ.ϱ * plain ρ k ≤ _ at m1
  change _ ≤ tilt ρ k * moved ρ k ∧ tilt ρ k * moved ρ k ≤ _ at m2
  unfold stays leaves
  push_cast
  exact ⟨⟨by linarith [m1.2, m2.1], by linarith [m1.1, m2.2]⟩, by linarith [d1.1, m2.2], by linarith [d1.2, m2.1]⟩
end Ogive.Ints.Normal
