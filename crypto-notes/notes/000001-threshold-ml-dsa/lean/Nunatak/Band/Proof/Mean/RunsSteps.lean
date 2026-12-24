import Nunatak.Band.Proof.Mean.Runs
import Common.Regularity.Proof.NumPower
/-! # Power sums from a step function

An envelope is bounded on each interval of sizes |x| by a rational number, and each bound raised to the exponent n/m is
bounded by a rational u, checked as (bound)^n ≤ u^m. The power sum at n/m is then at most 1 + 2 Σ (length of the interval) u,
since each size other than 0 belongs to two elements of the field. The check runs on rational numbers, by decide. -/
noncomputable section
namespace Nunatak.Band.Mean
open Classical Finset Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num
open scoped BigOperators

/-- The step function of a list of intervals (prev, e], each with its value u: the value of the first interval that
reaches k. -/
def stepFn : List (ℕ × ℚ) → ℕ → ℚ
  | [], _ => 0
  | (e, u) :: rest, k => if k ≤ e then u else stepFn rest k

/-- The sum of the lengths of the intervals times their values, from the start prev. -/
def stepsSum : ℕ → List (ℕ × ℚ) → ℚ
  | _, [] => 0
  | prev, (e, u) :: rest => ((e - prev : ℕ) : ℚ) * u + stepsSum e rest

/-- The check of the intervals from prev: they rise, they end at the largest size q/2 = 4,190,208, each value is at least
0, and on each interval the bound B raised to n is at most the value raised to m. -/
def stepsOk (n m : ℕ) (B : ℕ → ℕ → ℚ) : ℕ → List (ℕ × ℚ) → Bool
  | prev, [] => decide (prev = 4190208)
  | prev, (e, u) :: rest => decide (prev < e) && decide (0 ≤ B (prev + 1) e) && decide (0 ≤ u) &&
      decide (B (prev + 1) e ^ n ≤ u ^ m) && stepsOk n m B e rest

/-- The whole check, with the total T. -/
def StepsFit (n m : ℕ) (B : ℕ → ℕ → ℚ) (L : List (ℕ × ℚ)) (T : ℚ) : Bool :=
  stepsOk n m B 0 L && decide (1 + 2 * stepsSum 0 L ≤ T)

/-- Values given as whole numbers over one denominator, which a long list states more cheaply. -/
def overDen (den : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℚ) := L.map fun p => (p.1, (p.2 : ℚ) / den)

theorem stepsOk_le {n m : ℕ} {B : ℕ → ℕ → ℚ} : ∀ {prev : ℕ} {L : List (ℕ × ℚ)}, stepsOk n m B prev L = true →
    prev ≤ 4190208
  | prev, [], h => by simp only [stepsOk, decide_eq_true_eq] at h; omega
  | prev, (e, u) :: rest, h => by
      simp only [stepsOk, Bool.and_eq_true, decide_eq_true_eq] at h
      have := stepsOk_le h.2
      omega

/-- A real power of a number under a bound b is under u when b^n ≤ u^m. -/
theorem rpow_le_of_pow {y b u : ℝ} (y0 : 0 ≤ y) (yb : y ≤ b) (u0 : 0 ≤ u) {n m : ℕ} (m0 : 0 < m)
    (h : b ^ n ≤ u ^ m) : y ^ ((n : ℝ) / m) ≤ u := by
  have b0 : 0 ≤ b := y0.trans yb
  have mm : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
  calc y ^ ((n : ℝ) / m) ≤ b ^ ((n : ℝ) / m) := Real.rpow_le_rpow y0 yb (by positivity)
    _ = (b ^ n) ^ ((m : ℝ)⁻¹) := by
        rw [div_eq_mul_inv, Real.rpow_mul b0, Real.rpow_natCast]
    _ ≤ (u ^ m) ^ ((m : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg b0 _) h (by positivity)
    _ = u := by rw [← Real.rpow_natCast, ← Real.rpow_mul u0, mul_inv_cancel₀ mm, Real.rpow_one]

theorem steps_le {psi : Fq → ℝ} (p0 : ∀ x, 0 ≤ psi x) {n m : ℕ} (m0 : 0 < m) {B : ℕ → ℕ → ℚ}
    (hB : ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → psi x ≤ B a b) :
    ∀ {prev : ℕ} {L : List (ℕ × ℚ)}, stepsOk n m B prev L = true →
      (∀ x : Fq, prev < x.valMinAbs.natAbs → psi x ^ ((n : ℝ) / m) ≤ stepFn L x.valMinAbs.natAbs) ∧
      (∀ k, 0 ≤ stepFn L k) ∧ ∑ k ∈ Ioc prev 4190208, (stepFn L k : ℝ) ≤ stepsSum prev L
  | prev, [], h => by
      simp only [stepsOk, decide_eq_true_eq] at h
      subst h
      refine ⟨fun x hx => absurd (size_le x) (by omega), fun k => le_rfl, ?_⟩
      simp [stepsSum]
  | prev, (e, u) :: rest, h => by
      simp only [stepsOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      obtain ⟨i1, i2, i3⟩ := steps_le p0 m0 hB h5
      have eN := stepsOk_le h5
      refine ⟨fun x hx => ?_, fun k => ?_, ?_⟩
      · simp only [stepFn]
        split_ifs with hk
        · have := hB x (prev + 1) e (by omega) (by omega) hk
          have b4 : ((B (prev + 1) e : ℚ) : ℝ) ^ n ≤ (u : ℝ) ^ m := by exact_mod_cast h4
          exact rpow_le_of_pow (p0 x) this (by exact_mod_cast h3) m0 b4
        · exact i1 x (by omega)
      · simp only [stepFn]; split_ifs
        · exact h3
        · exact i2 k
      · rw [← sum_Ioc_consecutive _ h1.le eN]
        have e1 : ∑ k ∈ Ioc prev e, (stepFn ((e, u) :: rest) k : ℝ) = ((e - prev : ℕ) : ℝ) * u := by
          rw [sum_congr rfl fun k hk => show (stepFn ((e, u) :: rest) k : ℝ) = u by
            simp only [stepFn, if_pos (mem_Ioc.1 hk).2], sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have e2 : ∑ k ∈ Ioc e 4190208, (stepFn ((e, u) :: rest) k : ℝ) = ∑ k ∈ Ioc e 4190208, (stepFn rest k : ℝ) :=
          sum_congr rfl fun k hk => by simp only [stepFn, if_neg (not_le.2 (mem_Ioc.1 hk).1)]
        rw [e1, e2, stepsSum]
        push_cast
        linarith

/-- The power sum at n/m from a step function whose check passes. -/
theorem powerR_le_steps {psi : Fq → ℝ} (h0 : psi 0 = 1) (p0 : ∀ x, 0 ≤ psi x) {n m : ℕ} (n0 : 0 < n) (m0 : 0 < m)
    {B : ℕ → ℕ → ℚ}
    (hB : ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → psi x ≤ B a b)
    {L : List (ℕ × ℚ)} {T : ℚ} (fit : StepsFit n m B L T = true) : powerR psi ((n : ℝ) / m) ≤ T := by
  simp only [StepsFit, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨i1, i2, i3⟩ := steps_le p0 m0 hB fit.1
  let f : ℕ → ℝ := fun k => if k = 0 then 1 else stepFn L k
  have f0 (k : ℕ) : 0 ≤ f k := by simp only [f]; split_ifs; exacts [zero_le_one, by exact_mod_cast i2 k]
  have r0 : (0 : ℝ) < (n : ℝ) / m := by positivity
  have pt (x : Fq) : psi x ^ ((n : ℝ) / m) ≤ f x.valMinAbs.natAbs := by
    simp only [f]
    split_ifs with hx
    · rw [size_eq_zero hx, h0, Real.one_rpow]
    · exact i1 x (by omega)
  refine ((sum_le_sum fun x _ => pt x).trans (sum_size_le q f f0)).trans ?_
  have e : ∑ k ∈ Ioc 0 (q / 2), f k = ∑ k ∈ Ioc 0 4190208, (stepFn L k : ℝ) :=
    sum_congr rfl fun k hk => by simp only [f, if_neg (show k ≠ 0 by have := (mem_Ioc.1 hk).1; omega)]
  rw [e, show f 0 = 1 from if_pos rfl]
  have := fit.2
  have c : ((1 + 2 * stepsSum 0 L : ℚ) : ℝ) ≤ T := by exact_mod_cast this
  push_cast at c
  linarith

end Nunatak.Band.Mean
