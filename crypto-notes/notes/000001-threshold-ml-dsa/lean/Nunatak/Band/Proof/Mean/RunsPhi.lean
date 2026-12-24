import Nunatak.Band.Proof.Mean.RunsSteps
/-! # Power sums from a certified step function, in two passes

The expensive pass evaluates the bound B of an envelope once on each interval and compares it with a short rational value φ,
so that the envelope lies under the step function of the values φ. Each exponent n/m then needs only the cheap check
φ^n ≤ u^m on each interval, with the same intervals. -/
noncomputable section
namespace Nunatak.Band.Mean
open Classical Finset Common Common.Regularity Common.Regularity.Windows Common.Regularity.Num
open scoped BigOperators

/-- The check of the values φ from prev: the intervals rise, end at q/2 = 4,190,208, and B is at most φ on each. -/
def phiOk (B : ℕ → ℕ → ℚ) : ℕ → List (ℕ × ℚ) → Bool
  | prev, [] => decide (prev = 4190208)
  | prev, (e, φ) :: rest => decide (prev < e) && decide (B (prev + 1) e ≤ φ) && phiOk B e rest

def PhiFit (B : ℕ → ℕ → ℚ) (L : List (ℕ × ℚ)) : Bool := phiOk B 0 L

/-- The check of the values u for the exponent n/m, against the values φ on the same intervals. -/
def powOk (n m : ℕ) : ℕ → List (ℕ × ℚ) → List ℚ → Bool
  | prev, [], [] => decide (prev = 4190208)
  | prev, (e, φ) :: rest, u :: us => decide (prev < e) && decide (0 ≤ φ) && decide (0 ≤ u) &&
      decide (φ ^ n ≤ u ^ m) && powOk n m e rest us
  | _, _, _ => false

/-- The intervals of L with the values us. -/
def zipU (L : List (ℕ × ℚ)) (us : List ℚ) : List (ℕ × ℚ) := List.zipWith (fun p u => (p.1, u)) L us

def PowFit (n m : ℕ) (L : List (ℕ × ℚ)) (us : List ℚ) (T : ℚ) : Bool :=
  powOk n m 0 L us && decide (1 + 2 * stepsSum 0 (zipU L us) ≤ T)

/-- Values given as whole numbers over one denominator. -/
def valsOver (den : ℕ) (us : List ℕ) : List ℚ := us.map fun k => (k : ℚ) / den

theorem phiOk_le {psi : Fq → ℝ} {B : ℕ → ℕ → ℚ}
    (hB : ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → psi x ≤ B a b) :
    ∀ {prev : ℕ} {L : List (ℕ × ℚ)}, phiOk B prev L = true →
      ∀ x : Fq, prev < x.valMinAbs.natAbs → psi x ≤ stepFn L x.valMinAbs.natAbs
  | prev, [], h, x, hx => by
      simp only [phiOk, decide_eq_true_eq] at h
      exact absurd (size_le x) (by omega)
  | prev, (e, φ) :: rest, h, x, hx => by
      simp only [phiOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [stepFn]
      split_ifs with hk
      · exact (hB x (prev + 1) e (by omega) (by omega) hk).trans (by exact_mod_cast h2)
      · exact phiOk_le hB h3 x (by omega)

/-- The expensive pass: the envelope lies under the step function of the values φ. -/
theorem le_phi {psi : Fq → ℝ} {B : ℕ → ℕ → ℚ}
    (hB : ∀ x : Fq, ∀ a b : ℕ, 0 < a → a ≤ x.valMinAbs.natAbs → x.valMinAbs.natAbs ≤ b → psi x ≤ B a b)
    {L : List (ℕ × ℚ)} (fit : PhiFit B L = true) (x : Fq) (hx : x ≠ 0) : psi x ≤ stepFn L x.valMinAbs.natAbs :=
  phiOk_le hB fit x (Nat.pos_of_ne_zero fun h => hx (size_eq_zero h))

theorem powOk_le {n m : ℕ} : ∀ {prev : ℕ} {L : List (ℕ × ℚ)} {us : List ℚ}, powOk n m prev L us = true →
    prev ≤ 4190208
  | prev, [], [], h => by simp only [powOk, decide_eq_true_eq] at h; omega
  | prev, (e, φ) :: rest, u :: us, h => by
      simp only [powOk, Bool.and_eq_true, decide_eq_true_eq] at h
      have := powOk_le h.2
      omega
  | prev, [], _ :: _, h => by simp [powOk] at h
  | prev, _ :: _, [], h => by simp [powOk] at h

theorem pow_steps_le {psi : Fq → ℝ} (p0 : ∀ x, 0 ≤ psi x) {n m : ℕ} (m0 : 0 < m) :
    ∀ {prev : ℕ} {L : List (ℕ × ℚ)} {us : List ℚ}, powOk n m prev L us = true →
      (∀ x : Fq, prev < x.valMinAbs.natAbs → psi x ≤ stepFn L x.valMinAbs.natAbs) →
      (∀ x : Fq, prev < x.valMinAbs.natAbs → psi x ^ ((n : ℝ) / m) ≤ stepFn (zipU L us) x.valMinAbs.natAbs) ∧
      (∀ k, 0 ≤ stepFn (zipU L us) k) ∧ ∑ k ∈ Ioc prev 4190208, (stepFn (zipU L us) k : ℝ) ≤ stepsSum prev (zipU L us)
  | prev, [], [], h, _ => by
      simp only [powOk, decide_eq_true_eq] at h
      subst h
      refine ⟨fun x hx => absurd (size_le x) (by omega), fun k => le_rfl, ?_⟩
      simp [zipU, stepsSum]
  | prev, [], _ :: _, h, _ => by simp [powOk] at h
  | prev, _ :: _, [], h, _ => by simp [powOk] at h
  | prev, (e, φ) :: rest, u :: us, h, hφ => by
      simp only [powOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
      have hφ' : ∀ x : Fq, e < x.valMinAbs.natAbs → psi x ≤ stepFn rest x.valMinAbs.natAbs := fun x hx => by
        have := hφ x (by omega)
        simpa only [stepFn, if_neg (not_le.2 hx)] using this
      obtain ⟨i1, i2, i3⟩ := pow_steps_le p0 m0 h5 hφ'
      have eN := powOk_le h5
      have z : zipU ((e, φ) :: rest) (u :: us) = (e, u) :: zipU rest us := rfl
      rw [z]
      refine ⟨fun x hx => ?_, fun k => ?_, ?_⟩
      · simp only [stepFn]
        split_ifs with hk
        · have le := hφ x hx
          simp only [stepFn, if_pos hk] at le
          have b4 : ((φ : ℚ) : ℝ) ^ n ≤ (u : ℝ) ^ m := by exact_mod_cast h4
          exact rpow_le_of_pow (p0 x) le (by exact_mod_cast h3) m0 b4
        · exact i1 x (by omega)
      · simp only [stepFn]; split_ifs
        · exact h3
        · exact i2 k
      · rw [← sum_Ioc_consecutive _ h1.le eN]
        have e1 : ∑ k ∈ Ioc prev e, (stepFn ((e, u) :: zipU rest us) k : ℝ) = ((e - prev : ℕ) : ℝ) * u := by
          rw [sum_congr rfl fun k hk => show (stepFn ((e, u) :: zipU rest us) k : ℝ) = u by
            simp only [stepFn, if_pos (mem_Ioc.1 hk).2], sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have e2 : ∑ k ∈ Ioc e 4190208, (stepFn ((e, u) :: zipU rest us) k : ℝ) =
            ∑ k ∈ Ioc e 4190208, (stepFn (zipU rest us) k : ℝ) :=
          sum_congr rfl fun k hk => by simp only [stepFn, if_neg (not_le.2 (mem_Ioc.1 hk).1)]
        rw [e1, e2, stepsSum]
        push_cast
        linarith

/-- The cheap pass: the power sum at n/m from the values u, given the step function of the values φ. -/
theorem powerR_le_pow {psi : Fq → ℝ} (h0 : psi 0 = 1) (p0 : ∀ x, 0 ≤ psi x) {n m : ℕ} (m0 : 0 < m)
    {L : List (ℕ × ℚ)} (hφ : ∀ x : Fq, x ≠ 0 → psi x ≤ stepFn L x.valMinAbs.natAbs) {us : List ℚ} {T : ℚ}
    (fit : PowFit n m L us T = true) : powerR psi ((n : ℝ) / m) ≤ T := by
  simp only [PowFit, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨i1, i2, i3⟩ := pow_steps_le p0 m0 fit.1 fun x hx => hφ x fun h => by simp [h] at hx
  let f : ℕ → ℝ := fun k => if k = 0 then 1 else stepFn (zipU L us) k
  have f0 (k : ℕ) : 0 ≤ f k := by simp only [f]; split_ifs; exacts [zero_le_one, by exact_mod_cast i2 k]
  have pt (x : Fq) : psi x ^ ((n : ℝ) / m) ≤ f x.valMinAbs.natAbs := by
    simp only [f]
    split_ifs with hx
    · rw [size_eq_zero hx, h0, Real.one_rpow]
    · exact i1 x (by omega)
  refine ((sum_le_sum fun x _ => pt x).trans (sum_size_le q f f0)).trans ?_
  have e : ∑ k ∈ Ioc 0 (q / 2), f k = ∑ k ∈ Ioc 0 4190208, (stepFn (zipU L us) k : ℝ) :=
    sum_congr rfl fun k hk => by simp only [f, if_neg (show k ≠ 0 by have := (mem_Ioc.1 hk).1; omega)]
  rw [e, show f 0 = 1 from if_pos rfl]
  have c : ((1 + 2 * stepsSum 0 (zipU L us) : ℚ) : ℝ) ≤ T := by exact_mod_cast fit.2
  push_cast at c
  linarith

end Nunatak.Band.Mean
