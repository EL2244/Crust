import FiniteOracleProbability

/-! Adaptive tail bound used in the sorted-tree bound: t adaptive queries, each flips with
probability ≤ p given the past; at least m flip with probability ≤ C(t,m) p^m ≤ (e t p / m)^m. -/
open Finset BigOperators
namespace FiniteOracles
variable {An : Type} [Fintype An] [Nonempty An] {p : ℝ}

inductive Run (An : Type) [Fintype An] (p : ℝ) : ℕ → Type
  | stop {t} : Run An p t
  | ask {t} (bad : An → Prop) (h : 𝔼 a, χ (bad a) ≤ p) (k : An → Run An p t) : Run An p (t+1)

/-- Pr[at least m flips] -/
noncomputable def Run.ge : {t : ℕ} → Run An p t → ℕ → ℝ
  | _, _, 0 => 1
  | _, .stop, _+1 => 0
  | _, .ask bad _ k, m+1 => 𝔼 a, (χ (bad a) * (k a).ge m + χ (¬ bad a) * (k a).ge (m+1))

theorem Run.ge_le (p0 : 0 ≤ p) {t} (A : Run An p t) : ∀ m, A.ge m ≤ t.choose m * p ^ m := by
  induction A with
  | stop => rintro (_ | m) <;> simp only [Run.ge] <;> first | simp; done | positivity
  | @ask t bad h k ih =>
    rintro (_ | m)
    · simp [Run.ge]
    simp only [Run.ge]
    calc _ ≤ 𝔼 a, (χ (bad a) * (t.choose m * p ^ m) + t.choose (m+1) * p ^ (m+1)) :=
          expect_le_expect fun a _ => add_le_add (mul_le_mul_of_nonneg_left (ih a m) (χ_nonneg _)) (by
            by_cases hb : ¬ bad a
            · rw [χ_pos hb, one_mul]; exact ih a _
            · rw [χ_neg hb, zero_mul]; positivity)
      _ ≤ p * (t.choose m * p ^ m) + t.choose (m+1) * p ^ (m+1) := by
          rw [expect_add_distrib, ← expect_mul, Fintype.expect_const]; gcongr
      _ = _ := by rw [Nat.choose_succ_succ]; push_cast; ring

theorem Run.ge_le' (p0 : 0 ≤ p) {t} (A : Run An p t) {m : ℕ} (hm : 0 < m) :
    A.ge m ≤ (Real.exp 1 * (t * p) / m) ^ m := by
  have h1 : (t.choose m : ℝ) ≤ t ^ m / m.factorial := Nat.choose_le_pow_div m t
  have h2 := Real.pow_div_factorial_le_exp (m : ℝ) (by positivity) m
  have m0 : (0 : ℝ) < m ^ m := by positivity
  refine (A.ge_le p0 m).trans ((mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_)
  rw [div_pow, mul_pow, Real.exp_one_pow, le_div_iff₀ m0, mul_pow]
  calc _ = (m : ℝ) ^ m / m.factorial * (t ^ m * p ^ m) := by ring
    _ ≤ _ := by gcongr
/-- For p = 1, the run of t calls in which every call flips. -/
noncomputable def Run.allFlip : (t : ℕ) → Run An 1 t
  | 0 => .stop
  | t+1 => .ask (fun _ => True) (by simp [χ, Fintype.expect_const]) (fun _ => Run.allFlip t)

/-- The all-flip run of t calls has at least m flips with probability 1 for every m ≤ t. -/
theorem Run.ge_all : ∀ (t m : ℕ), m ≤ t → (Run.allFlip (An := An) t).ge m = 1
  | t, 0, _ => by cases t <;> simp [Run.ge]
  | 0, _+1, h => by omega
  | t+1, m+1, h => by
      simp [Run.allFlip, Run.ge, Run.ge_all t m (by omega), χ, Fintype.expect_const]
end FiniteOracles
#print axioms FiniteOracles.Run.ge_le'
#print axioms FiniteOracles.Run.ge_all
