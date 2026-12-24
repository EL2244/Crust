import Mathlib

/-! Probability tools on finite uniform spaces: resampling, first-touch, Chernoff, query trees. -/
open Finset BigOperators
namespace FiniteOracles
set_option linter.unusedSectionVars false

open Classical in
noncomputable def χ (p : Prop) : ℝ := if p then 1 else 0
lemma χ_nonneg (p) : 0 ≤ χ p := by unfold χ; split_ifs <;> norm_num
lemma χ_pos {p : Prop} (h : p) : χ p = 1 := ite_eq_left h
lemma χ_neg {p : Prop} (h : ¬ p) : χ p = 0 := ite_eq_right h
lemma χ_mono {p q : Prop} (h : p → q) : χ p ≤ χ q := by
  by_cases hp : p
  · rw [χ_pos hp, χ_pos (h hp)]
  · rw [χ_neg hp]; exact χ_nonneg _
lemma χ_le {p : Prop} {a : ℝ} (h0 : 0 ≤ a) (h : p → 1 ≤ a) : χ p ≤ a := by
  by_cases hp : p
  · rw [χ_pos hp]; exact h hp
  · rwa [χ_neg hp]
lemma χ_and (p q : Prop) : χ (p ∧ q) = χ p * χ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [χ, hp, hq]
lemma sum_χ {α : Type*} [Fintype α] (S : Finset α) : ∑ a, χ (a ∈ S) = S.card := by
  rw [← sum_subset (subset_univ S) fun a _ h => χ_neg h, sum_congr rfl fun a h => χ_pos h]; simp

variable {Ω A : Type*} [Fintype Ω] [Fintype A]

lemma resample [Nonempty A] (get : Ω → A) (set : Ω → A → Ω) (h1 : ∀ ω a, get (set ω a) = a)
    (h2 : ∀ ω a, set (set ω a) (get ω) = ω) (f : Ω → ℝ) : 𝔼 ω, f ω = 𝔼 ω, 𝔼 a, f (set ω a) := by
  have hi : Function.Involutive fun p : Ω × A => (set p.1 p.2, get p.1) := fun p => by simp [h1, h2]
  have e := Fintype.expect_equiv hi.toPerm (fun p => f (set p.1 p.2)) (fun p => f p.1) fun _ => rfl
  rw [← univ_product_univ, expect_product, expect_product] at e
  simpa using e.symm

/-- first touch: an event that does not depend on a coordinate may be charged the mean over it -/
lemma touch [Nonempty A] (get : Ω → A) (set : Ω → A → Ω) (h1 : ∀ ω a, get (set ω a) = a)
    (h2 : ∀ ω a, set (set ω a) (get ω) = ω) (I : Ω → Prop) (hI : ∀ ω a, I (set ω a) ↔ I ω)
    (f w : Ω → ℝ) (h : ∀ ω, I ω → 𝔼 a, f (set ω a) ≤ w ω) :
    𝔼 ω, χ (I ω) * f ω ≤ 𝔼 ω, χ (I ω) * w ω := by
  rw [resample get set h1 h2]
  refine expect_le_expect fun ω _ => ?_
  simp only [hI, ← mul_expect]
  by_cases hω : I ω
  · simpa [χ_pos hω] using h ω hω
  · simp [χ_neg hω]

lemma expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → A → ℝ) :
    𝔼 H : ι → A, ∏ s, f s (H s) = ∏ s, 𝔼 a, f s a := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, Fintype.prod_sum]
  simp

/-- upper tail of a sum of independent indicators with mean ≤ x -/
lemma chernoff [Nonempty A] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → A → Prop) {x b : ℝ}
    (hx : 0 < x) (hb : x ≤ b) (h : ∑ s, 𝔼 a, χ (p s a) ≤ x) :
    𝔼 H : ι → A, χ (b ≤ ∑ s, χ (p s (H s))) ≤ Real.exp (-((b - x) ^ 2 / (b + x))) := by
  set d := (b - x) / x with hd
  have d0 : 0 ≤ d := div_nonneg (by linarith) hx.le
  set θ := Real.log (1 + d)
  have θ0 : 0 ≤ θ := Real.log_nonneg (by linarith)
  have e : ∀ q, Real.exp (θ * χ q) = 1 + d * χ q := fun q => by
    by_cases hq : q
    · rw [χ_pos hq, mul_one, mul_one, Real.exp_log (by linarith)]
    · simp [χ_neg hq]
  calc _ ≤ 𝔼 H : ι → A, Real.exp (-(θ * b)) * ∏ s, (1 + d * χ (p s (H s))) := by
        refine expect_le_expect fun H _ => ?_
        simp only [← e, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
        exact χ_le (Real.exp_pos _).le fun hH => Real.one_le_exp (by nlinarith)
    _ ≤ Real.exp (-(θ * b)) * Real.exp (d * x) := by
        rw [← mul_expect, expect_prod fun s a => 1 + d * χ (p s a)]
        gcongr
        refine le_trans (prod_le_prod₀ (fun s _ => expect_nonneg fun a _ => by
          have := χ_nonneg (p s a); positivity) fun s _ => ?_)
          ((Real.exp_sum univ fun s => d * 𝔼 a, χ (p s a)).ge.trans ?_)
        · rw [expect_add_distrib, ← mul_expect, Fintype.expect_const, add_comm]
          exact Real.add_one_le_exp _
        · rw [← mul_sum]; gcongr
    _ ≤ _ := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 : 2 * d / (d + 2) ≤ θ := Real.le_log_one_add_of_nonneg d0
        have hbx : 0 < b + x := by linarith
        have h2 : 2 * d / (d + 2) = 2 * (b - x) / (b + x) := by
          rw [div_eq_div_iff (by linarith) hbx.ne', hd]; field_simp; ring
        have h3 : d * x = b - x := by rw [hd]; field_simp
        have h4 : (b - x) ^ 2 / (b + x) = 2 * (b - x) / (b + x) * b - (b - x) := by
          field_simp; ring
        rw [h3, h4, ← h2]; nlinarith

/-- deterministic oracle algorithm -/
inductive DT (Q : Type) (An : Q → Type) : Type
  | stop : DT Q An
  | ask (q : Q) (k : An q → DT Q An) : DT Q An

def DT.trace {Q : Type} {An : Q → Type} (o : ∀ q, An q) : DT Q An → List Q
  | .stop => []
  | .ask q k => q :: (k (o q)).trace o

/-- whether a set D of queries is ever touched does not depend on the answers in D -/
lemma DT.touch {Q : Type} {An : Q → Type} (D : Q → Prop) (o o' : ∀ q, An q) (h : ∀ q, ¬ D q → o q = o' q) (a : DT Q An) :
    (∃ q ∈ a.trace o, D q) ↔ ∃ q ∈ a.trace o', D q := by
  induction a with
  | stop => simp [DT.trace]
  | ask q k ih =>
    by_cases hq : D q
    · simp [DT.trace, hq]
    · simp only [DT.trace, List.mem_cons, exists_eq_or_imp, hq, false_or, ← h q hq, ih]
end FiniteOracles
