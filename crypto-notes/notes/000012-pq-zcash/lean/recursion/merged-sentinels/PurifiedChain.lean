import Mathlib
/-! The round trip in the proof of Lemma 10. The basis index ι holds the keys and the registers.
Predicates act as diagonal projectors, U is the extractor and C is the copy. -/
open Finset
namespace ProjectorChain
variable {ι : Type*} [Fintype ι]
open Classical
abbrev V (ι : Type*) := EuclideanSpace ℂ ι
noncomputable def dg (p : ι → Prop) (w : V ι) : V ι := WithLp.toLp 2 fun i => if p i then w i else 0
@[simp] lemma dg_ap (p : ι → Prop) (w : V ι) (i) : dg p w i = if p i then w i else 0 := rfl
lemma nmono (a b : V ι) (h : ∀ i, ‖a i‖ ≤ ‖b i‖) : ‖a‖ ≤ ‖b‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  gcongr with i; exact h i
lemma dg_lip (p : ι → Prop) (a b : V ι) : ‖dg p a‖ ≤ ‖dg p b‖ + ‖a - b‖ := by
  have : ‖dg p a - dg p b‖ ≤ ‖a - b‖ := nmono _ _ fun i => by
    by_cases c : p i <;> simp [c]
  linarith [norm_sub_norm_le (dg p a) (dg p b)]
lemma dg_cover (p r n : ι → Prop) (w : V ι) (h : ∀ i, p i → r i ∨ n i) : ‖dg p w‖^2 ≤ ‖dg r w‖^2 + ‖dg n w‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := h i
  have := sq_nonneg ‖w i‖
  by_cases a : p i <;> by_cases b : r i <;> by_cases c : n i <;> simp_all
lemma dg_not (p : ι → Prop) (w : V ι) : dg (fun i => ¬ p i) w = w - dg p w := by
  ext i; by_cases a : p i <;> simp [a]

/-- Steps (1) to (4) in the proof of Lemma 10, and the passage from w back to v. -/
theorem chain (v : V ι) (U : V ι ≃ₗᵢ[ℂ] V ι) (C : V ι →ₗ[ℂ] V ι)
    (F N S good Q Gin Gout : ι → Prop) (β ν χ H δ' a a' : ℝ) (hδ : 0 ≤ δ') (hδ1 : δ' ≤ 1/99)
    (hν : 0 ≤ ν) (hχ : 0 ≤ χ) (hH : 0 ≤ H)
    -- the interface
    (X : ‖dg (fun i => ¬ S i) (U v)‖^2 ≤ β)
    -- after S and the copy, Q holds wherever the noise is good; U^† touches none of the registers that Q reads
    (hQ : ∀ w i, good i → ¬ Q i → C (dg S w) i = 0) (Nz : ‖dg (fun i => ¬ good i) (C (dg S (U v)))‖^2 ≤ ν)
    (hQU : ∀ w, U.symm (dg Q w) = dg Q (U.symm w))
    (miss : ∀ i, F i → Q i → Gin i) (hit : ∀ i, Gout i → Q i → N i)
    -- collapsing gap, once each way
    (collapse_F : ‖dg F (U.symm (dg S (U v)))‖^2 ≤ ‖dg F (U.symm (C (dg S (U v))))‖^2 + χ)
    (collapse_N : ‖dg N (U.symm (C (dg S (U v))))‖^2 ≤ ‖dg N (U.symm (dg S (U v)))‖^2 + χ)
    -- free the fingerprint keys, use the projection, plant them again
    (unplant : ‖dg Gin (U.symm (C (dg S (U v))))‖^2 ≤ a + H) (ratio : a ≤ δ' * a')
    (replant : a' ≤ ‖dg Gout (U.symm (C (dg S (U v))))‖^2 + H) :
    ‖dg F v‖^2 ≤ 2 * δ' * ‖dg N v‖^2 + 4.85 * β + 4.05 * (χ + ν + H) := by
  set w := U.symm (dg S (U v)) with hw
  set m := U.symm (C (dg S (U v))) with hm
  have β0 : 0 ≤ β := (sq_nonneg _).trans X
  have e1 : ‖v - w‖ ≤ √β := by
    apply Real.le_sqrt_of_sq_le
    rw [← U.norm_map, map_sub, hw, U.apply_symm_apply, ← dg_not]; exact X
  have q : ‖dg (fun i => ¬ Q i) m‖^2 ≤ ν := by
    rw [dg_not, hm, ← hQU, ← map_sub, U.symm.norm_map, ← dg_not]
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (nmono _ _ fun i => ?_) 2) Nz
    by_cases a : Q i <;> by_cases b : good i <;> simp [a, b, hQ]
  have s1 := dg_cover F Gin (fun i => ¬ Q i) m fun i f => by by_cases a : Q i; exacts [.inl (miss i f a), .inr a]
  have s2 := dg_cover Gout N (fun i => ¬ Q i) m fun i f => by by_cases a : Q i; exacts [.inl (hit i f a), .inr a]
  have k : ‖dg F w‖^2 ≤ δ' * ‖dg N w‖^2 + (1 + δ') * (χ + ν + H) := by
    have : a' ≤ ‖dg N w‖^2 + (χ + ν + H) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hδ]
  have l1 := dg_lip F v w
  have l2 := dg_lip N w v
  rw [norm_sub_rev] at l2
  set Y := (1 + δ') * (χ + ν + H)
  have Y0 : 0 ≤ Y := by positivity
  have r := Real.sqrt_nonneg δ'
  have r1 : √δ' ≤ 0.1006 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [show (1:ℝ)/99 ≤ 0.1006^2 by norm_num]⟩
  have q0 := Real.sq_sqrt hδ
  have q1 := Real.sq_sqrt β0
  have q2 := Real.sq_sqrt Y0
  have b0 := Real.sqrt_nonneg β
  have y0 := Real.sqrt_nonneg Y
  have k1 : ‖dg F w‖ ≤ √δ' * ‖dg N w‖ + √Y :=
    le_of_sq_le_sq (by nlinarith [mul_nonneg (mul_nonneg r (norm_nonneg (dg N w))) y0]) (by positivity)
  have k2 : ‖dg F v‖ ≤ √δ' * ‖dg N v‖ + (1.1006 * √β + √Y) := by
    nlinarith [mul_le_mul_of_nonneg_left (l2.trans (add_le_add le_rfl e1)) r, mul_le_mul_of_nonneg_right r1 b0]
  have k3 := pow_le_pow_left₀ (norm_nonneg _) k2 2
  have k4 : Y ≤ (1 + 1/99) * (χ + ν + H) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have k5 : (√δ' * ‖dg N v‖)^2 = δ' * ‖dg N v‖^2 := by rw [mul_pow, q0]
  nlinarith [sq_nonneg (√δ' * ‖dg N v‖ - (1.1006 * √β + √Y)), sq_nonneg (1.1006 * √β - √Y)]
end ProjectorChain
#print axioms ProjectorChain.chain
