import Common.Tools.Given
/-! # A table of hidden values, given what was shown of it

A table holds one hidden value for each name, drawn independently. A run shows, one after another, values that read the
entry of one name and the entries of names of lower rank. What has been shown is a test for each name, and the table given
all of it is the table conditioned on all tests at once. This file computes the law of the next value shown: if, for each
value of the entries of lower rank, the test of each name passes with one chance, then the next value shown has the law that it
has given the test of its own name alone. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common
open scoped ENNReal

variable {N Ω Y α : Type} [DecidableEq N]

/-- The function does not read the entry of name `j`. -/
def Ignores (g : (N → Ω) → α) (j : N) : Prop := ∀ T ω, g (update T j ω) = g T

/-- Each entry of a table drawn from `μ` may be drawn again from `ν`: the entries are independent, with law `ν`. -/
def Redraws (μ : PMF (N → Ω)) (ν : PMF Ω) : Prop :=
  ∀ k (g : (N → Ω) → ℝ≥0∞), mean μ g = mean μ fun T => mean ν fun ω => g (update T k ω)

theorem redraws_unif [Fintype (N → Ω)] [Fintype Ω] [Nonempty Ω] : Redraws (unif (N → Ω)) (unif Ω) := by
  intro k g
  let e : (N → Ω) × Ω ≃ (N → Ω) × Ω :=
    ⟨fun x => (update x.1 k x.2, x.1 k), fun x => (update x.1 k x.2, x.1 k), fun x => by simp, fun x => by simp⟩
  have h1 := mean_unif_equiv e (fun x => g x.1)
  rw [mean_unif_prod, mean_unif_prod] at h1
  simp only [mean_const] at h1
  exact h1.symm

theorem mul_mean_given' (p : PMF α) (test : α → Prop) (φ : α → ℝ≥0∞) :
    p.toOuterMeasure {x | test x} * mean (given p test) φ = mean p fun x => ind (test x) * φ x := by
  rw [mul_mean_given]
  refine mean_congr _ fun x _ => ?_
  by_cases h : test x <;> simp [h, ind]

theorem given_true (p : PMF α) {test : α → Prop} (h : ∀ x, test x) : given p test = p := by
  have e : p.toOuterMeasure {x | test x} = 1 := by
    rw [← mean_ind]; simp only [ind_pos (h _), mean_const]
  refine ext_mean fun φ => ?_
  have := mul_mean_given' p test φ
  simpa only [e, one_mul, ind_pos (h _)] using this

theorem mem_given {p : PMF α} {test : α → Prop} {x : α} (hx : x ∈ p.support) (h : test x) :
    x ∈ (given p test).support := by
  have hne : p.toOuterMeasure {x | test x} ≠ 0 := event_ne_zero_iff.2 ⟨x, h, hx⟩
  rw [PMF.mem_support_iff, given_apply hne, if_pos h]
  exact mul_ne_zero hx (ENNReal.inv_ne_zero.2 (by rw [← mean_ind]; exact mean_ind_ne_top _ _))

/-- A draw given a test that shows `f` of the value is a draw of the value shown, then a draw given the test and that value. -/
theorem mean_shown (p : PMF α) (A : α → Prop) (f : α → Y) (hne : p.toOuterMeasure {x | A x} ≠ 0) (Ψ : Y → α → ℝ≥0∞) :
    mean (given p A) (fun x => Ψ (f x) x) =
      mean ((given p A).map f) fun y => mean (given p fun x => A x ∧ f x = y) (Ψ y) := by
  have htop : p.toOuterMeasure {x | A x} ≠ ⊤ := by rw [← mean_ind]; exact mean_ind_ne_top _ _
  refine (ENNReal.mul_right_inj hne htop).1 ?_
  have e (y : Y) : p.toOuterMeasure {x | A x} * ((given p A).map f) y = p.toOuterMeasure {x | A x ∧ f x = y} := by
    rw [← mean_ind_eq, mean_map, mul_mean_given', ← mean_ind]
    simp only [ind_and]
  rw [mul_mean_given', mean.eq_1 ((given p A).map f), ← ENNReal.tsum_mul_left]
  simp only [← mul_assoc, e, mul_mean_given']
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun y hy => by rw [ind_neg (fun h => hy h.2.symm), zero_mul]]
  simp

variable {μ : PMF (N → Ω)} {ν : PMF Ω}

/-- The tests of a set of names, integrated out from the highest rank down. -/
theorem integrate_out (hμ : Redraws μ ν) (rank : N → ℕ) (A : N → (N → Ω) → Prop) (c : N → ℝ≥0∞) (B : Finset N)
    (hA : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → rank i ≤ rank j → Ignores (A i) j)
    (hc : ∀ j ∈ B, ∀ T, mean ν (fun ω => ind (A j (update T j ω))) = c j)
    (g : (N → Ω) → ℝ≥0∞) (hg : ∀ j ∈ B, Ignores g j) :
    mean μ (fun T => g T * ind (∀ j ∈ B, A j T)) = mean μ g * ∏ j ∈ B, c j := by
  induction B using Finset.induction_on_max_value rank with
  | empty => simp
  | insert a s ha hmax ih =>
    rw [Finset.prod_insert ha, mul_comm (c a), ← mul_assoc, ← ih (fun i hi j hj => hA i (by simp [hi]) j (by simp [hj]))
      (fun j hj => hc j (by simp [hj])) (fun j hj => hg j (by simp [hj])), ← mean_mul_const, hμ a]
    refine mean_congr _ fun T _ => ?_
    rw [← hc a (by simp) T, ← mean_mul]
    refine mean_congr _ fun ω _ => ?_
    have e : (∀ j ∈ s, A j (update T a ω)) ↔ ∀ j ∈ s, A j T := forall₂_congr fun j hj =>
      (hA j (by simp [hj]) a (by simp) (fun e => ha (e ▸ hj)) (hmax j hj) T ω).to_iff
    rw [hg a (by simp) T ω, Finset.forall_mem_insert, ind_and, ind_congr e]
    ring

/-- **The law of the next value shown.** Each name's test reads its own entry and entries of lower rank, and passes with one
chance for each value of these. The value `f` reads the entry of `k` and entries of lower rank, and whenever the tests of lower
rank pass, it has the law `m` given the test of `k`. Then it has the law `m` given all tests, if they can pass together. -/
theorem law_shown [Fintype N] (hμ : Redraws μ ν) (rank : N → ℕ) (A : N → (N → Ω) → Prop) (c : N → ℝ≥0∞) (k : N)
    (f : (N → Ω) → Y) (m : PMF Y)
    (hA : ∀ i j, i ≠ j → rank i ≤ rank j → Ignores (A i) j)
    (hc : ∀ j T, mean ν (fun ω => ind (A j (update T j ω))) = c j)
    (hf : ∀ j, j ≠ k → rank k ≤ rank j → Ignores f j)
    (hk : ∀ T, (∀ j, rank j < rank k → A j T) →
      (given ν fun ω => A k (update T k ω)).map (fun ω => f (update T k ω)) = m)
    (hne : μ.toOuterMeasure {T | ∀ j, A j T} ≠ 0) :
    (given μ fun T => ∀ j, A j T).map f = m := by
  let B : Finset N := Finset.univ.filter fun j => j ≠ k ∧ rank k ≤ rank j
  have key (φ : Y → ℝ≥0∞) : mean μ (fun T => ind (∀ j, A j T) * φ (f T)) =
      mean m φ * (mean μ (fun T => ind (∀ j, rank j < rank k → A j T)) * c k * ∏ j ∈ B, c j) := by
    have e1 := integrate_out hμ rank A c B (fun i _ j _ => hA i j) (fun j _ => hc j)
      (fun T => ind (∀ j, rank j < rank k → A j T) * (ind (A k T) * φ (f T))) (fun j hj T ω => by
        have hj' := (Finset.mem_filter.1 hj).2
        have e : (∀ i, rank i < rank k → A i (update T j ω)) ↔ ∀ i, rank i < rank k → A i T :=
          forall₂_congr fun i hi => (hA i j (fun e => by subst e; omega) (by omega) T ω).to_iff
        simp only [ind_congr e, hA k j hj'.1.symm hj'.2 T ω, hf j hj'.1 hj'.2 T ω])
    have e2 : mean μ (fun T => ind (∀ j, rank j < rank k → A j T) * (ind (A k T) * φ (f T))) =
        mean μ (fun T => ind (∀ j, rank j < rank k → A j T)) * (c k * mean m φ) := by
      rw [hμ k, ← mean_mul_const]
      refine mean_congr _ fun T _ => ?_
      have e : ∀ ω, (∀ i, rank i < rank k → A i (update T k ω)) ↔ ∀ i, rank i < rank k → A i T := fun ω =>
        forall₂_congr fun i hi => (hA i k (fun e => by subst e; omega) (by omega) T ω).to_iff
      simp only [ind_congr (e _), mean_mul]
      by_cases hl : ∀ i, rank i < rank k → A i T
      · rw [← hk T hl, mean_map, ← hc k T, mean_ind, mul_mean_given']
      · simp [ind_neg hl]
    rw [e2] at e1
    calc _ = mean μ (fun T => ind (∀ j, rank j < rank k → A j T) * (ind (A k T) * φ (f T)) * ind (∀ j ∈ B, A j T)) := by
          refine mean_congr _ fun T _ => ?_
          by_cases h : ∀ j, A j T
          · simp [h, ind]
          · rw [ind_neg h]
            obtain ⟨j, hj⟩ := not_forall.1 h
            by_cases h1 : rank j < rank k
            · rw [ind_neg (fun a => hj (a j h1))]; simp
            · by_cases h2 : j = k
              · subst h2; rw [ind_neg hj]; simp
              · rw [ind_neg (p := ∀ j ∈ B, A j T) (fun a => hj (a j (by simp [B, h2]; omega)))]; simp
      _ = _ := by rw [e1]; ring
  have hπ := key fun _ => 1
  rw [mean_const, one_mul] at hπ
  have hπ' : μ.toOuterMeasure {T | ∀ j, A j T} =
      mean μ (fun T => ind (∀ j, rank j < rank k → A j T)) * c k * ∏ j ∈ B, c j := by
    rw [← hπ, ← mean_ind]; simp only [mul_one]
  refine ext_mean fun φ => ?_
  have htop : μ.toOuterMeasure {T | ∀ j, A j T} ≠ ⊤ := by rw [← mean_ind]; exact mean_ind_ne_top _ _
  refine (ENNReal.mul_right_inj hne htop).1 ?_
  rw [mean_map, mul_mean_given', key, hπ', mul_comm]
end Nunatak.Engine.Posterior
