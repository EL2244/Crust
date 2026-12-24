import Mathlib
/-! The tail term of the sampling step: number of DISTINCT agreeing points among
n i.i.d. live samples. -/
open Finset
namespace AgreementTail
open Classical
variable {Ω F : Type*} [Fintype Ω] (pr : Ω → ℝ) (pt : Ω → F) (good : Ω → Prop)

/-- Expectation, over n i.i.d. samples of law pr, of g(A ∪ {pt ω_i | ω_i good}). -/
noncomputable def Ex (g : Finset F → ℝ) : ℕ → Finset F → ℝ
  | 0, A => g A
  | n + 1, A => ∑ ω, pr ω * Ex g n (if good ω then insert (pt ω) A else A)

theorem mgf (hpr : ∀ ω, 0 ≤ pr ω) (h1 : ∑ ω, pr ω = 1) (N : ℕ) (p θ C : ℝ)
    (hθ0 : 0 ≤ θ) (hθ : θ ≤ 1) (hC : 0 ≤ C)
    (hp : ∀ A : Finset F, A.card ≤ N → p ≤ ∑ ω with (good ω ∧ pt ω ∉ A), pr ω)
    (g : Finset F → ℝ) (hg : ∀ B, g B ≤ C * θ ^ B.card) (n : ℕ) :
    ∀ A : Finset F, A.card + n ≤ N →
      Ex pr pt good g n A ≤ C * θ ^ A.card * Real.exp (-(p * (1 - θ))) ^ n := by
  induction n with
  | zero => intro A _; simpa [Ex] using hg A
  | succ n ih =>
    intro A hA
    set K := C * θ ^ A.card * Real.exp (-(p * (1 - θ))) ^ n with hK
    have K0 : 0 ≤ K := by positivity
    have step : ∀ ω, pr ω * Ex pr pt good g n (if good ω then insert (pt ω) A else A)
        ≤ K * pr ω - K * (1 - θ) * (if good ω ∧ pt ω ∉ A then pr ω else 0) := by
      intro ω
      by_cases h : good ω ∧ pt ω ∉ A
      · have := ih (insert (pt ω) A) (by rw [card_insert_of_notMem h.2]; omega)
        rw [card_insert_of_notMem h.2] at this
        have := mul_le_mul_of_nonneg_left this (hpr ω)
        simp only [h.1, h.2, not_false_eq_true, and_self, ↓reduceIte]
        refine this.trans (le_of_eq ?_)
        rw [hK]; ring
      · have e : (if good ω then insert (pt ω) A else A) = A := by
          split_ifs with hgd
          · exact insert_eq_of_mem (by tauto)
          · rfl
        have := mul_le_mul_of_nonneg_left (ih A (by omega)) (hpr ω)
        simp only [e, h, ↓reduceIte]
        linarith
    refine (sum_le_sum fun ω _ => step ω).trans ?_
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, ← sum_filter, pow_succ, ← mul_assoc, ← hK]
    have a := mul_le_mul_of_nonneg_left (hp A (by omega)) (mul_nonneg K0 (sub_nonneg.2 hθ))
    have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(p * (1 - θ)))) K0
    nlinarith

/-- If agreement has rate >= al and each point has mass <= al/(4n), then at most al n/2 distinct
agreeing points are seen with probability at most exp(-al n/24). -/
theorem tail (hpr : ∀ ω, 0 ≤ pr ω) (h1 : ∑ ω, pr ω = 1) (n : ℕ) (al r : ℝ) (hal0 : 0 ≤ al)
    (hr0 : 0 ≤ r) (hal : al ≤ ∑ ω with good ω, pr ω)
    (hr : ∀ a, ∑ ω with pt ω = a, pr ω ≤ r) (hrn : n * r ≤ al / 4) :
    Ex pr pt good (fun B => if (B.card : ℝ) ≤ al * n / 2 then 1 else 0) n ∅
      ≤ Real.exp (-(al * n / 24)) := by
  have hp : ∀ A : Finset F, A.card ≤ n → 3 * al / 4 ≤ ∑ ω with (good ω ∧ pt ω ∉ A), pr ω := by
    intro A hA
    have e1 : ∑ ω with pt ω ∈ A, pr ω ≤ A.card * r := by
      rw [← sum_fiberwise_of_maps_to (g := pt) (t := A) (fun ω h => (mem_filter.1 h).2),
        ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun a _ => le_trans ?_ (hr a)
      exact sum_le_sum_of_subset_of_nonneg
        (fun ω h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩) fun ω _ _ => hpr ω
    have e2 : ∑ ω with good ω, pr ω ≤
        ∑ ω with (good ω ∧ pt ω ∉ A), pr ω + ∑ ω with pt ω ∈ A, pr ω := by
      simp only [sum_filter]
      rw [← sum_add_distrib]
      refine sum_le_sum fun ω _ => ?_
      by_cases a : good ω <;> by_cases b : pt ω ∈ A <;> simp [a, b, hpr]
    have e3 : (A.card : ℝ) * r ≤ n * r := by gcongr
    linarith
  have hth : Real.exp (-(5 / 12)) ≤ 2 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have := Real.quadratic_le_exp_of_nonneg (x := 5 / 12) (by norm_num)
    linarith
  have := mgf pr pt good hpr h1 n (3 * al / 4) (2 / 3) (Real.exp (5 / 12 * (al * n / 2)))
    (by norm_num) (by norm_num) (Real.exp_pos _).le hp
    (fun B => if (B.card : ℝ) ≤ al * n / 2 then 1 else 0) (fun B => by
      split_ifs with h
      · have a : Real.exp (-(5 / 12)) ^ B.card ≤ (2 / 3) ^ B.card :=
          pow_le_pow_left₀ (Real.exp_pos _).le hth _
        refine le_trans ?_ (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le)
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      · positivity) n ∅ (by simp)
  refine this.trans (le_of_eq ?_)
  rw [card_empty, pow_zero, mul_one, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring
end AgreementTail
#print axioms AgreementTail.tail
