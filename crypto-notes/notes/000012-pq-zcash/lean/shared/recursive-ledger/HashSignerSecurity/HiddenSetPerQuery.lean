import HashSignerSecurity.HiddenSetLemma
/-! The hidden-set lemma with a bound for each single query and evaluation. -/
open Finset BigOperators Classical
namespace HashSigs.QuantumForgery
variable {Q A O : Type} {R : Reg Q A}
/-- Chance that the quantum query number j, if measured, lies in S. -/
noncomputable def qAt (ans : Hs Q A → Q → A) (S : Hs Q A → Q → Prop) : Prog R O → ℕ → Hs Q A → R.St → ℝ
  | .done _, _, _, _ => 0
  | .meas _ K _ nx, j, θ, ψ => ∑ i, qAt ans S (nx i) j θ (K i ψ)
  | .qry _, 0, θ, ψ => mass (fun q => ind (S θ q)) ψ
  | .qry p, j + 1, θ, ψ => qAt ans S p j θ (orc (ans θ) ψ)
  | .ask q nx, j, θ, ψ => qAt ans S (nx (ans θ q)) j ((q, ans θ q) :: θ) ψ
/-- Chance that the charged classical query number j lies in S. -/
noncomputable def cAt (ev : Hs Q A → Q → Prop) (ans : Hs Q A → Q → A) (S : Hs Q A → Q → Prop) :
    Prog R O → ℕ → Hs Q A → R.St → ℝ
  | .done _, _, _, _ => 0
  | .meas _ K _ nx, j, θ, ψ => ∑ i, cAt ev ans S (nx i) j θ (K i ψ)
  | .qry p, j, θ, ψ => cAt ev ans S p j θ (orc (ans θ) ψ)
  | .ask q nx, j, θ, ψ =>
    if ev θ q then (if j = 0 then ind (S θ q) * ‖ψ‖ ^ 2
      else cAt ev ans S (nx (ans θ q)) (j - 1) ((q, ans θ q) :: θ) ψ)
    else cAt ev ans S (nx (ans θ q)) j ((q, ans θ q) :: θ) ψ
/-- At most c charged classical queries; what is free may depend on the history. -/
def ncH (ev : Hs Q A → Q → Prop) : Prog R O → Hs Q A → ℕ → Prop
  | .done _, _, _ => True
  | .meas _ _ _ nx, θ, c => ∀ i, ncH ev (nx i) θ c
  | .qry p, θ, c => ncH ev p θ c
  | .ask q nx, θ, c => ∃ c', c = c' + (if ev θ q then 1 else 0) ∧ ∀ a, ncH ev (nx a) ((q, a) :: θ) c'

theorem massQ_eq (ans : Hs Q A → Q → A) (S : Hs Q A → Q → Prop) (p : Prog R O) (q : ℕ) (h : nq p q) (θ ψ) :
    massQ ans (fun θ y => ind (S θ y)) p θ ψ = ∑ j ∈ range q, qAt ans S p j θ ψ := by
  induction p generalizing q θ ψ with
  | done o => simp [massQ, tot, qAt]
  | meas n K hK nx ih =>
    simp only [qAt]; rw [sum_comm]; exact sum_congr (s₁ := univ) rfl fun i _ => ih i q (h i) θ (K i ψ)
  | qry p ih =>
    obtain ⟨q, rfl, h⟩ := h
    rw [sum_range_succ', add_comm]; simp only [qAt]; rw [← ih q h]; rfl
  | ask y nx ih => simp only [qAt]; rw [← ih _ q (h _)]; simp [massQ, tot]

theorem massC_eq (ev : Hs Q A → Q → Prop) (ans : Hs Q A → Q → A) (S : Hs Q A → Q → Prop)
    (hf : ∀ θ q, ¬ ev θ q → ¬ S θ q) (p : Prog R O) (c : ℕ) (θ ψ) (h : ncH ev p θ c) :
    massC ans (fun θ y => ind (S θ y)) p θ ψ = ∑ j ∈ range c, cAt ev ans S p j θ ψ := by
  induction p generalizing c θ ψ with
  | done o => simp [massC, tot, cAt]
  | meas n K hK nx ih =>
    simp only [cAt]; rw [sum_comm]; exact sum_congr (s₁ := univ) rfl fun i _ => ih i c θ (K i ψ) (h i)
  | qry p ih => simp only [cAt]; rw [← ih c _ _ h]; simp [massC, tot, mass]
  | ask y nx ih =>
    obtain ⟨c, rfl, h⟩ := h
    have := ih _ c _ ψ (h (ans θ y))
    by_cases e : ev θ y
    · simp only [cAt, e, if_true]
      rw [sum_range_succ', add_comm]
      simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
      rw [← this]; rfl
    · simp only [cAt, e, if_false, add_zero]
      rw [← this]; simp [massC, tot, ind_neg (hf _ _ e)]

/-- The hidden-set lemma. The game's own answers (Sign, Corrupt) and free evaluations are the queries off ev. -/
theorem hiddenSet_free {Ω : Type} [Fintype Ω] (a0 a1 : Ω → Hs Q A → Q → A) (S : Ω → Hs Q A → Q → Prop)
    (hS : ∀ ω θ q, ¬ S ω θ q → a0 ω θ q = a1 ω θ q) (ev : Hs Q A → Q → Prop)
    (hf : ∀ ω θ q, ¬ ev θ q → ¬ S ω θ q) (p : Prog R O) (ψ : R.St) (q c : ℕ) (hq : nq p q)
    (hc : ncH ev p [] c) (lam : ℝ) (h1 : ∀ j, 𝔼 ω, qAt (a1 ω) (S ω) p j [] ψ ≤ lam)
    (h2 : ∀ j, 𝔼 ω, cAt ev (a1 ω) (S ω) p j [] ψ ≤ lam) (E : Ω → O → Hs Q A → Prop) :
    √(𝔼 ω, prob (a0 ω) (E ω) p [] ψ) ≤ 2 * q * √lam +
      √((𝔼 ω, prob (a1 ω) (fun o θ => E ω o θ ∧ clean (S ω) θ) p [] ψ) + c * lam) := by
  refine hiddenSet a0 a1 S (fun _ => True) (fun ω _ => hS ω) E (fun _ _ _ _ => trivial) p ψ q c hq lam ?_ ?_
  · simp only [massQ_eq _ _ p q hq]
    rw [expect_sum_comm]
    exact (sum_le_sum fun j _ => h1 j).trans (by simp)
  · rw [expect_congr rfl fun ω _ => massC_eq ev _ _ (hf ω) p c _ _ hc, expect_sum_comm]
    exact (sum_le_sum fun j _ => h2 j).trans (by simp)
end HashSigs.QuantumForgery
