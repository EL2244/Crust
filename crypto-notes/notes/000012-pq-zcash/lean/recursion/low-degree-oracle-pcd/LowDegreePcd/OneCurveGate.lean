import LowDegreePcd.GateTools
/-! The one-curve gate step. J indexes the components of f, w weighs them, and at most N0 challenges cancel a nonzero error (for one component, J = Unit, w = 1, N0 = 0). -/
namespace LowDegreeOracle
open Finset Classical Module
open Polynomial (C natDegree)
open MvPolynomial (aeval)
noncomputable section
variable {K : Type*} [Field K]

structure Gate1 (K : Type*) [Field K] (J N Cn : Type*) [Fintype J] [Fintype Cn] where
  (e N0 : ℕ)
  b : N → K
  w : Cn → J → K
  gen : ∀ E : J → K, E ≠ 0 → (univ.filter fun c => ∑ j, w c j * E j = 0).card ≤ N0

variable {σ J N Cn : Type*} [Fintype J] [Fintype Cn]
structure Rows1 (σ : Type*) (g : Gate1 K J N Cn) where
  x : N → σ → K
  y : N → J → K
  γ : σ → Polynomial K
  γ_deg : ∀ i, (γ i).natDegree ≤ g.e
  γ_on : ∀ a i, (γ i).eval (g.b a) = x a i

namespace Rows1
variable {g : Gate1 K J N Cn} (t : Rows1 σ g) (f : J → MvPolynomial σ K) {D : ℕ}
def True' : Prop := ∀ a j, val (f j) (t.x a) = t.y a j
def P1 (c : Cn) : Polynomial K := ∑ j, C (g.w c j) * aeval t.γ (f j)
structure Fits (D : ℕ) (c : Cn) (p : Polynomial K) (β : K) (Z : σ → K) (Y : J → K) : Prop where
  deg : p.natDegree ≤ D * g.e
  nodes : ∀ a, p.eval (g.b a) = ∑ j, g.w c j * t.y a j
  point : ∀ i, Z i = (t.γ i).eval β
  value : p.eval β = ∑ j, g.w c j * Y j
def bad0 (c : Cn) : Prop := ¬ t.True' f ∧ ∀ a, ∑ j, g.w c j * (t.y a j - val (f j) (t.x a)) = 0
def bad1 (D : ℕ) (c : Cn) (p : Polynomial K) (β : K) : Prop :=
  p.natDegree ≤ D * g.e ∧ p - t.P1 f c ≠ 0 ∧ (p - t.P1 f c).eval β = 0

theorem P1_eval (c : Cn) (β : K) :
    (t.P1 f c).eval β = ∑ j, g.w c j * val (f j) fun i => (t.γ i).eval β := by
  simp only [P1, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, curve_eval]
theorem P1_deg (hf : ∀ j, (f j).totalDegree ≤ D) (c : Cn) : (t.P1 f c).natDegree ≤ D * g.e :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans (curve_deg _ (hf j) _ t.γ_deg)

theorem bad0_card : (univ.filter (t.bad0 f)).card ≤ g.N0 := by
  by_cases h : t.True' f
  · rw [filter_eq_empty_iff.2 fun c _ hb => hb.1 h]; simp
  simp only [True', not_forall] at h
  obtain ⟨a, j, hu⟩ := h
  refine le_trans (card_le_card fun c hc => ?_)
    (g.gen (fun j => t.y a j - val (f j) (t.x a)) fun e => hu (sub_eq_zero.1 (congrFun e j)).symm)
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.2 a⟩
theorem bad1_card (hf : ∀ j, (f j).totalDegree ≤ D) (c : Cn) (p : Polynomial K) (R : Finset K) :
    (R.filter (t.bad1 f D c p)).card ≤ D * g.e := by
  by_cases h : p.natDegree ≤ D * g.e ∧ p - t.P1 f c ≠ 0
  · refine le_trans (card_le_card fun ρ hρ => ?_) (roots_card _ h.2 (d := D * g.e) ?_ R)
    · exact mem_filter.2 ⟨(mem_filter.1 hρ).1, (mem_filter.1 hρ).2.2.2⟩
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le h.1 (t.P1_deg f hf c))
  · rw [filter_eq_empty_iff.2 fun ρ _ hb => h ⟨hb.1, hb.2.1⟩]; simp
theorem sound {c : Cn} {p : Polynomial K} {β : K} {Z : σ → K} {Y : J → K} (h : t.Fits D c p β Z Y)
    (acc : ∀ j, val (f j) Z = Y j) (h0 : ¬ t.bad0 f c) (h1 : ¬ t.bad1 f D c p β) : t.True' f := by
  have e : p = t.P1 f c := by
    by_contra hne
    refine h1 ⟨h.deg, sub_ne_zero.2 hne, ?_⟩
    rw [Polynomial.eval_sub, h.value, P1_eval, ← funext h.point]; simp only [acc, sub_self]
  by_contra hn
  refine h0 ⟨hn, fun a => ?_⟩
  have := h.nodes a
  simp only [e, P1_eval, t.γ_on] at this
  simp only [mul_sub, sum_sub_distrib, this, sub_self]
theorem complete (hf : ∀ j, (f j).totalDegree ≤ D) (h : t.True' f) (c : Cn) (β : K) :
    t.Fits D c (t.P1 f c) β (fun i => (t.γ i).eval β) fun j => val (f j) fun i => (t.γ i).eval β where
  deg := t.P1_deg f hf c
  nodes a := by simp only [P1_eval, t.γ_on, ← h a]
  point _ := rfl
  value := t.P1_eval f c β

/-- both bad sets read f on the curve only: dimension ≤ D e + 1 -/
theorem rank (P : Submodule K (MvPolynomial σ K)) (hP : ∀ p ∈ P, p.totalDegree ≤ D) :
    finrank K (qry P t.γ) ≤ D * g.e + 1 := by simpa using curve_finrank P hP t.γ t.γ_deg
theorem loc {P : Submodule K (MvPolynomial σ K)} [FiniteDimensional K P] (f0 : J → MvPolynomial σ K) {v v' : J → P}
    (h : Agr P (qry P t.γ) v v') :
    t.bad0 (pm P f0 v) = t.bad0 (pm P f0 v') ∧ t.bad1 (pm P f0 v) D = t.bad1 (pm P f0 v') D := by
  have k := (qry_agree_iff P t.γ v v').1 h
  have k1 : ∀ a j, val (pm P f0 v j) (t.x a) = val (pm P f0 v' j) (t.x a) := fun a j => by
    have := congrArg (Polynomial.eval (g.b a)) (k j)
    simp only [curve_eval, t.γ_on] at this
    simp only [pm, val, map_add, this]
  constructor
  · funext c; simp only [bad0, True', k1]
  · funext c p β; simp only [bad1, P1, pm, map_add, k]

end Rows1

end
end LowDegreeOracle
#print axioms LowDegreeOracle.Rows1.complete
#print axioms LowDegreeOracle.Rows1.rank
#print axioms LowDegreeOracle.Rows1.loc
