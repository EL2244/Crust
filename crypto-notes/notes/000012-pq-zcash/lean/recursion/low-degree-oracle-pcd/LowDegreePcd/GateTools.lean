import LowDegreePcd.GateStep
/-! Tools for the curve steps: ranks, oracles as polynomial maps, counting. -/
namespace LowDegreeOracle
open Finset Classical Module
open Polynomial (C natDegree)
open MvPolynomial (aeval)
noncomputable section
variable {K : Type*} [Field K]

theorem rank_fsup_le {Φ ι : Type*} [AddCommGroup Φ] [Module K Φ] [FiniteDimensional K Φ]
    (I : Finset ι) (U : ι → Submodule K Φ) (n : ℕ) (h : ∀ i ∈ I, finrank K (U i) ≤ n) :
    finrank K (I.sup U : Submodule K Φ) ≤ I.card * n := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [sup_insert, card_insert_of_notMem ha]
    have := Submodule.finrank_add_le_finrank_add_finrank (U a) (I.sup U)
    have h1 := h a (mem_insert_self _ _)
    have h2 := ih fun i hi => h i (mem_insert_of_mem hi)
    rw [add_mul]; omega

variable {σ J : Type*}
variable (P : Submodule K (MvPolynomial σ K)) [FiniteDimensional K P]

/-- two oracles agree on U -/
def Agr (U : Submodule K (Dual K P)) (v v' : J → P) : Prop := ∀ φ ∈ U, orc K P J v φ = orc K P J v' φ
/-- the polynomial map f0 + v of an oracle (v is the random part and f0 any fixed public map; the page uses f0 = 0) -/
def pm (f0 : J → MvPolynomial σ K) (v : J → P) : J → MvPolynomial σ K := fun j => f0 j + (v j).1

section count
variable {Ω Co : Type*} [Fintype Ω]
/-- the number of coin tuples with a property -/
def cnt (E : Ω → Prop) : ℝ := ((univ.filter E).card : ℝ)
theorem cnt_mono {E E' : Ω → Prop} (h : ∀ ω, E ω → E' ω) : cnt E ≤ cnt E' := by
  unfold cnt; norm_cast
  exact card_le_card fun ω hω => mem_filter.2 ⟨mem_univ _, h ω (mem_filter.1 hω).2⟩
theorem cnt_exists {ι : Type*} (I : Finset ι) (B : ι → Ω → Prop) (x : ℝ) (h : ∀ i ∈ I, cnt (B i) ≤ x) :
    cnt (fun ω => ∃ i ∈ I, B i ω) ≤ I.card * x := by
  have : (univ.filter fun a => ∃ i ∈ I, B i a) ⊆ I.biUnion fun i => univ.filter (B i) := by
    intro a; simp
  calc _ ≤ ((∑ i ∈ I, (univ.filter (B i)).card : ℕ) : ℝ) := by
        unfold cnt; norm_cast; convert (card_le_card this).trans card_biUnion_le
    _ ≤ _ := by push_cast; rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ h
theorem cnt_pull (kap : Ω → Co) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ : ∀ c, cnt (fun ω => kap ω = c) ≤ μ * Fintype.card Ω)
    (X : Co → Prop) (n : ℕ) (h : ((univ.image kap).filter X).card ≤ n) :
    cnt (fun ω => X (kap ω)) ≤ n * μ * Fintype.card Ω := by
  refine le_trans (cnt_mono (E' := fun ω => ∃ c ∈ (univ.image kap).filter X, kap ω = c)
    fun ω hω => ⟨kap ω, by simp [hω], rfl⟩) ((cnt_exists _ _ _ fun c _ => hμ c).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

end count
end
end LowDegreeOracle
