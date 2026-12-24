import LeftoverHashLemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! The per-prime probabilities of the unlinkability lemma for f_A(x1,x2) = A x1 + x2, A a uniform matrix over a finite
field F (one CRT component of R_q). -/
set_option linter.unusedSectionVars false
open Finset Matrix
namespace ListRejectionSig.ListSignerMasking

theorem prob_surj {G V : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup V] [Fintype V]
    [DecidableEq V] (Φ : G →+ V) (h : Function.Surjective Φ) (v : V) :
    ∑ A, unif G A * ind (Φ A) v = 1 / Fintype.card V := by
  have c : ∀ u, ∑ A, unif G A * ind (Φ A) u = ∑ A, unif G A * ind (Φ A) v := fun u => by
    obtain ⟨B, hB⟩ := h (u - v)
    rw [← Equiv.sum_comp (Equiv.addRight B)]
    refine sum_congr rfl fun A _ => ?_
    have : Φ A + (u - v) = u ↔ Φ A = v := by
      constructor
      · intro e; have := eq_sub_of_add_eq e; rw [this]; abel
      · intro e; rw [e]; abel
    simp only [Equiv.coe_addRight, map_add, hB, ind, this, unif]
  have s : ∑ u, ∑ A, unif G A * ind (Φ A) u = 1 := by
    rw [sum_comm]; simp [ind, (unif_isLaw (Y := G)).sum]
  simp only [c, sum_const, card_univ, nsmul_eq_mul] at s
  have : (Fintype.card V : ℝ) ≠ 0 := by positivity
  field_simp; linarith

variable {F a c : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype a] [DecidableEq a]
  [Fintype c] [DecidableEq c]

theorem exists_matrix {n : Type*} [Fintype n] [DecidableEq n] (x : n → a → F) (hx : LinearIndependent F x)
    (v : n → c → F) : ∃ A : Matrix c a F, ∀ i, A *ᵥ x i = v i := by
  obtain ⟨g, hg⟩ := (Fintype.linearCombination F x).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hx.fintypeLinearCombination_injective)
  refine ⟨LinearMap.toMatrix' ((Fintype.linearCombination F v).comp g), fun i => ?_⟩
  have := LinearMap.congr_fun hg (Pi.single i 1)
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
    LinearMap.id_apply] at this
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, this]
  simp

def ev (x : a → F) : Matrix c a F →+ (c → F) where
  toFun A := A *ᵥ x
  map_zero' := zero_mulVec _
  map_add' _ _ := add_mulVec _ _ _

local notation "U" => unif (Matrix c a F)
local notation "N" => (Fintype.card (c → F) : ℝ)

theorem ind_add {Y : Type*} [AddCommGroup Y] [DecidableEq Y] (p b u : Y) : ind (p + b) u = ind p (u - b) := by
  simp only [ind, eq_sub_iff_add_eq]

/-- one point, x1 ≠ 0 -/
theorem one_point (x : a → F) (hx : x ≠ 0) (b u : c → F) : ∑ A, U A * ind (A *ᵥ x + b) u = 1 / N := by
  simp only [ind_add]
  refine prob_surj (ev x) (fun v => ?_) _
  obtain ⟨A, hA⟩ := exists_matrix (fun _ : Unit => x) (linearIndependent_unique_iff.mpr hx) (fun _ => v)
  exact ⟨A, hA ()⟩

/-- over a field f_A is universal -/
theorem universal_field {X : Type*} [Fintype X] (p : X → (a → F) × (c → F)) (hp : Function.Injective p) :
    Universal U (fun A x => A *ᵥ (p x).1 + (p x).2) := by
  intro x x' h
  have e : ∀ A : Matrix c a F, ind (A *ᵥ (p x).1 + (p x).2) (A *ᵥ (p x').1 + (p x').2)
      = ind (A *ᵥ ((p x).1 - (p x').1) + (p x).2) (p x').2 := fun A => by
    have : (A *ᵥ (p x).1 + (p x).2 = A *ᵥ (p x').1 + (p x').2) ↔
        (A *ᵥ ((p x).1 - (p x').1) + (p x).2 = (p x').2) := by
      rw [mulVec_sub]; constructor <;> intro h <;> linear_combination (exp := 1) h
    simp only [ind, this]
  simp only [e]
  by_cases h1 : (p x).1 - (p x').1 = 0
  · have : (p x).2 ≠ (p x').2 := fun h2 => h (hp (Prod.ext (sub_eq_zero.mp h1) h2))
    simp [h1, ind, this]
  · exact (one_point _ h1 _ _).le

end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.one_point
#print axioms ListRejectionSig.ListSignerMasking.universal_field
