import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Fintype.BigOperators
/-! # Maps that forget a uniform part -/
namespace Refine.MoulinLines
open Finset
open scoped ENNReal
variable {X Y W : Type} {f : X → Y}

/-- The domain of f is the product of its range and a nonempty finite set, and f keeps the first part. -/
def Splits (f : X → Y) : Prop := ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R) (e : Y × R ≃ X), ∀ y r, f (e (y, r)) = y

namespace Splits
theorem of_bijective (h : f.Bijective) : Splits f :=
  ⟨Unit, inferInstance, inferInstance, (Equiv.prodUnique _ _).trans (Equiv.ofBijective f h).symm,
    fun y _ => (Equiv.ofBijective f h).apply_symm_apply y⟩
theorem comp {g : Y → W} (hg : Splits g) (hf : Splits f) : Splits fun x => g (f x) := by
  obtain ⟨R, _, _, e, he⟩ := hf
  obtain ⟨R', _, _, e', he'⟩ := hg
  exact ⟨R' × R, inferInstance, inferInstance, (Equiv.prodAssoc ..).symm.trans ((e'.prodCongr (.refl R)).trans e),
    fun y r => (congrArg g (he _ _)).trans (he' _ _)⟩
theorem pi (hf : Splits f) (I : Type) [Finite I] : Splits fun (x : I → X) i => f (x i) := by
  obtain ⟨R, _, _, e, he⟩ := hf
  exact ⟨I → R, Fintype.ofFinite _, inferInstance,
    (Equiv.arrowProdEquivProdArrow I (fun _ => Y) fun _ => R).symm.trans (Equiv.piCongrRight fun _ => e),
    fun y r => funext fun i => he _ _⟩
/-- Reading a table at distinct places. -/
theorem restrict {I J : Type} (B : Type) [Finite J] [Finite B] [Nonempty B] {ι : I → J} (h : ι.Injective) :
    Splits fun (x : J → B) i => x (ι i) := by
  classical
  refine ⟨{j // ¬ j ∈ Set.range ι} → B, Fintype.ofFinite _, inferInstance,
    (((Equiv.ofInjective ι h).arrowCongr (.refl B)).prodCongr (.refl _)).trans
      (Equiv.piEquivPiSubtypeProd (· ∈ Set.range ι) fun _ => B).symm, fun y r => funext fun i => ?_⟩
  simp
theorem sum [Fintype X] [Fintype Y] (hf : Splits f) : ∃ c : ℕ, c ≠ 0 ∧ Fintype.card X = c * Fintype.card Y ∧
    ∀ F : Y → ℝ≥0∞, ∑ x, F (f x) = c * ∑ y, F y := by
  obtain ⟨R, _, _, e, he⟩ := hf
  refine ⟨Fintype.card R, Fintype.card_ne_zero, by rw [← Fintype.card_congr e, Fintype.card_prod, mul_comm], fun F => ?_⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, mul_sum]
  simp only [he, sum_const, card_univ, nsmul_eq_mul]
/-- A byte is its eight bits, here negated. -/
theorem byte : Splits fun (v : Fin 256) (j : Fin 8) => !v.val.testBit j := by
  refine of_bijective ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun v w h => Fin.ext ?_, by simp⟩)
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases c : j < 8
  · exact Bool.not_inj (congrFun h ⟨j, c⟩)
  · have : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (v.isLt.trans_le this), Nat.testBit_lt_two_pow (w.isLt.trans_le this)]
end Splits
end Refine.MoulinLines
