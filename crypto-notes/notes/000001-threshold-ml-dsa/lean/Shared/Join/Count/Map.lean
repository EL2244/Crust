import Common.Laws
open Common

noncomputable section
namespace Shared.Join
open Function
open scoped ENNReal Classical

section Product
variable {ι : Type} [Fintype ι] {X : ι → Type}

theorem tsum_prod_pi (f : ∀ i, X i → ℝ≥0∞) : ∑' ω : ∀ i, X i, ∏ i, f i (ω i) = ∏ i, ∑' a, f i a := by
  revert X
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {X : ι → Type} (f : ∀ i, X i → ℝ≥0∞),
    ∑' ω : ∀ i, X i, ∏ i, f i (ω i) = ∏ i, ∑' a, f i a) ?_ ?_ ?_ ι
  · intro α β _ e ih X f
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← (Equiv.piCongrLeft X e).tsum_eq, ← e.prod_comp fun i => ∑' a, f i a, ← ih fun a => f (e a)]
    refine tsum_congr fun ω => ?_
    rw [← e.prod_comp]
    simp
  · intro X f
    simp
  · intro α _ ih X f
    rw [← (Equiv.piOptionEquivProd (β := X)).symm.tsum_eq, ENNReal.tsum_prod', Fintype.prod_option,
      ← ih fun a => f (some a), ← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    rw [Fintype.prod_option]
    rfl

def prodLaw (p : ∀ i, PMF (X i)) : PMF (∀ i, X i) :=
  ⟨fun ω => ∏ i, p i (ω i), ENNReal.summable.hasSum_iff.2 (by rw [tsum_prod_pi]; simp [PMF.tsum_coe])⟩

theorem prodLaw_apply (p : ∀ i, PMF (X i)) (ω : ∀ i, X i) : prodLaw p ω = ∏ i, p i (ω i) := rfl

theorem each_eq_prodLaw {n : ℕ} {Y : Type} (p : Fin n → PMF Y) : each n p = prodLaw (X := fun _ => Y) p := by
  ext v
  rw [each_apply, prodLaw_apply]

end Product

end Shared.Join
