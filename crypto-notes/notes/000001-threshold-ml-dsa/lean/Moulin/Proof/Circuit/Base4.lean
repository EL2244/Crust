import Mathlib

noncomputable section
namespace Shared.Circuit
open Classical Finset
open scoped ENNReal

variable {Q Q' α β γ σ : Type}

namespace Base
theorem uniform_bind_prod [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (f : β × γ → PMF α) :
    (PMF.uniformOfFintype (β × γ)).bind f =
      (PMF.uniformOfFintype β).bind fun b => (PMF.uniformOfFintype γ).bind fun c => f (b, c) := by
  ext a
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply]
  rw [ENNReal.tsum_prod', Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _))]
  simp only [← ENNReal.tsum_mul_left, mul_assoc]
theorem uniform_map_pi {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (f : ι → β → α) (v : ι → α) :
    (PMF.uniformOfFintype (ι → β)).map (fun b i => f i (b i)) v = ∏ i, (PMF.uniformOfFintype β).map (f i) (v i) := by
  simp only [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_ite_zero, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
  simp only [funext_iff, mem_univ, forall_const]
end Base

end Shared.Circuit
