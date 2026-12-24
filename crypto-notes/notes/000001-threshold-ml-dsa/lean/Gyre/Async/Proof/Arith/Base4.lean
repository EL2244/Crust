import Gyre.Async.Proof.Arith.Base3
open Common.Coin

noncomputable section
namespace Gyre.Async.Arith
open Classical Finset
open scoped ENNReal

variable {Q Q' α β γ σ : Type}
open Gyre.Async.Arith.Base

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
theorem dist_map_unif [Fintype β] [Nonempty β] (f : β → α) (T : Table) :
    law (f <$> unif β) T = (PMF.uniformOfFintype β).map f := by
  rw [map_def, dist_unif_bind]; rfl
end Base

theorem Eqv.unif_equiv [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (e : β ≃ γ) (k : γ → P α) :
    Eqv (unif γ >>= k) (unif β >>= fun b => k (e b)) := fun k' T => by
  rw [bind_assoc, bind_assoc, dist_unif_bind, dist_unif_bind, uniform_bind_equiv e]
theorem Eqv.unif_bijective [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] {e : β → γ} (he : Function.Bijective e)
    (k : γ → P α) : Eqv (unif γ >>= k) (unif β >>= fun b => k (e b)) := Eqv.unif_equiv (Equiv.ofBijective e he) k
theorem Eqv.unif_prod [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ] (k : β × γ → P α) :
    Eqv (unif (β × γ) >>= k) (unif β >>= fun b => unif γ >>= fun c => k (b, c)) := fun k' T => by
  simp only [bind_assoc, dist_unif_bind]
  rw [uniform_bind_prod]
theorem Eqv.unif_pi {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] [Fintype γ] [Nonempty γ]
    (f : ι → β → α) (g : ι → γ → α)
    (h : ∀ i, (PMF.uniformOfFintype β).map (f i) = (PMF.uniformOfFintype γ).map (g i)) :
    Eqv ((fun b i => f i (b i)) <$> unif (ι → β)) ((fun c i => g i (c i)) <$> unif (ι → γ)) := by
  refine Eqv.of_dist ((NoAsk.unif _).map _) ((NoAsk.unif _).map _) ?_
  rw [dist_map_unif, dist_map_unif]
  ext v
  simp only [uniform_map_pi, h]
theorem Eqv.unif_comp {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype β] [Nonempty β]
    {e : κ → ι} (he : Function.Injective e) (k : (κ → β) → P α) :
    Eqv (unif (ι → β) >>= fun b => k (b ∘ e)) (unif (κ → β) >>= k) := by
  let s : κ ⊕ {i // i ∉ Set.range e} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective e he) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range e))
  let E := ((s.symm.arrowCongr (Equiv.refl β)).trans (Equiv.sumArrowEquivProdArrow _ _ β)).symm
  have hE (v w) : E (v, w) ∘ e = v := by
    funext j
    have : s.symm (e j) = .inl j := s.symm_apply_eq.2 rfl
    simp [E, this]
  refine (Eqv.unif_equiv E _).trans ((Eqv.unif_prod _).trans (Eqv.bind_right fun v _ => ?_))
  simp only [hE]
  exact Eqv.drop _ _

end Gyre.Async.Arith
