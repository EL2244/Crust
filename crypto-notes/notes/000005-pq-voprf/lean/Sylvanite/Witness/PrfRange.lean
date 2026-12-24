import Sylvanite.Proof.Math.Protocol.Omu.IdealAlg
import Sylvanite.Proof.Math.Nizk.Prob
import Sylvanite.Proof.Math.Privacy.Close
import Sylvanite.Spec.Lemmas.Math.Sampler.Uniform
/-!
The ideal world of `prfAdv` has the range of the symbol: one answer of the PRF is within `1/p` of a uniform
root of unity, so no adversary with one query has more advantage.
-/
open ENNReal
namespace Sylvanite.Witness.PrfRange
open Privacy Nizk Polynomial
variable (P : Params)

theorem chi_close (a : P.F) : Close (P.p : ℝ≥0∞)⁻¹ ((U P.F).map fun k => P.chi (k + a)) ((U P.Mu).map Subtype.val) := by
  classical
  have e : (U P.F).map (Equiv.addRight a) = U _ := by ext y; rw [map_equiv_apply]; simp
  have hp := P.primep.out.two_le
  have hlg := P.hlg
  have g0 : 0 < P.g := Nat.pos_of_ne_zero fun h => by rw [h] at hlg; omega
  refine .of_le fun E => ?_
  rw [show ((U P.F).map fun k => P.chi (k + a)) = ((U P.F).map (Equiv.addRight a)).map P.chi from
    (PMF.map_comp ..).symm, e, Pr_map, Pr_map]
  refine (Pr_mono' _ (F := fun z => (∃ y ∈ Finset.univ.filter fun y : P.Mu => E y, P.chi z = y) ∨ z = 0)
    fun z h => or_iff_not_imp_right.2 fun n => ⟨⟨P.chi z, ?_⟩, by simpa using h, rfl⟩).trans
    ((Pr_or ..).trans (add_le_add ?_ (by rw [Pr_U_eq, ZMod.card])))
  · rw [Params.chi, ← pow_mul, mul_comm, show P.l * P.g = P.p - 1 by omega, ZMod.pow_card_sub_one_eq_one n]
  refine (Pr_exists_mem_le_card _ _ _ (ε := (P.l : ℝ≥0∞)⁻¹) fun y _ => ?_).trans_eq
    (by rw [Pr_U, P.card_Mu, div_eq_mul_inv])
  refine (Pr_U_le_of_card _ (nthRoots P.g (y : P.F)).toFinset fun z h => by
    simpa [mem_nthRoots g0, Params.chi] using h).trans ?_
  have c : ((nthRoots P.g (y : P.F)).toFinset.card : ℝ≥0∞) ≤ P.g := by
    exact Nat.cast_le.2 ((Multiset.toFinset_card_le _).trans (card_nthRoots P.g (y : P.F)))
  rw [ZMod.card, ENNReal.div_le_iff (by simp; omega) (by simp), mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simpa using P.l_ne_zero)) (.inl (by simp))]
  exact (mul_le_mul' c le_rfl).trans (by exact_mod_cast (by rw [mul_comm]; omega : P.g * P.l ≤ P.p))

theorem one_query (a : P.F) (k : P.F → PMF Bool) :
    prfAdv P (.query a fun r => Comp.coin (k r)) ≤ (P.p : ℝ≥0∞)⁻¹ := by
  have e : (U (P.F → P.Mu)).map (· a) = U P.Mu := by
    ext y; rw [← Pr_eq_apply, ← Pr_eq_apply, Pr_map]; exact Pr_U_coord a (· = y)
  have := (chi_close P a).bind_same k (· = true)
  rw [← e, PMF.map_comp, PMF.bind_map, PMF.bind_map, Pr_eq_apply, Pr_eq_apply] at this
  simp only [prfAdv, adv, Comp.eval, Comp.coin, PMF.bind_pure, sup_le_iff, tsub_le_iff_left]
  exact this

end Sylvanite.Witness.PrfRange
