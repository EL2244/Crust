import Sylvanite.Spec.Math.Protocol.Bytes.FactsExpand
import Sylvanite.Spec.Concrete
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Privacy.Close
/-! The matrix that a seed expands to is uniform, given success. -/
open ENNReal PMF
namespace Sylvanite
open Privacy

theorem le_fibre {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] {f : X → Option Y} {x y}
    (hx : f x = some y)
    (h : (uniformOfFintype X).map f (some y) ≤ (Fintype.card Y : ℝ≥0∞)⁻¹) :
    (Fintype.card X : ℝ≥0∞)⁻¹ ≤ (Fintype.card Y : ℝ≥0∞)⁻¹ * fibre f y x := by
  classical
  have hm : x ∈ Finset.univ.filter fun x => f x = some y := by simp [hx]
  have hne : (Finset.univ.filter fun x => f x = some y).Nonempty := ⟨x, hm⟩
  rw [fibre, dif_pos hne, uniformOfFinset_apply_of_mem _ hm]
  set n := (Finset.univ.filter fun x => f x = some y).card
  have hn : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨x, hm⟩).ne'
  have : (uniformOfFintype X).map f (some y) = n * (Fintype.card X : ℝ≥0∞)⁻¹ := by
    simp only [PMF.map_apply, uniformOfFintype_apply, tsum_fintype, n, eq_comm (a := some y)]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  calc _ = n * (Fintype.card X : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
        rw [mul_right_comm, ENNReal.mul_inv_cancel hn (by simp), one_mul]
    _ ≤ _ := by rw [← this]; gcongr

namespace Consts
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

theorem expandsUniformly (hq : P.q ≤ 2 ^ C.qb) (hb : C.qb ≤ 64) (hB : P.N * 256 ≤ 17 * C.B) :
    (C.suite N).ExpandsUniformly C.resample := by
  classical
  intro (r : Fin P.n × Fin P.n → Strm C.B) (A : P.MatA) (hr : C.toA r = some A)
  unfold toA at hr
  split_ifs at hr with hs
  have hA : ∀ ij, C.unifN (r ij) = some (C.intt.symm (A ij.1 ij.2)) := fun ij => by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hs ij)
    rw [← Option.some.inj hr]; simp [hv]
  have hc : Fintype.card P.MatA = ∏ _ij : Fin P.n × Fin P.n, Fintype.card (Fin P.N → ZMod P.q) := by
    rw [← Fintype.card_pi]
    exact Fintype.card_congr ((Equiv.curry _ _ _).symm.trans
      (Equiv.arrowCongr (Equiv.refl _) C.intt.toEquiv.symm))
  change uniformOfFintype (Fin P.n × Fin P.n → Strm C.B) r ≤
    uniformOfFintype P.MatA A * C.resample A r
  rw [uniformOfFintype_apply, uniformOfFintype_apply, hc, Fintype.card_pi, resample, piPMF_apply,
    Nat.cast_prod, Nat.cast_prod, 
    ENNReal.prod_inv_distrib (fun _ _ _ _ _ => .inr (ENNReal.natCast_ne_top _)),
    ENNReal.prod_inv_distrib (fun _ _ _ _ _ => .inr (ENNReal.natCast_ne_top _)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod' fun ij _ => le_fibre (hA ij) ?_
  have := (Sampler.reads_vec P.q C.qb P.N).uniform_run_blocks hB
  exact (DFunLike.congr_fun this _).trans_le (by simpa using Sampler.vec_some_le hq hb P.N _)

end Consts
end Sylvanite
