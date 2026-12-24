import Graupel.Proof.BindBasis
import Graupel.Proof.BindLagrange
import Graupel.Proof.BindSlot
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Polynomial Graupel.Reshare.Range
open scoped ENNReal

def scalar : ZMod Q →+* RQ := ZMod.castHom (ringChar.dvd (R := RQ) (by
  rw [← map_natCast (Ideal.Quotient.mk _)]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _))) RQ
theorem coefs_add (x y : RQ) (k : Fin 15360) : coefs (x + y) k = coefs x k + coefs y k := by
  obtain ⟨v, rfl⟩ := ringElement_surjective x
  obtain ⟨w, rfl⟩ := ringElement_surjective y
  rw [← red_add, coefs_red, coefs_red, coefs_red, Pi.add_apply, Int.cast_add]
def coefAt (k : Fin 15360) : RQ →+ ZMod Q := AddMonoidHom.mk' (coefs · k) (coefs_add · · k)
theorem coefs_scalar (a : ZMod Q) (x : RQ) (k : Fin 15360) : coefs (scalar a * x) k = a * coefs x k := by
  obtain ⟨d, rfl⟩ := ZMod.natCast_zmod_surjective a
  rw [map_natCast, coefs_mul]
def mix (T : Finset ℕ) (f : ℕ → RQ) (z : ℕ) : RQ := ∑ j ∈ T, scalar ((node (ZMod Q) T j).eval (z : ZMod Q)) * f j
theorem coefs_mix (T : Finset ℕ) (f : ℕ → RQ) (z : ℕ) (k : Fin 15360) :
    coefs (mix T f z) k = ∑ j ∈ T, (node (ZMod Q) T j).eval (z : ZMod Q) * coefs (f j) k :=
  (map_sum (coefAt k) _ _).trans (sum_congr rfl fun _ _ => coefs_scalar _ _ k)
theorem shares_mix {T H : Finset ℕ} (h0 : 0 < #T) (f : ℕ → RQ) (h : ∀ i ∈ H, f i = mix T f i) :
    Shares #T H f (mix T f 0) := by
  have ev (z : ℕ) : (∑ j ∈ T, (node (ZMod Q) T j).map scalar * C (f j)).eval (z : RQ) = mix T f z := by
    simp only [eval_finsetSum, eval_mul, eval_C, mix, eval_map, ← map_natCast scalar z, eval₂_at_apply]
  refine ⟨_, lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_mul_C_le ..).trans
    (natDegree_map_le.trans (node_degree T hj))) (by omega), ?_, fun i hi => (ev i).trans (h i hi).symm⟩
  rw [← ev 0, Nat.cast_zero]

end Graupel.Proof.Bind
