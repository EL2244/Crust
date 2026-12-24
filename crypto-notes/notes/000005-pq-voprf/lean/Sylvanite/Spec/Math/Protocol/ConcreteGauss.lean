import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteStrm
import Sylvanite.Spec.Math.Sample.Total
import Sylvanite.Spec.Lemmas.Math.Sample.Bound
import Sylvanite.Spec.Math.Privacy.Ideal
import Sylvanite.Spec.Math.Renyi.Mask
import Sylvanite.Spec.Lemmas.Math.Projection.Main
import Sylvanite.Spec.Lemmas.Eqns.Spec.Concrete
/-! Fit conditions and coefficient bounds for the Gaussian samplers of the concrete suite. -/
namespace Sylvanite.Consts

open scoped ENNReal
open Privacy Spec.Sample Sample

variable {P : Params} (C : Consts P)

/-- A call of `gauss` that the theorems cover and that fits in the stream. -/
structure GaussFits (lad : Ladder) (n : ℕ) : Prop where
  ok : gaussOk lad n = true
  fits : gaussWords lad n ≤ 17 * C.B

variable {C} {lad : Ladder}

theorem GaussFits.lad_ok {n : ℕ} (h : C.GaussFits lad n) : lad.ok = true := by
  have := h.ok; simp only [gaussOk, Bool.and_eq_true] at this; exact this.1

theorem gaussV_abs (hl : lad.ok = true) {r : ℕ} (s : Strm C.B) (i : Fin r) (k : Fin P.N) :
    |Neg.coeff (C.gaussV lad r s i) k| ≤ lad.bound := by
  rw [gaussV, elt, Neg.coeff_ofCoeff, List.getD_eq_getElem?_getD]
  cases hx : (gauss lad (r * P.N) (s.take (gaussWords lad (r * P.N))))[i * P.N + k]? with
  | none => simpa using bound_nonneg hl
  | some x => exact gauss_abs hl _ _ x (List.mem_of_getElem? hx)

theorem gaussVs_abs (hl : lad.ok = true) {r : ℕ} {w : Fin P.G → Fin r → P.Rz}
    (hw : w ∈ (piPMF fun _ : Fin P.G => Strm.law C.B (C.gaussV lad r)).support) (γ i k) :
    |Neg.coeff (w γ i) k| ≤ (lad.bound.toNat : ℤ) := by
  rw [PMF.mem_support_iff, piPMF_apply, Finset.prod_ne_zero_iff] at hw
  obtain ⟨s, -, hs⟩ := (PMF.mem_support_map_iff _ _ _).1
    ((PMF.mem_support_iff _ _).2 (hw γ (Finset.mem_univ _)))
  rw [← hs, Int.toNat_of_nonneg (bound_nonneg hl)]
  exact gaussV_abs hl s i k

variable (N : Proofs P C.hashes)

/-- The `w` field of `Suite.Bounded`, with `wMax = ladW.bound`. -/
theorem Dw_abs (hl : C.ladW.ok = true) : ∀ w ∈ (C.suite N).Dw.support, ∀ γ i k,
    |Neg.coeff (w γ i) k| ≤ (C.ladW.bound.toNat : ℤ) := fun _ hw => gaussVs_abs hl hw

end Sylvanite.Consts
