import Sylvanite.Spec.Math.Protocol.ConcreteSmall
/-!
Given a long enough random stream, `cbdMat` yields a matrix of independent CBD(2) ring elements, and the suite's
secret distribution `η` equals `cbdElt`.
-/
open scoped ENNReal
namespace Sylvanite
open PMF Privacy Spec.Sample Sample

namespace Consts
variable {P : Params} (C : Consts P) (N : Proofs P C.hashes)

theorem cbdMat_law_elt (r : ℕ) {κ : Type} [Fintype κ] {c : ℕ} (ix : κ ≃ Fin c)
    (hB : (r * c * P.N + 15) / 16 ≤ 17 * C.B) :
    Strm.law C.B (C.cbdMat r ix) = piPMF fun _ => piPMF fun _ => cbdElt P := by
  let e : (Fin r × κ) × Fin P.N ≃ Fin (r * c * P.N) :=
    ((((Equiv.refl _).prodCongr ix).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans
      finProdFinEquiv
  have h1 := Strm.law_take hB fun w => toFn (r * c * P.N) (cbd2 (r * c * P.N) w)
  rw [Sample.cbd2_law (by omega)] at h1
  have h2 := piPMF_map (fun _ : Fin r × κ => piPMF fun _ : Fin P.N => cbd2Law)
    fun _ => (Neg.ofCoeff : (Fin P.N → ℤ) → P.Rz)
  unfold cbdElt
  rw [← piPMF_curry, ← h2, ← piPMF_curry, ← piPMF_comp_equiv e, ← h1]
  simp only [PMF.map_comp]
  congr 1; funext s i k
  simp only [cbdMat, elt, Matrix.of_apply, Function.comp, Function.curry]
  congr 1; funext j
  congr 1
  simp [e]; ring

/-- The secret ring elements have independent CBD(2) coefficients. -/
theorem eta_law (hB : (P.N + 15) / 16 ≤ 17 * C.B) : (C.suite N).η = cbdElt P := by
  have h := congrArg (PMF.map fun M : Matrix (Fin 1) (Fin 1) P.Rz => M 0 0)
    (C.cbdMat_law_elt 1 (Equiv.refl (Fin 1)) (by simpa using hB))
  rw [PMF.map_comp] at h
  refine h.trans (PMF.ext fun y => ?_)
  have := Privacy.map_equiv_apply (piPMF fun _ : Fin 1 => piPMF fun _ : Fin 1 => cbdElt P)
    ((Equiv.funUnique _ _).trans (Equiv.funUnique _ _)) y
  refine Eq.trans this ?_
  simp

/-- One stream gives a matrix of independent secrets. -/
theorem cbdMat_law (r : ℕ) {κ : Type} [Fintype κ] {c : ℕ} (ix : κ ≃ Fin c)
    (h1 : (P.N + 15) / 16 ≤ 17 * C.B) (hB : (r * c * P.N + 15) / 16 ≤ 17 * C.B) :
    Strm.law C.B (C.cbdMat r ix) = (C.suite N).ηMat (Fin r) κ := by
  rw [C.cbdMat_law_elt r ix hB, Suite.ηMat, C.eta_law N h1]; rfl

end Consts
end Sylvanite
