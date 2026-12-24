import Sylvanite.Spec.Math.Protocol.ConcreteGauss
import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteBeta
import Sylvanite.Spec.Lemmas.Math.Protocol.ConcreteSmall
import Sylvanite.Spec.Math.Protocol.Honest
/-!
The fit conditions `BlindFits` for the concrete samplers of `w`, `r` and `β`, and the theorem `bounded` that under
them, and bounds on `β` and `w`, the concrete suite is `Bounded`.
-/
open scoped ENNReal
namespace Sylvanite.Consts
open Privacy Sample Spec.Sample

variable {P : Params} (C : Consts P)

/-- The calls for `w`, `r` and `β` are covered by the theorems and fit in their streams. -/
structure BlindFits : Prop where
  w : C.GaussFits C.ladW (P.m * P.N)
  r : C.GaussFits C.ladR (P.n * P.N)
  β : cosetOk C.ladβ C.κβ (P.m * P.N) = true
  βB : cosetWords C.ladβ (P.m * P.N) ≤ 17 * C.B

variable {C} (N : Proofs P C.hashes)

theorem bounded (h : C.BlindFits) {βMax : ℕ}
    (hβ : (∑ i, |Neg.coeff P.t i|) * (C.ladβ.bound / 2 ^ C.κβ + 3) ≤ βMax)
    (hw : 2 * ((C.ladW.bound.toNat : ℤ) + (∑ k, |Neg.coeff P.t k|) * P.compErr P.dv) < P.q)
    (hq : 2 * βMax < P.q) : (C.suite N).Bounded C.ladW.bound.toNat βMax := by
  have hb := h.β
  simp only [cosetOk, gaussOk, Bool.and_eq_true, decide_eq_true_eq] at hb
  exact ⟨Dw_abs N h.w.lad_ok,
    fun μ β hβ' γ c k => (C.beta_abs N hb.1.1.1.1.1 hb.1.1.1.2 hb.1.1.2 μ β hβ' γ c k).trans hβ,
    hw, hq⟩

end Sylvanite.Consts
