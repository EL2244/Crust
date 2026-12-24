import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Ciphertexts
open Common
noncomputable section
namespace Graupel.Proof.Actual
open Classical Finset Function
open Graupel.Proof.Sign (Engine)
open Graupel (Streams)
open Graupel.Proof.Up (Setup Table)
open Graupel (RQ)

theorem same_modulus : Q = Q := by decide +kernel
theorem element_eq (c : Vec 60 ZQ) : coefficientElement c = RQ.ofCoefficients fun k => ZMod.ringEquivCongr same_modulus (c k) := by
  obtain ⟨v, rfl⟩ : ∃ v : Vec 60 ℤ, c = fun k => (v k : ZQ) := ⟨fun k => (c k).valMinAbs, funext fun _ => (ZMod.coe_valMinAbs _).symm⟩
  simp only [map_intCast, coefficientElement, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  refine Eq.trans ?_ (ofCoefficients_cast v).symm
  simp only [ringElement, RingOk.element, map_sum, map_zsmul]

end Graupel.Proof.Actual
