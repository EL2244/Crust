import Sylvanite.Proof.Impl.Final.QClaims
import Sylvanite.Proof.Math.Live.QEnd
/-! The honest run of api.rs for a quantum chooser. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Code
open Final Bridge Hash Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {D : Data C N} {id : U8}
  (r : ∀ O (h : Hashing O), @ApiRefines O h id D.spec) (twice) (h : ∀ O, Hashing O) {M : Reg Bytes} (ok)
include r

theorem qhonest_mean (A : _ → _ → (Qrom M).Prog _) :
    mean (fun O => (qfixed O M).run ((api D id twice (h O)).honestIn (M := qfixed O M) ok A) false) =
      (Qrom M).run (D.spec.honestIn ok A) false := by
  let L : (Qrom M).Slices := Model.Slices.rom.extend _ _ _
  rw [← L.mean_apply, ← D.spec.mapLeak_honestIn ok noAttempt]
  exact mean_congr fun O => congrArg (· false)
    (Scheme.Refines.honestIn (L.fixed O) (r O (h O) twice).some ok A)

theorem qblinds_mean (A : (Qrom M).Prog _) :
    mean (fun O => (qfixed O M).run ((api D id twice (h O)).blindsIn (M := qfixed O M) ok A) false) =
      (Qrom M).run (D.spec.blindsIn ok A) false := by
  let L : (Qrom M).Slices := Model.Slices.rom.extend _ _ _
  rw [← L.mean_apply, ← D.spec.mapLeak_blindsIn ok noAttempt]
  exact mean_congr fun O => congrArg (· false)
    (Scheme.Refines.blindsIn (L.fixed O) (r O (h O) twice).some ok A)

end Sylvanite.Impl.Code
