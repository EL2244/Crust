import Sylvanite.Spec.Math.Quantum.OmuDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.LocalInst
import Sylvanite.Spec.PlayReductions
import Sylvanite.Spec.Select
import Sylvanite.Spec.Math.Oracle.Tape
import Sylvanite.Spec.Lemmas.Math.Protocol.Decrypt
/-! The data of the reductions from KeyGen to uniform symbols for a quantum experiment. -/
open ENNReal
namespace Sylvanite.Suite
open Quantum Params
open Sylvanite.Comp hiding pure
variable {S : Suite} {M : Reg S.Q}

/-- The data of the reductions for this experiment. -/
noncomputable def After.toPlay (B : S.After M) (X : S.pk.Sim) (Z : PMF X.Z)
    (resample : S.P.MatA → PMF S.H.RA) (DL : PMF S.Logs) : S.Play := ⟨B.sym, X, Z, resample, DL⟩

end Sylvanite.Suite
