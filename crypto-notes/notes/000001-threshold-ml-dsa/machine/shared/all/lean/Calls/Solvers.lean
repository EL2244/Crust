import Calls.Answers
import Lang.Machine
import Fips.Verify
import Calls.Types
import Model.Smooth.Cond5
/-! Reductions to MLWE and SelfTargetMSIS. -/
namespace Threshold
open Skel
open E2E (Y Mat Sb Sol advMLWE succSTM)
/-- A distinguisher for MLWE and a solver for SelfTargetMSIS. -/
structure Red : Type 1 where
  dist : Mat → List Fields.Fq → Dist Bool
  solve : Sb → Mat → List Fields.Fq → Prog Bytes Y Sol
end Threshold
