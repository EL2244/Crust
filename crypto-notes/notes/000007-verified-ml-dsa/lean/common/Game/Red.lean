import Game.Answers
import Lang.Machine
import Fips.Verify
import Problems.Cut
/-! The reductions of the statement of security. -/
namespace MlDsa
open Skel
open Problems (Y Mat Sb Sol advMLWE succSTM)
/-- A distinguisher for MLWE and a solver for SelfTargetMSIS. -/
structure Red : Type 1 where
  dist : Mat → List Modular.Fq → Dist Bool
  solve : Sb → Mat → List Modular.Fq → Prog Bytes Y Sol
end MlDsa
