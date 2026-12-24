import Model.QM.Defs
import Calls.Solvers
/-! Quantum distinguishers for MLWE and solvers for SelfTargetMSIS, and their meaning in the games of the two problems. -/
namespace Threshold.Quant
open Skel Skel.Q Classical
open E2E (Y Mat Sb Sol)
/-- A quantum distinguisher for MLWE and a quantum solver for SelfTargetMSIS, over points X. A point p with inH p = some x is
the input x of H, the others belong to a spare random oracle; for dist all points do. A call gives 64 bytes. The stream of
SampleInBall is a second oracle of SelfTargetMSIS: the solver is given its table, and Budget does not count its uses. -/
structure QRed : Type 1 where
  X : Type
  inH : X → Option Bytes
  R : Reg X Y
  dist : Mat → List Fields.Fq → QP R X Y Bool
  solve : Sb → Mat → List Fields.Fq → QP R X Y Sol
noncomputable def spare {X : Type} (inH : X → Option Bytes) (τ : Table X Y) (p : X) : Prog Bytes Y (Y × Table X Y) :=
  match inH p with
  | some x => .ask x fun y => .ret (y, τ)
  | none => .coin (lazy (MM.univ Y) τ p) .ret
/-- Their meaning in the games of the two problems. -/
noncomputable def QRed.den (B : QRed) : Red where
  dist M t := ((B.dist M t).den id).out ⟨_, .pure [], lazy (MM.univ Y)⟩
  solve sb M t := (((B.solve sb M t).den id).via (spare B.inH) []).map (·.1)
end Threshold.Quant
