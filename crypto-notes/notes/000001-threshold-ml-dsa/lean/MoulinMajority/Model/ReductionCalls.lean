import Common.Hops.Statement.Solver
import Moulin.Model.ReductionCalls
import MoulinMajority.Model.Reduction
/-! # The oracle calls of the two solvers -/
noncomputable section
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Shared.Games Common
open Common.Hop (Solver)
def SolverCalls : Prop := ∀ C κ,
  Solver ((oneKey C κ).comp ((keyFree C).comp (toMLWE C))) Call.isOra (fun _ => false)
    (fun B => (toMLWE C).run ((keyFree C).run ((oneKey C κ).run B))) (fun s => ((), (s.2.1.1, s.2.1.2.1), s.2.2.set))
    (Written C ·.2.2) 2 106 True ∧
  Solver ((oneKey C κ).comp ((keyFree C).comp (toSelfTarget C))) Call.isOra (fun _ => true)
    (fun B => (toSelfTarget C).run ((keyFree C).run ((oneKey C κ).run B))) (fun s => ((), (s.2.1.1, s.2.1.2.1), s.2.2.set))
    (Written C ·.2.2) 2 106 True
end MoulinMajority.Reduction
