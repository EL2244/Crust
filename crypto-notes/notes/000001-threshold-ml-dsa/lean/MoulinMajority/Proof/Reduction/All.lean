import Common.Hops.Proof.ToolsHold
import Moulin.Proof.Chain.GateAll
import Moulin.Proof.Chain.LawAll
import MoulinMajority.Proof.Reduction.BridgeAll
import MoulinMajority.Proof.Reduction.DitherAll
import MoulinMajority.Proof.Reduction.EndAll
import MoulinMajority.Proof.Reduction.GateAll
import MoulinMajority.Proof.Reduction.MoveAll
import MoulinMajority.Proof.Reduction.OneAll
import MoulinMajority.Proof.Reduction.SetAll
import MoulinMajority.Proof.Reduction.TopJoin
import MoulinMajority.Proof.Reduction.TopNum
import MoulinMajority.Proof.Reduction.TopRows
import MoulinMajority.Proof.Reduction.TopSecret
import MoulinMajority.Witness.IdealSigner.All
namespace MoulinMajority.Reduction
open Moulin.Proof Moulin.Proof.Chain MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Common.Hop (tools lasts)
theorem bound_holds : Bound := bound_of tools (splits tools) (tests tools) (moves_step tools) (plants tools) (guards tools)
  (dithers tools) (tilts tools gates) (sets tools) (swaps tools) ends profiles
theorem claims : Claims := ⟨bound_holds, counted_of tools bound_holds, quantum_of tools bound_holds, host, profiles⟩
theorem all : Claims ∧ SolverCalls ∧ Silent ∧ Witnesses ∧ (Met → Concrete) :=
  ⟨claims, rows tools lasts, silent, witnesses, fun met => figure_of met claims.2.2.1⟩
theorem reduction : Claims ∧ SolverCalls ∧ Silent ∧ Witnesses ∧ Met ∧ Concrete :=
  ⟨all.1, all.2.1, all.2.2.1, all.2.2.2.1, met, all.2.2.2.2 met⟩
end MoulinMajority.Reduction
