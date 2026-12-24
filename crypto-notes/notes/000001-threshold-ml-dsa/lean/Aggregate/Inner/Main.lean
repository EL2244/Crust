import Aggregate.Inner.Proof.ModuleForm
import Aggregate.Inner.Proof.Relation.Table
import Aggregate.Inner.Proof.RingCheck.Top
import Aggregate.Inner.Proof.Tables.Pinned
import Aggregate.Inner.Proof.Verifier.Mod
/-! The theorems on the inner proof. The claims stand in `Aggregate.Inner.Statement` and the files below it. -/
namespace Aggregate.InnerProof
theorem ringCheck : (Iop.Mod.PartsStmt ∧ Iop.Mod.RoundStmt ∧ Iop.Mod.FrontAStmt ∧ Iop.Mod.LinesStmt ∧
    Iop.Mod.LinkOneStmt ∧ Iop.Mod.LinkWeightStmt ∧ Iop.Mod.FrontLiveStmt) ∧ Iop.Mod.FrontBStmt ∧
    Iop.Mod.FrontBLiveStmt :=
  Iop.Mod.front_top
theorem errors : Rounds.Errors :=
  Rounds.errors
theorem verifier : Iop.Mod.MachineStmt ∧ Iop.Mod.MachineLiveStmt ∧ Iop.Mod.MachineLinesStmt ∧ Iop.Mod.StepStmt ∧
    Iop.Mod.BaseStmt ∧ Iop.Mod.BaseLiveStmt ∧ Iop.Mod.BaseTypesStmt :=
  Iop.Mod.base_all
theorem rounds : Iop.Mod.PinnedTablesStmt ∧ Iop.Mod.PinnedStmt ∧ Iop.Mod.PinnedLiveStmt :=
  Iop.Mod.pinned_all
theorem goodTable : Iop.Mod.TableStmt :=
  Iop.Mod.table_all
end Aggregate.InnerProof
