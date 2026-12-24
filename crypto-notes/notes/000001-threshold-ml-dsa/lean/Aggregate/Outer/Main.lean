import Aggregate.Honest.Proof.Complete
import Aggregate.Inner.Proof.ModuleForm
import Aggregate.Outer.Proof.Built
import Aggregate.Outer.Proof.ClaimFold.All
import Aggregate.Outer.Proof.Compile
import Aggregate.Outer.Proof.Constraints.Batch
import Aggregate.Outer.Proof.Constraints.Lem
import Aggregate.Outer.Proof.Constraints.Rows
import Aggregate.Outer.Proof.Decoder.All
import Aggregate.Outer.Proof.Decoder.Search
import Aggregate.Outer.Proof.Decoder.Top
import Aggregate.Outer.Proof.Fold.All
import Aggregate.Outer.Proof.Indices.Top
import Aggregate.Outer.Proof.Keccak.Top
import Aggregate.Outer.Proof.Keyed
import Aggregate.Outer.Proof.MessageClaim.Top
import Aggregate.Outer.Proof.Named
import Aggregate.Outer.Proof.Opening.Complete
import Aggregate.Outer.Proof.Opening.List
import Aggregate.Outer.Proof.Opening.Main
import Aggregate.Outer.Proof.Solver
import Aggregate.Outer.Proof.Systems.Top
import Aggregate.Outer.Proof.Verifier.Of
import Aggregate.Outer.Proof.Verifier.Top
import Aggregate.Outer.Statement.FieldInstances
/-! The theorems on the outer proof. The claims stand in `Aggregate.Outer.Statement` and the files below it. -/
namespace Aggregate.Outer
theorem fields : Iop.Fields.WordsStmt ∧ Iop.Fields.FieldsStmt ∧ Iop.Fields.EmbedStmt ∧ Iop.Fields.PartsStmt ∧
    Iop.Fields.PointsStmt :=
  Iop.Fields.tower_all
theorem foldLemmas : Iop.FoldLineStmt ∧ Iop.FoldFewStmt ∧ Iop.FoldNearStmt ∧ Iop.FoldFarStmt ∧ Iop.FoldFoldStmt ∧
    Iop.FoldListStmt :=
  Iop.fold_all
theorem opening : Iop.OpeningStmt ∧ Iop.OpeningListStmt ∧ Iop.OpeningCompleteStmt :=
  ⟨Iop.opening_sound, Iop.opening_list, Iop.opening_complete⟩
theorem keccakLayers : Iop.Keccak.LayersStmt ∧ Iop.Keccak.LayersCompleteStmt :=
  ⟨Iop.Keccak.layers_sound, Iop.Keccak.layers_complete⟩
theorem rowChecks : Iop.SwitchStmt ∧ Iop.RowsStmt ∧ Iop.BatchStmt ∧ Iop.ExtendsStmt ∧ Iop.FrontStmt ∧
    Iop.FrontCompleteStmt :=
  ⟨Iop.front_switch, Iop.front_rows, Iop.front_batch, Iop.front_extends, Iop.front_front, Iop.front_complete⟩
theorem verifier : Iop.TabLamStmt ∧ Iop.CoreStmt ∧ Iop.CoreCompleteStmt :=
  ⟨Iop.core_tabLam, Iop.core_sound, Iop.core_complete⟩
theorem rounds : Iop.Mod.Systems.RoundsStmt ∧ Iop.Mod.Systems.RunsStmt ∧ Iop.Mod.Systems.ExtStmt ∧
    Iop.Mod.Systems.FoldStmt :=
  ⟨Iop.Mod.Systems.rounds_all, Iop.Mod.Systems.runs_all, Iop.Mod.Systems.ext_all, Iop.Mod.Systems.fold_all⟩
theorem decoder : Iop.Decoder.InterpStmt ∧ Iop.Decoder.RootStmt ∧ Iop.Decoder.JoinStmt ∧ Iop.Decoder.ExtGSStmt ∧
    Iop.Decoder.ExtRbrStmt :=
  ⟨Iop.Decoder.interp, Iop.Decoder.root, Iop.Decoder.join_list, Iop.Decoder.ext_gs, Iop.Decoder.ext_rbr⟩
theorem interpolation : Iop.Koetter.KoetterStmt :=
  Iop.Decoder.koetter_solves
theorem rootSearch : Iop.RootSearch.StripStmt ∧ Iop.RootSearch.FindsStmt ∧ Iop.RootSearch.WidthStmt ∧
    Iop.RootSearch.SizeStmt ∧ Iop.RootSearch.GcdStmt ∧ Iop.RootSearch.TraceStmt :=
  Iop.RootSearch.search_all
theorem claimFold : Iop.ClaimFold.GammaStmt ∧ Iop.ClaimFold.CubeStmt ∧ Iop.ClaimFold.RoundStmt ∧
    Iop.ClaimFold.LastStmt ∧ Iop.ClaimFold.ApartStmt ∧ Iop.ClaimFold.FoldStmt ∧ Iop.ClaimFold.CompleteStmt ∧
    Iop.ClaimFold.ManyStmt ∧ Iop.ClaimFold.FigureStmt :=
  Iop.ClaimFold.many_all
theorem messageClaim : Iop.MessageClaim.CodeStmt ∧ Iop.MessageClaim.ClaimStmt ∧ Iop.MessageClaim.ClosedStmt :=
  ⟨Iop.MessageClaim.message_code, Iop.MessageClaim.message_claim, Iop.MessageClaim.message_closed⟩
theorem messageJoins : Rounds.Joins :=
  Rounds.joins
theorem indices : Iop.Mod.Indices.ClassStmt ∧ Iop.Mod.Indices.IndicesStmt ∧ Iop.Mod.Indices.CoverStmt ∧
    Iop.Mod.Indices.InnerProofStmt ∧ Iop.Mod.Indices.RenameStmt :=
  Iop.Mod.Indices.index_all
theorem compile : Compile :=
  Proof.compile
theorem compileChains : CompileChains :=
  Proof.compile_chains
theorem keyedCalls : KeyedCalls :=
  Proof.keyedCalls
theorem extractsClassical : Extracts :=
  Proof.extracts_all
theorem extractsQuantum : ExtractsQuantum :=
  Proof.extracts_quantum
theorem closed : Closed :=
  Proof.closed
theorem extractsClosed : ExtractsClosed :=
  Proof.extracts_closed
theorem koetterServes : KoetterServes :=
  Proof.koetterServes
theorem complete : Complete :=
  Proof.complete
theorem compileNamed : CompileNamed :=
  Proof.compileNamed
end Aggregate.Outer
