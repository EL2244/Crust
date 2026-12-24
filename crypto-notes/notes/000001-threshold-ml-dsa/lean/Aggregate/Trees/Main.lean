import Aggregate.Trees.Proof.Bounds
import Aggregate.Trees.Proof.Complete
import Aggregate.Trees.Proof.Core.Main
import Aggregate.Trees.Proof.CoreFold
import Aggregate.Trees.Proof.Costed
import Aggregate.Trees.Proof.Decode
import Aggregate.Trees.Proof.Fold
import Aggregate.Trees.Proof.Good
import Aggregate.Trees.Proof.Ideal
import Aggregate.Trees.Proof.Middle
import Aggregate.Trees.Proof.Outer
import Aggregate.Trees.Proof.Sum
import Aggregate.Trees.Proof.Top
import Aggregate.Trees.Proof.Wrap
import Aggregate.Trees.Proof.Zero
/-! The theorems on the tree of proofs. The claims stand in the files of `Aggregate.Trees.Statement`. -/
namespace Aggregate.Tree
theorem rules : Rules :=
  Proof.rules
theorem middleFidelity : MiddleFidelity :=
  Proof.middleFidelity
theorem outerFidelity : OuterFidelity :=
  Proof.outerFidelity
theorem enters : Enters :=
  Proof.enters
theorem descends : Descends :=
  Proof.descends
theorem coreRows : Core.RowsStmt :=
  Core.core_rows
theorem coreFollows : Core.FollowsStmt :=
  Core.core_follows
theorem coreDoomed : Core.DoomedStmt :=
  Core.core_doomed
theorem foldRows : Core.FoldStmt :=
  Core.fold_rows
theorem extracts : Extracts :=
  Proof.extracts
theorem accepts : Accepts :=
  Proof.accepts
theorem headline : Headline :=
  Proof.headline
theorem headlineQuantum : HeadlineQuantum :=
  Proof.headlineQuantum
theorem onDemand : OnDemand :=
  Proof.onDemand
theorem weighted : Weighted :=
  Proof.weighted
theorem places : Places :=
  Proof.places
theorem opened : Opened :=
  Proof.opened
theorem goodTable : GoodTable :=
  Proof.goodTable
theorem tupleControls : TupleControls :=
  Proof.tupleControls
theorem premiseControls : PremiseControls :=
  Proof.premiseControls
theorem foldsShown : FoldsShown :=
  Proof.foldsShown
theorem idealFolds : IdealFolds :=
  Proof.idealFolds
theorem zeroShown : ZeroShown :=
  Proof.zeroShown
theorem idealZero : IdealZero :=
  Proof.idealZero
theorem middleShown : MiddleShown :=
  Proof.middleShown
theorem idealMiddle : IdealMiddle :=
  Proof.idealMiddle
theorem middleControls : MiddleControls :=
  Proof.middleControls
theorem whole : Whole :=
  Proof.whole
theorem idealDepthZero : IdealDepthZero :=
  Proof.idealDepthZero
theorem printed : Printed :=
  Proof.printed
theorem complete : Complete :=
  Proof.complete
theorem zeroBad : ZeroBad :=
  Proof.zeroBad
-- Not in the index: The cost is free and its players are classical runs on a state over all hash functions, so no cost is stated at which its last term bounds a quantum forger.
theorem wholeQuantum : WholeQuantum :=
  Proof.wholeQuantum
theorem lends : Lends :=
  Proof.lends
theorem writes : Writes :=
  Proof.writes
theorem printedCosted : PrintedCosted :=
  Proof.printedCosted
theorem wholeCosted : WholeCosted :=
  Proof.wholeCosted
theorem zeroRooted : ZeroRooted :=
  Proof.zeroRooted
theorem atTreeGame : AtTreeGame :=
  Proof.atTreeGame
theorem admits : Admits :=
  Proof.admits
end Aggregate.Tree
