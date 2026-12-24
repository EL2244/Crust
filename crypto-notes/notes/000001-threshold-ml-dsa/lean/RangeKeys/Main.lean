import RangeKeys.Proof.Top
import RangeKeys.Proof.ShapesTop
import RangeKeys.Proof.ShapesRows
import RangeKeys.Proof.ShapesSolvers
import RangeKeys.Proof.Outer
import RangeKeys.Proof.Reshares
import RangeKeys.Proof.Seals
import RangeKeys.Proof.Reads
import RangeKeys.Proof.Guards
import RangeKeys.Proof.Guesses
import RangeKeys.Proof.Counts
import RangeKeys.Proof.Once
import RangeKeys.Proof.OneMessage
import RangeKeys.Proof.AtRows
import RangeKeys.Proof.Choose
import RangeKeys.Proof.Reaches
import RangeKeys.Proof.Root
import RangeKeys.Proof.Terms
import RangeKeys.Proof.Quantum
import RangeKeys.Proof.QuantumRows
import RangeKeys.Proof.FullQuantum
import RangeKeys.Proof.ListsTop
import RangeKeys.Proof.ListsSim
import RangeKeys.Proof.ListsCount
import RangeKeys.Proof.ListsQuantum
import RangeKeys.Proof.FullRoot
import RangeKeys.Proof.FullRootQuantum
import RangeKeys.Proof.ListsRoot
import RangeKeys.Proof.HashedRootQuantum
import RangeKeys.Proof.Sampler
import RangeKeys.Proof.DrawBack
import RangeKeys.Proof.ListsMessage
import RangeKeys.Proof.FewTop
import RangeKeys.Proof.FullFew
import RangeKeys.Proof.FewRank
import RangeKeys.Proof.FewRankCount
import RangeKeys.Proof.TightSim
import RangeKeys.Proof.TightCount
import RangeKeys.Proof.TightTop
import RangeKeys.Proof.TightRows
import RangeKeys.Proof.TightQuantum
import RangeKeys.Proof.HashedShapesAfter
import ShortLived.Main
import RangeKeys.Proof.HashedSplit
import RangeKeys.Proof.HashedCollide
import RangeKeys.Proof.HashedFactor
import RangeKeys.Proof.HashedSim
import RangeKeys.Proof.HashedMore
import RangeKeys.Proof.HashedPlain
import RangeKeys.Proof.HashedLazyTop
import RangeKeys.Proof.HashedMessage
import RangeKeys.Proof.HashedRootSolvers
import RangeKeys.Proof.HashedShapesPlain
/-! # The top theorems on range keys -/
namespace RangeKeys.Main
theorem agree : Agree := RangeKeys.agree
theorem layout : Layout := RangeKeys.layout
theorem apart : Apart := apart_holds
theorem oneChallenge : OneChallenge := Once.oneChallenge
theorem oneMessage : OneMessage := Digests.oneMessage
theorem reduces : Reduces := reduces_of outer_holds reshares seals reads guards guesses counts
theorem unforgeable : Unforgeable := unforgeable_of outer_holds reshares seals reads guards guesses counts ShortLived.boundRules
theorem classically : Classically := classically_of outer_holds reshares seals reads guards guesses counts ShortLived.boundRules
theorem quantumly : Quantumly := quantumly_of outer_holds reshares seals reads guards guesses counts ShortLived.boundRules
theorem atRows : AtRows := atRows_of classically
theorem robust : Progress.Robust := Progress.robust
theorem makesKey : Progress.MakesKey := Progress.makesKey
theorem answers : Progress.Answers := Progress.answers
theorem signs : Progress.Signs := Progress.signs
theorem quietly : Progress.Quietly := Progress.quietly
theorem reaches : Progress.Reaches := Progress.reaches
theorem catches : Progress.Catches := Progress.catches
theorem honestPasses : Progress.HonestPasses := Progress.honestPasses
theorem chooses : Progress.Chooses := Progress.chooses
theorem binds : Binds := Terms.binds_of reshares seals reads guards guesses counts ShortLived.boundRules
theorem rangeLeaf : Root.RangeLeaf := Root.rangeLeaf
theorem underRoot : Root.UnderRoot := Root.underRoot binds
theorem stockMeets : Root.StockMeets := Root.stockMeets
theorem solvers : Solver.Solvers := Solver.solvers
theorem atRowsQuantum : Solver.AtRows := Solver.atRows_of quantumly
theorem fullReduces : Full.Reduces := Full.reduces
theorem fullUnforgeable : Full.Unforgeable := Full.unforgeable_of unforgeable
theorem fullClassically : Full.Classically := Full.classically_of classically
theorem fullQuantumly : Full.Quantumly := Full.quantumly_of unforgeable
theorem fullAtRows : Full.AtRows := Full.atRows_of atRows
theorem fullSolves : Full.Solves := Full.solves
theorem fullSolvers : Full.Solvers := Full.solvers
theorem fullAtRowsQuantum : Full.AtRowsQuantum := Full.atRowsQuantum_of fullQuantumly
theorem samplers : Full.Samplers := Full.samplers
theorem maskOnce : Full.MaskOnce := Full.maskOnce
theorem hops : Lists.Hops := ⟨outer_holds, reshares, seals, reads, guards, guesses, counts, ShortLived.boundRules⟩
theorem oneList : Lists.OneList := Lists.oneList_of hops
theorem listsFew : Lists.FewSessions := Lists.few_of hops Lists.ranks Lists.rankCounts
theorem listsReduces : Lists.Reduces := Lists.reduces_of Lists.splits Lists.simulates Lists.counts Lists.opens
theorem listsUnforgeable : Lists.Unforgeable := Lists.unforgeable_of listsReduces listsFew
theorem listsQuantumly : Lists.Quantumly := Lists.quantumly_of listsUnforgeable
theorem listsClassically : Lists.Classically := Lists.classically_of hops Lists.ranks Lists.rankCounts listsReduces
theorem listsAtRows : Lists.AtRows := Lists.atRows_of listsClassically
theorem listsSolves : Lists.Solves := Lists.solves
theorem listsAtRowsQuantum : Lists.AtRowsQuantum := Lists.atRowsQuantum_of listsQuantumly
theorem fullLeaf : FullRoot.FullLeaf := FullRoot.fullLeaf
theorem fullUnderRoot : FullRoot.UnderRoot := FullRoot.underRoot binds
theorem fullRootSolvers : FullRoot.Solvers := FullRoot.solvers
theorem samplerFits : Sampler.Fits := Sampler.fits
theorem drawBack : Sampler.Back := Sampler.back_holds
theorem drawGives : Sampler.Gives := Sampler.gives
theorem samplerTables : Sampler.Tables := Sampler.tables
theorem atSampler : Sampler.AtRows := Sampler.atRows fullAtRows
theorem atSamplerQuantum : Sampler.AtRowsQuantum := Sampler.atRowsQuantum fullAtRowsQuantum
theorem listsOneMessage : Lists.OneMessage := Lists.Message.oneMessage
theorem listsFewClassically : Lists.FewClassically := Lists.few_counted hops Lists.ranks Lists.rankCounts
theorem fullUnforgeableFew : Full.UnforgeableFew := Full.unforgeableFew_of hops Lists.ranks Lists.rankCounts
theorem fullClassicallyFew : Full.ClassicallyFew := Full.classicallyFew_of hops Lists.ranks Lists.rankCounts
theorem fullAtRowsFew : Full.AtRowsFew := Full.atRowsFew_of fullClassicallyFew
theorem fullSolversFew : Full.SolversFew := Full.solversFew
theorem tightReduces : Tight.Reduces := Tight.reduces_of hops Tight.together Tight.manyCounts
theorem tightFull : Tight.FullRules := Tight.fullRules_of hops Tight.together Tight.manyCounts ShortLived.Many.boundRules
theorem tightFullClassically : Tight.FullClassically :=
  Tight.fullClassically_of hops Tight.together Tight.manyCounts ShortLived.Many.boundRules
theorem tightFullAtRows : Tight.FullAtRows := Tight.fullAtRows_of tightFullClassically
theorem tightFullAtRowsQuantum : Tight.FullAtRowsQuantum := Tight.fullAtRowsQuantum_of tightFull
theorem tightLists : Tight.ListsRules :=
  Tight.listsRules_of hops Tight.together Tight.manyCounts ShortLived.Many.boundRules listsReduces
theorem tightListsQuantumly : Tight.ListsQuantumly := Tight.listsQuantumly_of tightLists
theorem tightListsClassically : Tight.ListsClassically :=
  Tight.listsClassically_of hops Tight.together Tight.manyCounts ShortLived.Many.boundRules listsReduces
theorem tightListsAtRows : Tight.ListsAtRows := Tight.listsAtRows_of tightListsClassically
theorem tightListsAtRowsQuantum : Tight.ListsAtRowsQuantum := Tight.listsAtRowsQuantum_of tightListsQuantumly
theorem tightSolves : Tight.Solves := Tight.solves
theorem hashedReduces : Hashed.Reduces := Hashed.reduces_of Hashed.splits Hashed.collides Hashed.factors Hashed.simulates
theorem hashedUnforgeable : Hashed.Unforgeable := Hashed.unforgeable_of hashedReduces listsFew
theorem hashedAtRows : Hashed.AtRows := Hashed.atRows_of hops Lists.ranks Lists.rankCounts hashedReduces
theorem hashedAtRowsQuantum : Hashed.AtRowsQuantum := Hashed.atRowsQuantum_of hops Lists.rankCounts hashedReduces hashedUnforgeable
theorem hashedTightAtRows : Hashed.TightAtRows :=
  Hashed.tightAtRows_of hops Tight.together Tight.manyCounts ShortLived.Many.boundRules hashedReduces
theorem hashedTightAtRowsQuantum : Hashed.TightAtRowsQuantum :=
  Hashed.tightAtRowsQuantum_of hops Tight.together Tight.manyCounts ShortLived.Many.boundRules hashedReduces
theorem hashedSolves : Hashed.Solves := Hashed.solves
theorem hashedMet : Hashed.Met := Hashed.met
theorem hashedOneMessage : Hashed.OneMessage := Hashed.Message.oneMessage
theorem hashedDraws : Hashed.Lazy.Draws := Hashed.Lazy.draws
theorem hashedLazyUnforgeable : Hashed.Lazy.Unforgeable :=
  Hashed.Lazy.unforgeable_of hops Lists.rankCounts hashedReduces hashedUnforgeable
theorem hashedLazySolves : Hashed.Lazy.Solves := Hashed.Lazy.solves
theorem plainFormulas : Hashed.Plain.Formulas := Hashed.Plain.formulas
theorem plainParses : Hashed.Plain.Parses := Hashed.Plain.parses
theorem plainMet : Hashed.Plain.Met := Hashed.Plain.met
theorem plainAtRows : Hashed.Plain.AtRows := Hashed.Plain.atRows_of hashedDraws hashedAtRows hashedTightAtRows
theorem plainAtRowsQuantum : Hashed.Plain.AtRowsQuantum :=
  Hashed.Plain.atRowsQuantum_of hashedDraws hashedAtRowsQuantum hashedTightAtRowsQuantum
theorem shapesReduce : Shapes.Reduces := Shapes.reduces
theorem shapesUnforgeable : Shapes.Unforgeable := Shapes.unforgeable_of listsUnforgeable tightLists
theorem shapesAtRows : Shapes.AtRows := Shapes.atRows_of listsAtRows
theorem shapesRest : Shapes.Rest := Shapes.rest
theorem shapesSolves : Shapes.Solves := Shapes.solves
theorem shapesFit : Shapes.Fits := Shapes.fits
theorem shapesPlain : Shapes.Plain := Shapes.plain
theorem shapesTightAtRows : Shapes.TightAtRows := Shapes.tightAtRows_of tightListsAtRows
theorem shapesAtRowsQuantum : Shapes.AtRowsQuantum := Shapes.atRowsQuantum_of shapesUnforgeable Common.Hop.rulesMeet
theorem shapesSolversAfter : Shapes.SolvesAfter := Shapes.solvesAfter
theorem hashedShapesReduce : HashedShapes.Reduces := HashedShapes.reduces
theorem hashedShapesUnforgeable : HashedShapes.Unforgeable := HashedShapes.unforgeable_of hashedUnforgeable
theorem hashedShapesAtRows : HashedShapes.AtRows := HashedShapes.atRows_of hashedAtRows hashedTightAtRows
theorem hashedShapesAtRowsQuantum : HashedShapes.AtRowsQuantum := HashedShapes.atRowsQuantum_of hops Lists.rankCounts
  Tight.together Tight.manyCounts ShortLived.Many.boundRules hashedReduces hashedUnforgeable
theorem hashedShapesOnce : HashedShapes.UnforgeableOnce := HashedShapes.unforgeableOnce_of hashedLazyUnforgeable
theorem plainShapesAtRows : Hashed.Plain.ShapedAtRows := Hashed.Plain.shapedAtRows_of hashedDraws hashedShapesAtRows
theorem plainShapesAtRowsQuantum : Hashed.Plain.ShapedAtRowsQuantum :=
  Hashed.Plain.shapedAtRowsQuantum_of hashedDraws hashedShapesAtRowsQuantum
theorem hashedShapesSolves : HashedShapes.Solves := HashedShapes.solves
theorem hashedShapesSolvesAfter : HashedShapes.SolvesAfter := HashedShapes.solvesAfter
theorem listsLeaf : ListsRoot.ListsLeaf := ListsRoot.listsLeaf
theorem listsUnderRoot : ListsRoot.UnderRoot := ListsRoot.underRoot listsUnforgeable tightLists
theorem listsRootAtRows : ListsRoot.AtRows := ListsRoot.atRows listsUnderRoot listsAtRows tightListsAtRows
theorem listsStockMeets : ListsRoot.StockMeets := ListsRoot.stockMeets
theorem hashedLeaf : HashedRoot.HashedLeaf := HashedRoot.hashedLeaf
theorem hashedUnderRoot : HashedRoot.UnderRoot := HashedRoot.underRoot
theorem hashedRootUnforgeable : HashedRoot.Unforgeable := HashedRoot.unforgeable hashedUnderRoot hashedLazyUnforgeable
theorem hashedRootAtRows : HashedRoot.AtRows := HashedRoot.atRows hashedUnderRoot hashedAtRows hashedTightAtRows
theorem hashedRootAtRowsQuantum : HashedRoot.AtRowsQuantum := HashedRoot.atRowsQuantum hops Lists.rankCounts Tight.together
  Tight.manyCounts ShortLived.Many.boundRules hashedReduces hashedUnforgeable hashedUnderRoot
theorem hashedRootSolvers : HashedRoot.Solvers := HashedRoot.solvers
theorem hashedRootForger : HashedRoot.RootForger := HashedRoot.rootForger
theorem hashedStockMeets : HashedRoot.StockMeets := HashedRoot.stockMeets
end RangeKeys.Main
