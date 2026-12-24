import SeedEngine.Proof.ChainFolds
import SeedEngine.Proof.ChainTree
import SeedEngine.Proof.CheckLevel
import SeedEngine.Proof.CheckRing
import SeedEngine.Proof.LinkTree

/-! # The check of one ring and the tree under hashed coins -/
namespace SeedEngine.Proof

theorem foldsHashed : FoldsHashed := foldsHashed_of weights levelSound

theorem atOnceHashed : AtOnceHashed := atOnceHashed_of weights

theorem treeHashed : TreeHashed := treeHashed_of treeShape treeSound

end SeedEngine.Proof
