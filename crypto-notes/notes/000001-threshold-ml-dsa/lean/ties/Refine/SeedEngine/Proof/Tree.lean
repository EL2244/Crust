import Refine.SeedEngine.Proof.Tree.Prove
import Refine.SeedEngine.Proof.Tree.Follow
import Refine.SeedEngine.Proof.Tree.Witness
import Refine.SeedEngine.Proof.Powers
/-! # The tree of the link. The imports hold coins_holds, follows_holds and the claims on powers -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

theorem honestParts_holds : HonestParts := honestParts
theorem proves_holds : Proves := proves

end Refine.SeedEngine.Proof
