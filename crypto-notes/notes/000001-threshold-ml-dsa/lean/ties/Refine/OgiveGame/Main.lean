import Refine.OgiveGame.Proof.Kits
import Refine.OgiveGame.Proof.Pairs.Top
import Refine.OgiveGame.Proof.Programs.Draws
import Refine.OgiveGame.Proof.Programs.Rows
import Refine.OgiveGame.Proof.Steps
import Refine.OgiveGame.Proof.Three.Top
/-! # The tops on the games of Ogive with the text of the keeper's steps -/
namespace Refine.Ogive.Play
theorem threeCarried : Three.Carried := Three.carried_of Three.same
theorem threeSecure : Three.Secure := Three.secure_of Three.same
theorem pairsCarried : Pairs.Carried := Pairs.carried_of Pairs.same
theorem pairsSecure : Pairs.Secure := Pairs.secure_of Pairs.same
theorem sameRows : Rows := rows_hold
theorem sameDraws : Draws := draws
theorem sameCovers : Covers := covers
theorem sameKits : Kits := Kit.kits
end Refine.Ogive.Play
