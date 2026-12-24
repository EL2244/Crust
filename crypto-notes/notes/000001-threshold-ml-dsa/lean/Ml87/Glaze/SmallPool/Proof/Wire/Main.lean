import Ml87.Glaze.Joined.Proof.Wire.Main
import Ml87.Glaze.SmallPool.Proof.Wire.Names
import Ml87.Glaze.SmallPool.Proof.Wire.Nets
import Ml87.Glaze.SmallPool.Proof.Wire.Plays
import Ml87.Glaze.SmallPool.Proof.Wire.Real
import Ml87.Glaze.SmallPool.Proof.Wire.Top
-- At the constants of ML-DSA-87.
/-! # Lemma A6 on real messages

The steps of the same file of the joined form that read the layout, for both families. -/
namespace Glaze.Game.Joined.OnEngine.Wire.Squares

theorem toSession : ToSession := toSession_of defers (fun _ _ _ _ r n B ok => real_tie ok (plays ok r) n B) fun _ _ _ _ r n B ok => ideal_tie ok (nets ok r) n B
end Glaze.Game.Joined.OnEngine.Wire.Squares
