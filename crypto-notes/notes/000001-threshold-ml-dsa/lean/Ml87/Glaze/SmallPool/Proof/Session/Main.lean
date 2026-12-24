import Ml87.Glaze.SmallPool.Proof.Session.RealTop
import Ml87.Glaze.SmallPool.Proof.Session.Ideal
import Ml87.Glaze.SmallPool.Proof.Session.Top
-- At the constants of ML-DSA-87.
/-! # Lemma A6 for both families -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Squares

theorem toSession : ToSession := toSession_of defers (fun _ _ _ _ n B ok => real_tie ok n B) fun _ _ _ _ _ _ ok => ideal_tie ok

end Glaze.Game.Joined.OnEngine.Squares
