import Ml87.Glaze.Joined.Proof.Early.Main
import Ml87.Glaze.Joined.Proof.Engine.RealTop
import Ml87.Glaze.Joined.Proof.Engine.Ideal
import Ml87.Glaze.Joined.Proof.Engine.Top
-- A copy of `Glaze.Joined.Proof.Engine.Main` at the constants of ML-DSA-87.
/-! # Lemma A6 -/
namespace Glaze.Game.Joined.OnEngine

theorem toSession : ToSession := toSession_of defers (fun _ _ _ _ n B ok => real_tie ok n B) fun _ _ _ _ _ _ ok => ideal_tie ok

end Glaze.Game.Joined.OnEngine
