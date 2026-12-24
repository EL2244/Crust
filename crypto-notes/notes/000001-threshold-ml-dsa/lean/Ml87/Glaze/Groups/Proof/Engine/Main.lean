import Ml87.Glaze.Groups.Proof.Early.Main
import Ml87.Glaze.Groups.Proof.Engine.RealTop
import Ml87.Glaze.Groups.Proof.Engine.Ideal
import Ml87.Glaze.Groups.Proof.Engine.Top
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Main` for keys on small groups.
/-! # Lemma A6 -/
namespace Glaze.Game.Joined.OnEngine

theorem toSession : ToSession := toSession_of defers (fun _ _ _ _ n B ok => real_tie ok n B) fun _ _ _ _ _ _ ok => ideal_tie ok

end Glaze.Game.Joined.OnEngine
