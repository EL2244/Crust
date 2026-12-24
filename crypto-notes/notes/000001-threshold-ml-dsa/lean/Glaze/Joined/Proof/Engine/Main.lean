import Glaze.Joined.Proof.Early.Main
import Glaze.Joined.Proof.Engine.RealTop
import Glaze.Joined.Proof.Engine.Ideal
import Glaze.Joined.Proof.Engine.Top
/-! # Lemma A6 -/
namespace Glaze.Game.Joined.OnEngine

theorem toSession : ToSession := toSession_of defers (fun _ _ _ _ n B ok => real_tie ok n B) fun _ _ _ _ _ _ ok => ideal_tie ok

end Glaze.Game.Joined.OnEngine
