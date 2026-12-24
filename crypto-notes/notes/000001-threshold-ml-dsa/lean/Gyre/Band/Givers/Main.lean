import Gyre.Band.Givers.Proof
import Gyre.Band.Records.Main
import Gyre.Records.GiversMain
/-! # Wide masks with resharing, honest givers agree: the theorems -/
namespace Gyre.Band.Givers.Main

theorem realizes : Realizes := realizes_of Gyre.Reshare.Main.carries
theorem unforgeable : Unforgeable := unforgeable_of realizes
theorem onLinks : OnLinks := onLinks_of (Records.Givers.Main.hides Engine.good) unforgeable
theorem agreeIdeal : Gyre.Reshare.Givers.Agree Engine.band := Gyre.Reshare.Givers.Main.agree Engine.good
theorem agree : Records.Givers.Agree Engine.band := Records.Givers.Main.agree Engine.good
theorem trueShare : Records.Givers.TrueShare Engine.band := Records.Givers.Main.trueShare Engine.good
theorem joined : Gyre.Records.Givers.Joined Engine.band := Gyre.Records.Givers.joined_of trueShare Gyre.Band.Records.Main.keeps
end Gyre.Band.Givers.Main
