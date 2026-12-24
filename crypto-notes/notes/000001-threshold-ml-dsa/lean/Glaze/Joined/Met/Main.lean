import Glaze.Joined.Witness.Met
import Glaze.Joined.Witness.SignsKeyed
/-! # The joined form of Glaze on ML-DSA-65: the premises can be met -/
namespace Glaze.Joined

theorem keyTestsMet : Game.Joined.KeyTestsMet := _root_.Glaze.Game.Joined.Check.keyTestsMet
theorem together : Game.Joined.Together := _root_.Glaze.Game.Joined.together
theorem signsKeyed : Game.Joined.SignsKeyed := _root_.Glaze.Game.Joined.signsKeyed
theorem keyMet : Game.Joined.KeyMet := _root_.Glaze.Game.Joined.keyMet

end Glaze.Joined
