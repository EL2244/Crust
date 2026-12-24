import Pingo.Game.Inner.Attempts.Run
import Pingo.Game.Inner.Attempts.Plain
import Pingo.Game.Inner.Attempts.Drawer
import Pingo.Game.Inner.Attempts.Toss
import Pingo.Game.Inner.Attempts.Score
import Pingo.Game.Inner.Attempts.Opens
import Pingo.Game.Inner.Attempts.Part

/-! # Pingo: stage 14 is the simulator over the game on attempts -/
namespace Pingo.Game
open Attempts

theorem Attempts.joined {Γ : Family} (G : Setting Γ) (x : Inner Γ) : Joined G x := by
  cases x
  case read => exact joined_read G _ _
  case pool => exact joined_pool G _ _
  case coins => exact joined_coins G _
  case kappa => exact joined_kappa G _ _ _
  case point => exact joined_point G _ _
  case toss => exact joined_toss G _ _ _ _
  case opens => exact joined_opens G _ _ _
  case score => exact joined_score G _ _ _ _ _
  case prove => exact joined_prove G _ _ _
  case coin => exact joined_coin G _ _ _
  case part => exact joined_part G _ _ _
  case respond => exact joined_respond G _ _
  case tryKey => exact joined_tryKey G _ _ _
  all_goals first | exact joined_unit G _ trivial | exact joined_unif G _ trivial
theorem attempts : Attempts :=
  of_joined (fun _ => Attempts.joined) fun _ G A _ => JointTest.Test.clean_le (drawer_draws G) A
end Pingo.Game
