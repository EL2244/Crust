import Flurry.ReadsOn.Wide.Statement
import Flurry.ReadsOn.Proof
import Fips204.ReadsOn.Wide.Proof
namespace Flurry.ReadsOn.Wide.Main
theorem step : Step := fun _ _ _ S _ _ _ _ _ _ _ N0 bd mv hq =>
  _root_.ReadsOn.Wide.within_random _ (calls_game S N0 bd mv hq) (Common.World.rom_pr _).le
theorem games : Games := fun _ _ _ S _ _ _ _ _ _ _ N0 bd mv hv =>
  have c := counts S N0 bd mv
  (_root_.ReadsOn.games_at _root_.ReadsOn.Wide.mass hash.wide c.2.1 hv c.2.2).mono (add_le_add c.1.le le_rfl)
end Flurry.ReadsOn.Wide.Main
