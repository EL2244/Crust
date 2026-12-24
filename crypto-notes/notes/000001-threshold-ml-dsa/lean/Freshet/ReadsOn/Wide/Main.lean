import Freshet.ReadsOn.Wide.Statement
import Freshet.ReadsOn.Proof
import Fips204.ReadsOn.Wide.Proof
namespace Freshet.ReadsOn.Wide.Main
theorem step : Step := by
  intro G w h v 𝒜 qh qm hh hm E
  have := calls_game h v hh hm E
  generalize qh + (G.N + qm + G.D) * w + 4 * qm + 4 = c at this ⊢
  exact _root_.ReadsOn.Wide.within_lazy (hash G).wide this le_rfl
end Freshet.ReadsOn.Wide.Main
