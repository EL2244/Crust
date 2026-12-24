import RangeKeys.ReadsOn.Wide.Statement
import RangeKeys.ReadsOn.Proof
import Fips204.ReadsOn.Wide.Proof
namespace RangeKeys.ReadsOn.Wide.Main
theorem step : Step := by
  intro G B X w h 𝒜 k n m hA hk
  have := calls_game h hA hk
  generalize k + (B.n + n + G.D) * w + 2 * n + 4 * m = c at this ⊢
  exact _root_.ReadsOn.Wide.within_lazy (hash B X).wide this le_rfl
theorem games : Games := fun _ B X _ h _ _ _ _ hA hv =>
  have c := counts h hA
  (_root_.ReadsOn.games_at _root_.ReadsOn.Wide.mass (hash B X).wide c.2.1 hv c.2.2).mono (add_le_add c.1.le le_rfl)
end RangeKeys.ReadsOn.Wide.Main
