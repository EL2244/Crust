import Nilas.ReadsOn.Wide.Statement
import Nilas.ReadsOn.Proof
import Fips204.ReadsOn.Wide.Proof
namespace Nilas.ReadsOn.Wide.Main
theorem step : Step := fun _ _ _ _ _ _ _ _ _ hI hc => _root_.ReadsOn.Wide.within_lazy _ (calls_run hI hc (calls_wins hI)) le_rfl
theorem games : Games := fun P I n _ _ _ _ _ _ hI mv hv =>
  have c := counts n hI mv
  (_root_.ReadsOn.games_at _root_.ReadsOn.Wide.mass (hash I.PK P.b).wide c.2.1 hv c.2.2).mono (add_le_add c.1.le le_rfl)
end Nilas.ReadsOn.Wide.Main
