import Sylvanite.Proof.Math.Quantum.Equiv
import Sylvanite.Proof.Math.Quantum.Q1
import Sylvanite.Spec.Lemmas.Math.Quantum.SearchMore
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Quantum.Search
/-! Starting from the zero state, any `KProg` keeps the state zero at every step. -/
open ENNReal
namespace Sylvanite

namespace Quantum

theorem always_zero {B α : Type} [Fintype B] (m : KProg B α) : Always m (fun _ φ => φ = 0) 0 := by
  induction m with
  | pure a => rfl
  | query i k ih => intro j; rw [map_zero]; exact ih j
  | sample p k ih => exact fun b _ => ih b

end Quantum
end Sylvanite
