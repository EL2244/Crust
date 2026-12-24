import Common.Hops.Statement.Solver
import Rime.Proof.Box.Sort
open Common.Hop
noncomputable section
namespace Rime.Core
open Classical Function Shared.Games Shared.GamesRime Common
def Codes : Prop := ∀ j : ℕ, 1 ≤ j →
  (∀ ℓ : Line, Coded Tries.Call.isOra Call.isOra (Single.passing ℓ) j) ∧
  (∀ (ρ : Row) (W : World ρ.n), Coded Sums.Call.isOra Call.isOra (Many.passing ρ W) j) ∧
  ∀ t : Rounding, Coded (Call.isOra (t := t)) (fun _ => false) (fun d x => lower (reading d x)) j ∧
    Coded (Call.isOra (t := t)) (fun _ => true) (fun d x => upper (reading d x)) j
theorem coded : Codes := fun j hj =>
  have s (G : Type) [AddCommGroup G] (code : (β : Type) → β → G) := sorts G (fun _ => code Out) j hj
  ⟨fun ℓ G _ code => ⟨fun z => z.elim, fun _ z => z.elim, (s G code).1 ℓ _ _ _ (fun _ _ => rfl) fun _ _ => rfl⟩,
    fun ρ W G _ code => ⟨fun z => z.elim, fun _ z => z.elim, (s G code).2.1 ρ W _ _ _ (fun _ _ => rfl) fun _ _ => rfl⟩,
    fun t => ⟨fun G _ code => ⟨fun _ => code Out, fun _ _ h => h, ((s G code).2.2 t _ fun _ _ => rfl).1 _⟩,
      fun G _ code => ⟨fun z => z.elim, fun _ z => z.elim, ((s G code).2.2 t _ fun _ _ => rfl).2 _⟩⟩⟩
end Rime.Core
