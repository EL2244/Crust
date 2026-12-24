import Rime.Proof.Oracle.Lifted.Base
noncomputable section
namespace Rime.Estimates.Control
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Shared.Games.Lifted (leaves_fixed leaves_bind leaves_any leaves_true)
theorem leaves_each {Q β : Type} {R : Q → Type} : ∀ (n : ℕ) (P : Fin n → β → Prop) (f : Fin n → Prog Q R β),
    (∀ m, Leaves (P m) (f m)) → Leaves (fun z : Fin n → β => ∀ m, P m (z m)) (each n f)
  | 0, _, _, _ => fun m => m.elim0
  | n + 1, P, _, h => leaves_bind (h 0) fun _ hx => leaves_bind (leaves_each n (fun m => P m.succ) _ fun m => h m.succ)
      fun _ hv m => Fin.cases hx hv m
end Rime.Estimates.Control
