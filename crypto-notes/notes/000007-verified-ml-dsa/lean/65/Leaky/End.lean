import Leaky.Key
import Leaky.Replies
/-! The end theorems on the algorithm that shows more than the programs do. -/
namespace MlDsa.Signer.Leaky
open Skel Join

/-- **Unforgeability**, weak and strong, for many keys. -/
theorem secure : Secure (fun _ : Unit => exec) (fun _ _ => 0) reduce := fun s A q k n _ hq hk hn => by
  rw [J.wins_unit]
  exact J.prog_le s _ (Cover.budget_mapQ (fun _ => Nat.le_refl _) hq) (Cover.budget_mapQ (fun _ => Nat.le_refl _) hk)
    (Cover.budget_mapQ (fun _ => Nat.le_refl _) hn)
/-- The same against quantum adversaries. -/
theorem secureQ : SecureQ (fun _ : Unit => exec) (fun _ _ => 0) reduceQ := fun s G A x q k n e he hP _ hq hk hn => by
  rw [J.wins_unit, ← through_id, through_den _ x fun _ _ => rfl]
  exact J.prog_leQ s (through_bud _ hP hq (sup_le hq) hk hn) he
end MlDsa.Signer.Leaky
