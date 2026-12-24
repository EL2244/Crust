import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Sess
open Classical Finset Function Shared.GamesRime Common
variable {Q α ι : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ}
theorem calls_mapM {l : List ι} {f : ι → Prog Q R α} (h : ∀ i, Law.Calls c (f i) n) : Law.Calls c (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact calls_le (h i) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul]; omega)
end Rime.Estimates.Sess
