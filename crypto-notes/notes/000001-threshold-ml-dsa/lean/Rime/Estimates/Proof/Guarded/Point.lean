import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Estimates.Strict.Point
open Classical Function Shared.GamesRime Common
open scoped ENNReal

theorem calls_list {Q α ι : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} {l : List ι} {f : ι → Prog Q R α}
    (h : ∀ i, Law.Calls c (f i) n) : Law.Calls c (l.mapM f) (l.length * n) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    rw [List.mapM_cons]
    exact calls_le (h i) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp [Nat.succ_mul, add_comm])
end Rime.Estimates.Strict.Point
