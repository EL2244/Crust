import Common.Hops.Proof.Eval
import Rime.Proof.Core.Spec
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.BoundSessions.Model
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal

section
variable {Q α : Type} {R : Q → Type}
theorem cut_keeps (p : Q → Bool) (d : α) {c : Q → Bool} {A : Prog Q R α} :
    ∀ {m} (n : ℕ), Law.Calls c A m → Law.Calls c (Roster.Core.cut p d A n) m := by
  induction A with
  | ret a => intros; trivial
  | draw l k ih => exact fun n h b s => ih b n (h b s)
  | ask x k ih =>
    intro m n h
    unfold Roster.Core.cut
    split_ifs
    · trivial
    · exact ⟨h.1, fun r => ih r _ (h.2 r)⟩
theorem cut_calls (p : Q → Bool) (d : α) (A : Prog Q R α) : ∀ n, Law.Calls p (Roster.Core.cut p d A n) n := by
  induction A with
  | ret a => intros; trivial
  | draw l k ih => exact fun n b _ => ih b n
  | ask x k ih =>
    intro n
    unfold Roster.Core.cut
    split_ifs with e
    · trivial
    · refine ⟨?_, fun r => ih r _⟩
      cases h : p x
      · simp
      · have : n ≠ 0 := fun z => e ⟨h, z⟩
        simp; omega
end
end Rime.BoundSessions.Model
