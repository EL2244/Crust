import Nilas.Proof.SentTop
import Nilas.Witness.Count
/-! # The game on responses can be won, and a refused Answer changes nothing in its count -/
noncomputable section
namespace Nilas.Sent.Witness
open Nilas Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps Nilas.Count Nilas.Sent
variable {P : Params} {I : SigScheme Bytes fun _ => Out}
theorem keepsFinished (a : Rho × Mat) (g : State P I) (ℓ n ops) :
    Leaves (fun y => ∀ p v j, Late.FinishedOn a y.2 p v j ↔ Late.FinishedOn a g p v j) (Nilas.host P I a (.answer ℓ n ops) g) := by
  have k (r : Run I.PK P.b) : Leaves (fun x => x.2.p = r.p ∧ x.2.vouch a = r.vouch a) (answer P a n ops r) := by
    unfold answer
    split
    · exact leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ => leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ =>
        leaves_seq _ fun _ => leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ => leaves_seq _ fun _ =>
          leaves_ite (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine (leaves_onRun ℓ g k).mono fun y hy p v j => ?_
  rcases hy with rfl | ⟨r, r', er, -, x, e⟩
  · rfl
  · rw [e]
    unfold Late.FinishedOn
    by_cases c : j = ℓ
    · subst c
      simp only [update_self, er, Option.some.injEq, exists_eq_left']
      rw [x.1, x.2]
    · simp only [update_of_ne c]
/-- Through the game's own host, at any state: a refused Answer changes nothing in the clause on responses. -/
theorem refusedKeepsFew (a : Rho × Mat) (t : Noted P I) (ℓ n ops p v msg m) :
    Leaves (fun y => y.1.isOk = false → (Sent.Few a y.2 p v msg m ↔ Sent.Few a t p v msg m))
      (Sent.host P I a (.inl (.answer ℓ n ops)) t) := by
  refine Leaves.map _ (Leaves.map _ ((keepsFinished a t.1.1 ℓ n ops).mono fun y h no => ?_))
  have no' : y.1.isOk = false := no
  simp only [Sent.Few, note, no', Bool.false_eq_true, if_false, h]
/-- If the identity scheme binds nothing, an adversary that asks no party wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h : P.T ≤ 128) :
    1 ≤ Sent.chance P Nilas.Witness.lax 1 (Leak.quiet P Nilas.Witness.lax (Nilas.Witness.forger P)) :=
  (Count.Witness.canBeWon P h2 h).ge.trans (Sent.covers_all P _ 1 _).2
end Nilas.Sent.Witness
