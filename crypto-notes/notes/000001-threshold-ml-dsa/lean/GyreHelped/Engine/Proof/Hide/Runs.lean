import GyreHelped.Engine.Proof.Hide.Program
import GyreHelped.Engine.Proof.Check.Natural
import GyreHelped.Engine.Proof.Check.Follow
/-! # Plans of a batch along a view: nodes, shows and covers

Two plans that a map of held values sends to one plan stand at the same kind of node after any inputs (`same_of_map`). A
circuit's plan after any inputs has either fed the circuit some rounds and stands at the rest of it, or the circuit has ended and
the continuation runs on the rest of the inputs, or it has stopped (`plan_run_cases`). -/
noncomputable section
namespace GyreHelped.Engine.Hide
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {κ : ℕ} {S S' S'' α β γ γ' : Type}

theorem same_of_map {c : Plan κ S α} {c₁ : Plan κ S' β} (f : S → S'') (f₁ : S' → S'') (g : α → γ) (g₁ : β → γ)
    (h : c.map f g = c₁.map f₁ g₁) : Same c c₁ := by
  cases c <;> cases c₁ <;> simp only [Plan.map, Plan.deal.injEq, Plan.show.injEq, Plan.list.injEq, Plan.coin.injEq,
    Plan.sealed.injEq, Plan.echo.injEq, Plan.take.injEq, Plan.pass.injEq, reduceCtorEq] at h <;> simp only [Same]
  all_goals first
    | trivial
    | exact ⟨h.1, h.2.1⟩
    | exact h.1
    | (have := congrArg List.length h.1; simpa using this)
    | (have := congrArg (List.map Prod.snd) h.1; simpa [Function.comp_def] using this)

/-- The inputs of rounds. -/
def shownInputs (os : List (List (Fin κ → Fq))) : List (Input κ) := os.map .shown

theorem fed_nil (c : Circ κ S α) : Fed c [] := by cases c <;> trivial

theorem feed_nil (c : Circ κ S α) : feed c [] = (c, []) := by cases c <;> rfl

theorem shownInputs_cons (o : List (Fin κ → Fq)) (os : List (List (Fin κ → Fq))) :
    shownInputs (o :: os) = .shown o :: shownInputs os := rfl

/-- A circuit's plan after inputs `W`: the circuit has been fed the rounds `os` and the plan stands at the rest; or the circuit
ended after the rounds `os` and its continuation runs on the rest `W₃`; or the plan has stopped. -/
theorem plan_run_cases (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) :
    ∀ (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) (W : List (Input κ)),
      (∃ os, W = shownInputs os ∧ Fed c os ∧ (c.plan k log).run W = (feed c os).1.plan k (log ++ (feed c os).2)) ∨
      (∃ os W₃ a, W = shownInputs os ++ W₃ ∧ Fed c os ∧ (feed c os).1 = .ret a ∧
        (c.plan k log).run W = (k a (log ++ (feed c os).2)).run W₃) ∨
      (c.plan k log).run W = .stop
  | c, log, [] => Or.inl ⟨[], rfl, fed_nil c, by rw [feed_nil]; simp [Plan.run]⟩
  | .ret a, log, W => Or.inr (Or.inl ⟨[], W, a, rfl, fed_nil _, by rw [feed_nil], by simp [feed_nil, Circ.plan]⟩)
  | .ask v k', log, i :: W => by
    cases i with
    | shown o =>
      by_cases ho : o.length = v.length
      · have e : ((Circ.ask v k').plan k log).run (.shown o :: W) = ((k' o).plan k (log ++ v.zip o)).run W := by
          rw [Plan.run_cons, Circ.plan, Plan.after_show_shown, if_pos ho]
        rcases plan_run_cases k (k' o) (log ++ v.zip o) W with ⟨os, rfl, hf, hr⟩ | ⟨os, W₃, a, rfl, hf, ha, hr⟩ | hs
        · exact Or.inl ⟨o :: os, rfl, ⟨ho, hf⟩, by rw [e, hr]; simp [feed, List.append_assoc]⟩
        · exact Or.inr (Or.inl ⟨o :: os, W₃, a, rfl, ⟨ho, hf⟩, by simpa [feed] using ha, by rw [e, hr]; simp [feed, List.append_assoc]⟩)
        · exact Or.inr (Or.inr (by rw [e, hs]))
      · refine Or.inr (Or.inr ?_)
        rw [Plan.run_cons, Circ.plan, Plan.after_show_shown, if_neg ho, Plan.run_stop]
    | _ => exact Or.inr (Or.inr (by rw [Plan.run_cons]; simp [Circ.plan, Plan.after, Plan.run_stop]))

end GyreHelped.Engine.Hide
