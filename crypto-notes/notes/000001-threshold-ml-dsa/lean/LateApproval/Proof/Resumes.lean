import LateApproval.Statement.Gate

/-! # A request that has waited is served after the approval -/
noncomputable section
namespace LateApproval
open Common Finset Function Classical
open MoulinTables (Profile)
variable {p : Profile} {Q α : Type} {R : Q → Type}

/-- The host of `Door.patient`. -/
def waiter (d : Door p R) : (x : Bytes ⊕ Q) → Gate p → Announcer p R (Two (fun _ => Out) R x × Gate p)
    | .inl z, G => (·, G) <$> call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit)) (.inl z)
    | .inr x, G => let ask := call (R := Two (fun _ => Out) (Two R fun _ : Approval p => Unit))
      match ((d.opens x).bind fun y => (G.joined y.1 y.2.1).map fun l => (⟨y.1, l, l.msg⟩ : Approval p)).filter (· ∉ G.given) with
      | some a => do
        let _ ← ask (.inr (.inl x))
        ask (.inr (.inr a))
        (fun r => (r, Gate.join { G with given := insert a G.given } (d.joins x r))) <$> ask (.inr (.inl x))
      | none => (fun r => (r, G.join (d.joins x r))) <$> ask (.inr (.inl x))
theorem serve_waiter (d : Door p R) (A : Mover R α) : ∀ (G : Gate p),
    (Prod.fst <$> (Prod.fst <$> A.serve (waiter d) G : Announcer p R α).serve d.step G) = A := by
  induction A with
  | ret a => intro G; rfl
  | draw μ k ih => intro G; exact congrArg (Prog.draw μ) (funext fun b => ih b G)
  | ask x k ih =>
    intro G
    rcases x with z | x
    · exact congrArg (Prog.ask _) (funext fun r => ih r G)
    · rcases ho : d.opens x with _ | ⟨j, n, r₀⟩
      · have := fun r => ih r (G.join (d.joins x r))
        simp only [waiter, Prog.serve, ho, Option.bind, Option.elim, bind, Prog.bind, pure, Functor.map, call, Door.step, Option.filter, comp] at this ⊢
        exact congrArg (Prog.ask _) (funext this)
      · rcases hj : G.joined j n with _ | l
        · have w : ¬ G.Waits j n := by simp [Gate.Waits, hj]
          have := fun r => ih r (G.join (d.joins x r))
          simp only [waiter, Prog.serve, ho, hj, Option.bind, Option.map, Option.elim, bind, Prog.bind, pure, Functor.map, call, Door.step, Option.filter, comp, w, decide_false] at this ⊢
          exact congrArg (Prog.ask _) (funext this)
        · by_cases g : (⟨j, l, l.msg⟩ : Approval p) ∈ G.given
          · have w : ¬ G.Waits j n := by simp [Gate.Waits, hj, g]
            have := fun r => ih r (G.join (d.joins x r))
            simp only [waiter, Prog.serve, ho, hj, Option.bind, Option.map, Option.elim, bind, Prog.bind, pure, Functor.map, call, Door.step, Option.filter, comp, w, g, not_true, decide_false, Bool.false_eq_true, if_false] at this ⊢
            exact congrArg (Prog.ask _) (funext this)
          · have w : G.Waits j n := by simp [Gate.Waits, hj, g]
            have w' : ¬ Gate.Waits { G with given := insert ⟨j, l, l.msg⟩ G.given } j n := by simp [Gate.Waits, hj]
            have := fun r => ih r (Gate.join { G with given := insert ⟨j, l, l.msg⟩ G.given } (d.joins x r))
            simp only [waiter, Prog.serve, ho, hj, Option.bind, Option.map, Option.elim, bind, Prog.bind, pure, Functor.map, call, Door.step, Option.filter, comp, w, w', g, not_false_eq_true, decide_true, decide_false, if_true] at this ⊢
            exact congrArg (Prog.ask _) (funext this)
theorem resumes : Resumes := fun _ _ _ _ d A => by
  have e : d.patient A = Prod.fst <$> A.serve (waiter d) {} :=
    congrArg (fun h => Prod.fst <$> A.serve h _) (funext fun x => funext fun G => by rcases x with z | x <;> rfl)
  rw [e]; exact serve_waiter d A {}

end LateApproval
