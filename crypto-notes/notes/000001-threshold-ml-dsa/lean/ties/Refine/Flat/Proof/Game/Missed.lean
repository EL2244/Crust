import Refine.Flat.Proof.Game.Count
/-! # A code that fails, or accepts with nothing found, is caught by the game of extraction -/
noncomputable section
namespace Refine.Flat
open Aeneas Aeneas.Std Result Classical Common _root_.Aggregate Refine.Aggregate
open Aggregate.Iop (Word)

theorem sure (p : Aggregate.Closed Prop) (h : Leaves id p) : chance p = 1 := by
  have key : ∀ (p : Aggregate.Closed Prop), Leaves id p → lawWith Env.closed.answer p () = PMF.pure (True, ()) := by
    intro p h
    induction p with
    | ret a => have : a = True := eq_true h; subst this; rfl
    | draw μ k ih =>
      show μ.bind (fun b => lawWith Env.closed.answer (k b) ()) = _
      rw [show (fun b => lawWith Env.closed.answer (k b) ()) = fun _ => PMF.pure (True, ()) from funext fun b => ih b (h b)]
      exact PMF.bind_const _ _
    | ask x => exact x.elim
  have e : Env.closed.law p = PMF.pure True := by
    show (PMF.pure ()).bind (fun s => (lawWith Env.closed.answer p s).map Prod.fst) = _
    rw [PMF.pure_bind, key p h]
    exact PMF.pure_map _ _
  simp [chance, Env.Pr, e]

theorem missed_one {C Y β : Type} {w : ℕ} [Fintype C] [Fintype (Slice U8)] [Fintype Block] (Φ : Framing C) (T)
    (code : Sha → Y → Result (Option β)) (check : Y → Prog C (fun _ => Fin w → Word) Prop)
    (found : Y → (C → Option (Fin w → Word)) → Prop) (y : Y) (hc : ∀ h r, code h y = ok r → r.isSome)
    (hf : (∃ h r, code h y = ok r) → ∀ log, ¬ found y log) : missed Φ T code check found (pure y) = 1 := by
  refine sure _ fun H spare => ?_
  have key : ∀ (G : C → Fin w → Word) (q : Prog C (fun _ => Fin w → Word) Prop) (log : C → Option (Fin w → Word)),
      Leaves id (q.serve (fun c log => (pure (G c, Function.update log c (some (G c))) : Aggregate.Closed _)) log >>=
        fun o => (pure (∀ r, code (withStreams T H) y = .ok r → r.isSome ∧ ¬ found y o.2) : Aggregate.Closed Prop)) := by
    intro G q log
    induction q generalizing log with
    | ret a => exact fun r hr => ⟨hc _ r hr, hf ⟨_, r, hr⟩ _⟩
    | draw μ k ih => exact fun b => ih b log
    | ask c k ih => exact ih (G c) _
  exact key _ _ _

end Refine.Flat
