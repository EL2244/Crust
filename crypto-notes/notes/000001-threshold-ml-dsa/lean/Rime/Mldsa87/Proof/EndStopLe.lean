import Rime.Mldsa87.Proof.EndStopPeek
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Stopping
open Classical Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] {O : Opener ρ Cn} {α β : Type}

def Inv (s : State ρ T) : Prop := (¬ s.lost → Lemmas.OneRound.Lat.Good ρ.V s.A) ∧ ∀ tk d, s.slots tk = some d → d.A = s.A

section
variable {Z : Type} {V : Z → Type}
theorem logger_fst (g : (z : Z) → V z) (c : Z → Bool) (p : Prog Z V α) (l : Seen V) :
    (fixed g (p.serve (logger c) l)).map Prod.fst = fixed g p := by
  induction p generalizing l with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg _ (funext fun b => ih b l))
  | ask z k ih => exact ih _ _
theorem log_grows (c : Z → Bool) (p : Prog Z V α) (l : Seen V) :
    Leaves (fun r => ∀ a ∈ l, a ∈ r.2) (p.serve (logger c) l) := by
  induction p generalizing l with
  | ret a => exact fun _ h => h
  | draw q k ih => exact fun b => ih b l
  | ask z k ih =>
    intro v
    refine Keygen.leaves_mono (ih v _) fun r h a ha => h a ?_
    split
    · exact List.mem_cons_of_mem _ ha
    · exact ha
end
omit [Fintype Cn] [Nonempty Cn] in
theorem start_inv : Leaves (fun r : (Key × Mat) × State ρ T => Inv r.2) (start (Cn := Cn) T) := fun i t => by
  refine ⟨fun h => ?_, fun _ _ e => by simp [blank] at e⟩
  by_contra g
  exact h (by simp only [blank] at g ⊢; simp [g])
omit [Fintype Cn] [Nonempty Cn] in
theorem answer_inv (x : Call ρ T) (s : State ρ T) (hs : Inv s) : Leaves (fun r => Inv r.2) (answer O .plain x s) := by
  cases x with
  | f _ | gm _ | digits _ _ _ | offset _ _ _ => exact leaves_bind' (leaves_true _) fun _ => hs
  | deal rest => simp only [answer]; split_ifs <;> exact hs
  | plant tk a =>
    simp only [answer]
    split
    · split_ifs with h
      · refine ⟨hs.1, fun tk' d e => ?_⟩
        by_cases c : tk' = tk
        · subst c; simp at e; rw [← e]
        · exact hs.2 tk' d ((update_of_ne c _ _).symm.trans e)
      · exact hs
    · exact hs
  | peek tk mu i =>
    rw [answer_peek (show Mode.plain ≠ .planted by decide)]
    split
    · simp only [peekP, peekRest]
      repeat' (first | refine leaves_ite (fun _ => ?_) (fun _ => ?_) | refine leaves_dite (fun _ => ?_) (fun _ => ?_) | refine leaves_elim' (fun _ => ?_) (fun _ _ => ?_) | refine leaves_each' fun _ => ?_ | refine leaves_bind' ?_ fun _ => ?_)
      all_goals first | exact hs | exact trivial | exact leaves_true _ | exact ⟨fun h => (h rfl).elim, hs.2⟩
    · exact hs
end Rime.Mldsa87.Ideal.Stopping
