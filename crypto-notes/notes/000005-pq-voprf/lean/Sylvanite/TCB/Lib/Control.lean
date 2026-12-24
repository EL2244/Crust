import Sylvanite.TCB.Lib.View
/-! Outcomes, sequencing and loops. -/
open Aeneas Aeneas.Std Result

namespace Lib
variable {α β γ : Type}

/-- A computation returns, panics or diverges. -/
theorem result_cases (r : Result α) : (∃ a, r = ok a) ∨ (∃ e, r = fail e) ∨ r = div := by
  cases r with
  | ret a => exact .inl ⟨a, rfl⟩
  | div => exact .inr (.inr rfl)
  | vis i k =>
    cases i with
    | fail e => exact .inr (.inl ⟨e, by rw [Result.fail_eq_vis]; congr; funext x; exact x.elim⟩)

/-- The three outcomes differ, and a returned value is unique. -/
theorem result_distinct (a b : α) (e : Error) :
    (ok a : Result α) ≠ fail e ∧ (ok a : Result α) ≠ div ∧ (fail e : Result α) ≠ div ∧ ((ok a : Result α) = ok b → a = b) := by
  simp

/-- `let x = r; f(x)`: a value is passed on; a panic or divergence ends the computation. -/
theorem bind_laws (a : α) (e : Error) (f : α → Result β) :
    (ok a >>= f) = f a ∧ (fail e >>= f) = fail e ∧ (div >>= f) = div ∧ (pure a : Result α) = ok a := by
  refine ⟨by simp, by simp, by simp, rfl⟩

/-- Aeneas merges identical calls: after m has returned x, any later m may be replaced by x. -/
theorem merge_calls (m : Result α) (f : Result α → α → Result β) : (m >>= f m) = m >>= fun x => f (ok x) x := by
  rcases result_cases m with ⟨a, rfl⟩ | ⟨e, rfl⟩ | rfl <;> simp

theorem lift_eq (a : α) : lift a = ok a := rfl

theorem uncurry_eq (f : α → β → γ) (a : α) (b : β) : uncurry f (a, b) = f a b := rfl

/-- assert! -/
theorem massert_does (p : Prop) [Decidable p] : Does (massert p) id (if p then some () else none) := by
  unfold massert; split <;> simp [Does]

theorem read_discriminant_eq {δ : Type} (f : α → δ) (x : α) : @read_discriminant α δ (Discriminant.mk f) x = f x := rfl

theorem loop_of_ends {body : α → Result (ControlFlow α β)} {x r} (h : Ends body x r) : loop body x = r := by
  induction h with
  | done h => rw [loop.eq_def, h]; simp
  | panic h => rw [loop.eq_def, h]; simp
  | step h _ ih => rw [loop.eq_def, h]; simpa using ih

/-- A loop that does not end after finitely many runs of its body diverges. -/
theorem loop_div {body : α → Result (ControlFlow α β)} {x} (h : ¬∃ r, Ends body x r) : loop body x = div := by
  have key : ∀ x, (¬∃ r, Ends body x r) → WP.dspec (loop body x) fun _ => False := by
    apply loop.fixpoint_induct body (fun f => ∀ x, (¬∃ r, Ends body x r) → WP.dspec (f x) fun _ => False)
    · intro c hc h x hx
      exact DspecInduction.WP_func_admissible _ _ x _ c hc fun f hf => h f hf x hx
    · intro f ih x hx
      beta_reduce
      rcases result_cases (body x) with ⟨r, hr⟩ | ⟨e, hr⟩ | hr
      · cases r with
        | done y => exact absurd ⟨_, .done hr⟩ hx
        | cont x' =>
          rw [hr, bind_ok]
          exact ih x' fun ⟨r, h'⟩ => hx ⟨r, .step hr h'⟩
      · exact absurd ⟨_, .panic hr⟩ hx
      · rw [hr, bind_div]; exact .div _
  have := key x h
  generalize loop body x = r at this
  cases this with
  | ret h => exact h.elim
  | div => rfl

/-- A loop returns y, or panics, exactly when finitely many runs of its body lead there. -/
theorem loop_iff (body : α → Result (ControlFlow α β)) (x : α) :
    (∀ y, loop body x = ok y ↔ Ends body x (ok y)) ∧ ∀ e, loop body x = fail e ↔ Ends body x (fail e) := by
  have h {r} (hr : r ≠ div) : loop body x = r ↔ Ends body x r := by
    refine ⟨fun h => ?_, loop_of_ends⟩
    by_cases he : ∃ r, Ends body x r
    · obtain ⟨r', he⟩ := he
      rwa [← h, loop_of_ends he]
    · exact absurd (h.symm.trans (loop_div he)) hr
  exact ⟨fun y => h (by simp), fun e => h (by simp)⟩

end Lib
