import Common.Threshold.Refused.Main
/-! # The sieve keeps counts under every mark, and the plain case in one step -/
noncomputable section
namespace Common.Threshold.Refused
open Classical Function
section
variable {Q α σ : Type} {R : Q → Type}
/-- The host makes the call that it was given, or none. -/
def Thin (h : (x : Q) → σ → Prog Q R (R x × σ)) : Prop :=
  ∀ x s, (∃ v, h x s = .ret v) ∨ ∃ f : R x → R x × σ, h x s = .ask x fun r => .ret (f r)
theorem law_mono {o : Q → Bool} {p : Prog Q R α} {n m : ℕ} (u : Law.Calls o p n) (l : n ≤ m) : Law.Calls o p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (u b hb) l
  | ask x k ih => exact ⟨u.1.trans l, fun r => ih r (u.2 r) (by omega)⟩
theorem prog_mono {o : Q → Bool} {p : Prog Q R α} {n m : ℕ} (u : p.Calls o n) (l : n ≤ m) : p.Calls o m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (u b) l
  | ask x k ih => exact ⟨u.1.trans l, fun r => ih r (u.2 r) (by omega)⟩
variable {h : (x : Q) → σ → Prog Q R (R x × σ)}
theorem Thin.law (t : Thin h) {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (u : Law.Calls o p n) (s : σ) :
    Law.Calls o ((p.serve h s).bind fun r => .ret r.1) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (u b hb) s
  | ask x k ih =>
    rcases t x s with ⟨v, e⟩ | ⟨f, e⟩ <;> rw [Prog.serve, e]
    · exact law_mono (ih v.1 (u.2 v.1) v.2) (Nat.sub_le ..)
    · exact ⟨u.1, fun r => ih (f r).1 (u.2 _) (f r).2⟩
theorem Thin.prog (t : Thin h) {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (u : p.Calls o n) (s : σ) :
    ((p.serve h s).bind fun r => .ret r.1).Calls o n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b => ih b (u b) s
  | ask x k ih =>
    rcases t x s with ⟨v, e⟩ | ⟨f, e⟩ <;> rw [Prog.serve, e]
    · exact prog_mono (ih v.1 (u.2 v.1) v.2) (Nat.sub_le ..)
    · exact ⟨u.1, fun r => ih (f r).1 (u.2 _) (f r).2⟩
end
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (R : Refusal S) (C : Finset τ.Id)
theorem sieve_thin : Thin (M.sieve (α := α) R C).host := by
  intro x w
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact .inr ⟨_, rfl⟩
  · simp only [Model.sieve]
    split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  · simp only [Model.sieve]
    split_ifs
    exacts [.inr ⟨_, rfl⟩, .inl ⟨_, rfl⟩]
  · exact .inr ⟨_, rfl⟩
theorem sieve_run (A : Adversary S α) (x) : (M.sieve R C).run A x =
    ((A x).serve (M.sieve (α := α) R C).host ⟨x.1, C.toList.map .corrupt⟩).bind fun r => .ret r.1 := rfl
variable {M R C}
theorem sieve_law {o : Move S → Bool} {A : Adversary S α} {n x} (u : Law.Calls o (A x) n) :
    Law.Calls o ((M.sieve R C).run A x) n := (sieve_thin M R C).law u _
theorem sieve_prog {o : Move S → Bool} {A : Adversary S α} {n x} (u : (A x).Calls o n) :
    ((M.sieve R C).run A x).Calls o n := (sieve_thin M R C).prog u _
/-- For a scheme that never reshares, under rules that forbid no more on the shorter log. -/
theorem plain_exact {no : S.Out} (never : S.NeverReshares no)
    (allows : ∀ w i run x, M.allows w i run x → M.allows (w.heeded no) i run x)
    (corruptible : ∀ w i, M.corruptible w i → M.corruptible (w.heeded no) i) (C E) (win : Goal S α) (A) :
    M.adv E C (win.heeded no) A = M.adv E C win ((M.sieve { no } C).run A) :=
  exact τ O α RO S M { no } C ((plain τ O α RO S M no C never).1 allows corruptible) E win A
theorem plain_foretold {no : S.Out} (never : S.NeverReshares no)
    (allows : ∀ w i run x, M.allows w i run x → M.allows (w.heeded no) i run x)
    (corruptible : ∀ w i, M.corruptible w i → M.corruptible (w.heeded no) i) (C) : M.Foretold { no } C :=
  (plain τ O Unit RO S M no C never).1 allows corruptible
/-- A function of the log that skips each command to reshare reads the same on the shorter log. -/
theorem filterMap_heeded {β : Type} (f : Event S → Option β)
    (skip : ∀ i run h new aux o n, f (.step i run (.inl (.reshare h new aux)) o n) = none) (w : Log S) (no) :
    (w.heeded no).events.filterMap f = w.events.filterMap f := by
  show (w.events.filter _).filterMap f = _
  rw [List.filterMap_filter]
  refine List.filterMap_congr fun e _ => ?_
  split_ifs with c
  · rfl
  · rcases e with ⟨i, run, (_ | ⟨h, new, aux⟩ | _ | _ | _) | _, o, n⟩ | i
    case neg.step.inl.reshare => exact (skip ..).symm
    all_goals exact absurd (by simp [Event.Refused]) c
theorem mem_heeded {w : Log S} {no e} : e ∈ (w.heeded no).events ↔ e ∈ w.events ∧ ¬ e.Refused no := by
  simp [Log.heeded]
end Common.Threshold.Refused
