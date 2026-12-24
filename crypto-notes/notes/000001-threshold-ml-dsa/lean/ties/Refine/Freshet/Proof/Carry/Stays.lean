import Refine.Freshet.Proof.Carry.Forged
/-! # A voter keeps its table -/
noncomputable section
namespace Refine.Freshet.Whole
open Aeneas Aeneas.Std Result Common Rust freshet Spec Prepare Classical Function
open Refine.Nilas.Code (value)
open _root_.RangeKeys (leaves_bind leaves_true leaves_map)

section Voter
/-- The call, if it returns, leaves a voter on the table τ. -/
def ToVoter (τ : table.Table) (r : Result (Proc × Told)) : Prop := ∀ y, r = ok y → ∃ h, y.1 = .voter τ h
theorem ToVoter.bind {α : Type} {τ} {r : Result α} {f : α → Result (Proc × Told)} (h : ∀ x, ToVoter τ (f x)) : ToVoter τ (r >>= f) := fun y e => by
  induction r using Result.cases with
  | ret x => exact h x y (by simpa using e)
  | div => simp at e
  | vis _ _ => simp at e
theorem ToVoter.done {τ h r} : ToVoter τ (ok (.voter τ h, r)) := fun y e => by
  rw [← show (Proc.voter τ h, r) = y by simpa using e]; exact ⟨_, rfl⟩
theorem ToVoter.onward {α : Type} {τ h} {r} {f : α → Result (Proc × Told)} (hf : ∀ x, ToVoter τ (f x)) : ToVoter τ (onward (.voter τ h) r f) :=
  .bind fun | .Ok x => hf x | .Err _ => .done
theorem run_voter [Ext] (grp sh me seed lasting τ h c) : ToVoter τ (run grp sh me seed lasting (.voter τ h) c) := by
  cases c <;> first
    | exact .done
    | exact .bind fun _ => .onward fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .done
    | exact .onward fun _ => .bind fun _ => .onward fun _ => .done
    | exact .bind fun _ => .onward fun _ => .done
theorem ok_of_value {α : Type} {r : Result α} {x : α} (h : value r = some x) : r = ok x := by
  unfold value at h
  split at h
  · next e => exact (Option.some.inj h) ▸ e.choose_spec
  · cases h
end Voter

variable [Lock] {Y : Setting}
theorem leave_voter {H : Hall Y Proc} {κ l c p' κ' j τ h} (e : H.proc κ' j = .voter τ h)
    (hp : ∀ τ h, H.enter Proc.read .idle .gone κ l c = .voter τ h → ∃ h, p' = .voter τ h) :
    ∃ h, (H.leave Proc.read .gone κ l p' c).proc κ' j = .voter τ h := by
  have put (H' : Hall Y Proc) (same : H'.proc = H.proc) (own : (κ', j) = (κ, l) → ∃ h, p' = .voter τ h) :
      ∃ h, (H'.put κ l p').proc κ' j = .voter τ h := by
    by_cases a : κ' = κ
    · subst a
      by_cases b : j = l
      · subst b; simp only [Hall.put, update_self]; exact own rfl
      · simp only [Hall.put, update_self, update_of_ne b, same]; exact ⟨_, e⟩
    · simp only [Hall.put, update_of_ne a, same]; exact ⟨_, e⟩
  cases c
  case hello => exact ⟨_, e⟩
  case join n lives =>
    simp only [Hall.leave]
    split
    · next c =>
      split
      · exact put _ rfl fun d => by cases d; rw [e] at c; cases c.1
      · exact ⟨_, e⟩
    · exact ⟨_, e⟩
  all_goals exact put H rfl fun d => by cases d; exact hp _ _ e
/-- An invariant of the game holds if each call keeps it, where a call on a voter leaves a voter on the same table. -/
theorem host_keeps {I : State Y → Prop} (T a k) (still : ∀ s grp b t x y, I s → I { s with group := grp, broke := b, tried := t, sound := x, found := y })
    (step : ∀ g s κ l c R p' r, l ∉ Y.C → I s → (∀ τ h, s.hall.enter Proc.read .idle .gone κ l c = .voter τ h → ∃ h, p' = .voter τ h) →
      Leaves (fun u => I u.2) (closes g T a k s κ l c R (s.hall.enter Proc.read .idle .gone κ l c) p' r))
    (x : Move Y) (s : State Y) (h : I s) : Leaves (fun u => I u.2) (host T a k x s) := by
  cases x with
  | enrol keys =>
    show I _
    split
    · split
      exacts [still _ _ _ _ _ _ h, h, still _ _ _ _ _ _ h]
    · exact h
  | sign i m => rw [host]; split; exacts [leaves_map _ fun _ => h, h]
  | guess x => exact still _ _ _ _ _ _ h
  | ask κ l c =>
    simp only [host]
    split
    · split_ifs with hc
      · exact h
      · refine leaves_bind (leaves_true _) fun R _ => ?_
        generalize e : value _ = v
        cases v with
        | none => exact still _ _ _ _ _ _ h
        | some y =>
          refine step _ s κ l c R _ _ (not_or.1 hc).1 h fun τ u d => ?_
          generalize Y.X _ = X at e
          rw [d] at e
          exact run_voter _ _ _ _ _ _ _ _ _ (ok_of_value e)
    · exact h
  | _ => exact h
/-- Each finalize vote under a key is the vote of a voter, under the key of its table for the view. -/
def Tabled (s : State Y) : Prop := ∀ e ∈ s.finals, ∃ κ τ h, s.hall.proc κ e.1 = .voter τ h ∧ (κ, e.1, true, e.2.2) ∈ s.votes ∧
  e.2.1 = (tableOf τ).terms.keyFor (Y.view e.2.2)
theorem host_tabled (T a k) : ∀ (x : Move Y) (s : State Y), Tabled s → Leaves (fun u => Tabled u.2) (host T a k x s) := by
  refine host_keeps T a k (fun _ _ _ _ _ _ h => h) fun g s κ l c R p' r _ h hp => ?_
  have old (v : List _) : ∀ e ∈ s.finals, ∃ κ' τ h, (s.hall.leave Proc.read .gone κ l p' c).proc κ' e.1 = .voter τ h ∧ (κ', e.1, true, e.2.2) ∈ v ++ s.votes ∧
      e.2.1 = (tableOf τ).terms.keyFor (Y.view e.2.2) := fun e he =>
    let ⟨κ', τ, _, h1, h2, h3⟩ := h e he; let ⟨u, h4⟩ := leave_voter h1 hp; ⟨κ', τ, u, h4, List.mem_append_right _ h2, h3⟩
  have new (τ h) (e : (s.hall.enter Proc.read .idle .gone κ l c).read = .voter τ h) (en : s.hall.enter Proc.read .idle .gone κ l c = s.hall.proc κ l) :
      ∃ τ' h, (s.hall.leave Proc.read .gone κ l p' c).proc κ l = .voter τ' h ∧ τ = tableOf τ' := by
    rw [en] at e
    cases d : s.hall.proc κ l <;> rw [d] at e <;> cases e
    exact ⟨_, (leave_voter d hp).imp fun _ c => ⟨c, rfl⟩⟩
  unfold closes
  dsimp only
  split_ifs
  swap
  · exact h
  refine leaves_bind (leaves_true _) fun y _ => ?_
  show Tabled _
  generalize (s.hall.enter Proc.read .idle .gone κ l c).read = x at new
  generalize p'.read = x'
  split <;> try exact old []
  swap; · exact old [_]
  intro e he
  rcases List.mem_cons.1 he with rfl | he
  · obtain ⟨τ, u, h1, rfl⟩ := new _ _ rfl rfl
    exact ⟨κ, τ, u, h1, List.mem_cons_self, rfl⟩
  · exact old [_] e he

end Refine.Freshet.Whole
