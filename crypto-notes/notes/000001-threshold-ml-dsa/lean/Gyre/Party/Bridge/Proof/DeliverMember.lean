import Gyre.Party.Bridge.Proof.DeliverDefs
/-! # What one message leaves of a member on bytes -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
variable {O : Oracles} {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {me : Option Identity} {x : Member} {kind : ℕ} {b : Bytes}
  {y : Bytes × Member}

def Stopped (x : Member) : Prop := ∃ r, x.phase = .running r ∧ r.plan = .stop
/-- A member that holds a new share has left its program. -/
def Halts (x : Member) : Prop := x.stored.isSome → Stopped x
/-- The member is past its hello and keeps its batch, and a new share ends its program. -/
def Keeps (x y : Member) : Prop := (∀ s, y.phase ≠ .hello s) ∧ y.batch = x.batch ∧ (y.stored = x.stored ∨ Stopped y)
theorem enter_keeps (x : Member) (req r c) : Keeps x (x.enter O E Ends me req r c).2 := by
  induction c generalizing r with
  | coin k ih => exact ih _ _
  | lock k ih => exact ih _
  | tell v k _ => unfold Member.enter; split_ifs <;> exact ⟨nofun, rfl, .inl rfl⟩
  | store => exact ⟨nofun, rfl, .inr ⟨_, rfl, rfl⟩⟩
  | _ => exact ⟨nofun, rfl, .inl rfl⟩
theorem answer_same (h : x.answer O b = .ok y) : y.2 = x := by
  unfold Member.answer at h
  split at h
  · cases h; rfl
  · cases h
theorem bind_ok {α β : Type} {a : Except Abort α} {f : α → Except Abort β} {v} (h : a >>= f = .ok v) : ∃ u, f u = .ok v := by
  cases a with | ok u => exact ⟨u, h⟩ | error => cases h
theorem elim_ok {α β : Type} {a : Option α} {e} {f : α → Except Abort β} {v} (h : a.elim (throw e) f = .ok v) : ∃ u, f u = .ok v := by
  cases a with | some u => exact ⟨u, h⟩ | none => cases h
theorem run_keeps {r : Run} (hx : x.phase = .running r) (h : x.run O E Ends me r kind b = .ok y) :
    Keeps x y.2 ∧ (r.plan = .stop → y.2.stored = x.stored ∧ Stopped y.2) := by
  have same (e : y.2 = x) : Keeps x y.2 ∧ (r.plan = .stop → y.2.stored = x.stored ∧ Stopped y.2) :=
    e.symm ▸ ⟨⟨by simp [hx], rfl, .inl rfl⟩, fun s => ⟨rfl, r, hx, s⟩⟩
  unfold Member.run at h
  simp only at h
  split at h
  · cases h
  split at h
  · exact same (answer_same h)
  · split at h
    · split at h
      · obtain ⟨_, h⟩ := bind_ok h; cases h; exact same rfl
      · cases h; exact ⟨⟨nofun, rfl, .inl rfl⟩, fun s => by simp_all⟩
      · cases h
      · cases h; exact same rfl
    · cases h
  · split at h
    · obtain ⟨_, h⟩ := bind_ok h; cases h; exact ⟨enter_keeps .., fun s => by simp_all⟩
    · cases h
  · obtain ⟨_, h⟩ := bind_ok h; cases h; exact same rfl
  · split_ifs at h; cases h; exact ⟨enter_keeps .., fun s => by simp_all⟩
  · obtain ⟨_, h⟩ := elim_ok h; cases h; exact ⟨enter_keeps .., fun s => by simp_all⟩
  · split_ifs at h; cases h; exact ⟨enter_keeps { x with approved := none } .., fun s => by simp_all⟩
  · obtain ⟨_, h⟩ := elim_ok h; cases h; exact ⟨enter_keeps .., fun s => by simp_all⟩
  · cases h; exact ⟨⟨nofun, rfl, .inl rfl⟩, fun s => ⟨rfl, _, rfl, s⟩⟩
  · cases h
theorem handle_shape (h : x.handle O H E Ends me kind b = .ok y) : (∀ s, y.2.phase ≠ .hello s) ∧
    ((∀ s, x.phase ≠ .hello s) → y.2.batch = x.batch) ∧ (y.2.stored = x.stored ∨ Stopped y.2) ∧
    ∀ r, x.phase = .running r → r.vote ≠ .disclosed ∧ (r.plan = .stop → y.2.stored = x.stored ∧ Stopped y.2) := by
  have keeps (k : Keeps x y.2) (n : ∀ r, x.phase ≠ .running r) := (⟨k.1, fun _ => k.2.1, k.2.2, fun r e => (n r e).elim⟩ :
    (∀ s, y.2.phase ≠ .hello s) ∧ ((∀ s, x.phase ≠ .hello s) → y.2.batch = x.batch) ∧ (y.2.stored = x.stored ∨ Stopped y.2) ∧
    ∀ r, x.phase = .running r → r.vote ≠ .disclosed ∧ (r.plan = .stop → y.2.stored = x.stored ∧ Stopped y.2))
  unfold Member.handle at h
  split at h
  · rename_i s e
    unfold Member.start at h
    repeat' split at h
    all_goals first | cases h | skip
    exact ⟨nofun, fun n => (n _ e).elim, .inl rfl, by simp [e]⟩
  · rename_i e
    refine keeps ?_ (by simp [e])
    unfold Member.test at h
    simp only at h
    repeat' split at h
    all_goals first | cases h | skip
    all_goals first | exact enter_keeps .. | exact ⟨nofun, rfl, .inl rfl⟩
  · rename_i e; exact keeps ((answer_same h).symm ▸ ⟨by simp [e], rfl, .inl rfl⟩) (by simp [e])
  · rename_i e
    refine keeps ?_ (by simp [e])
    unfold Member.answered at h
    repeat' split at h
    all_goals first | cases h | skip
    exact enter_keeps ..
  · rename_i r e
    have one {P : Run → Prop} (hP : P r) : ∀ r', x.phase = .running r' → P r' := fun r' e' => by rw [e] at e'; cases e'; exact hP
    split at h
    · obtain ⟨k, s⟩ := run_keeps e h
      exact ⟨k.1, fun _ => k.2.1, k.2.2, one ⟨by simp [*], s⟩⟩
    · split_ifs at h; cases h
      exact ⟨nofun, fun _ => rfl, .inl rfl, one ⟨by simp [*], fun s => ⟨rfl, _, rfl, s⟩⟩⟩
    · cases h
  · cases h
theorem handle_past (h : x.handle O H E Ends me kind b = .ok y) (s) : y.2.phase ≠ .hello s := (handle_shape h).1 s
theorem handle_batch (h : x.handle O H E Ends me kind b = .ok y) (n : ∀ s, x.phase ≠ .hello s) : y.2.batch = x.batch := (handle_shape h).2.1 n
theorem handle_vote (h : x.handle O H E Ends me kind b = .ok y) {r} (e : x.phase = .running r) : r.vote ≠ .disclosed :=
  ((handle_shape h).2.2.2 r e).1
theorem handle_halts (h : x.handle O H E Ends me kind b = .ok y) (hx : Halts x) : Halts y.2 ∧ (x.stored.isSome → y.2.stored = x.stored) := by
  obtain ⟨-, -, st, run⟩ := handle_shape h
  have key (s : x.stored.isSome) := (hx s).elim fun r e => (run r e.1).2 e.2
  exact ⟨fun s => st.elim (fun e => (key (e ▸ s)).2) id, fun s => (key s).1⟩
/-- The phases read no coins of signatures. -/
theorem Phased.coins {p : Setup} {κ : Fixed} {gt : (x : Gyre.Keyed.Typed.In p (prims κ)) → x.Out} {g c v i} {w w' : Drawn.Wallet p} {t R} (R')
    (h : Phased gt H E (Drawn.oracles κ g c v i w R) x w' t) : Phased gt H E (Drawn.oracles κ g c v i w R') x w' t := by
  unfold Phased at h ⊢
  split <;> simp only [*] at h <;> exact h
end Gyre.Party.Bridge
