import Common.Threshold.Statement.Rounds.Records
import Common.Threshold.Proof.SessionsTools
/-! # Tools for the records that the goals in rounds decide -/
noncomputable section
namespace Common.Threshold.Rounds.Records
open Classical Finset Function Common Witness Sessions

theorem protects_iff' {w : Log parrot} {h : Holding toy} (hw : ∀ i run new aux, ¬ w.Started i run (.reshare h new aux)) :
    plain.Protects w false h ↔ w.Born h ∧ plain.Fit w h := ⟨fun p => ⟨p.1, p.2 _ .first⟩,
  fun p => protects_of plain w p.1 p.2 (not_agreed_of_fit plain w (fun _ _ h => h.1) p.2 hw _)⟩
theorem bears' (c B) : plain.tolerates c B ↔ #B < c.T ∧ #B ≤ c.T - 1 := Iff.rfl
theorem fixedly' : ¬ plain.mobile := id
theorem exists_held (P : Holding toy → Prop) : (∃ h, P h) ↔ ∃ k c, P ⟨k, c⟩ := ⟨fun ⟨h, p⟩ => ⟨h.1, h.2, p⟩, fun ⟨_, _, p⟩ => ⟨_, p⟩⟩
theorem forall_held (P : Holding toy → Prop) : (∀ h, P h) ↔ ∀ k c, P ⟨k, c⟩ := ⟨fun p _ _ => p _, fun p h => p h.1 h.2⟩
/-- With no command to move a key, a task is safe if its committees are fit and its key was born there. -/
theorem safe {w : Log parrot} {t : Task toy} (hw : ∀ i run h new aux, ¬ w.Started i run (.reshare h new aux))
    (h : (∀ x ∈ t.new, plain.Fitting w x.1) ∧ ∀ x ∈ t.old, plain.Fitting w x.1.com ∧ w.Born x.1 ∧ plain.Fit w x.1) : t.Safe plain w :=
  ⟨fun _ _ e => e, h.1, fun x hx => ⟨(h.2 x hx).1, ⟨x.1, rfl, (protects_iff' (hw · · _)).2 (h.2 x hx).2⟩,
    fun _ _ _ _ _ q => (hw _ _ _ _ _ q).elim⟩⟩
section
variable {K : Coordinator parrot} {w : Log parrot} {r : Record parrot} {l D} (hk : r.verdict.key = some (5, D))
  (ht : (∃ P, r.task.new = some ((held 5).com, P)) ∨ ∃ P x, r.task = .adopt (held 5) P x)
include hk ht
theorem made_eq {h D'} (m : r.Made w h D') : h = held 5 ∧ D' = D := by
  obtain ⟨P, a, -⟩ := m.1
  have b := m.2.1
  rw [hk] at b
  obtain ⟨k, c⟩ := h
  cases b
  rcases ht with ⟨_, e⟩ | ⟨_, _, e⟩ <;> rcases a with a | ⟨_, a⟩
  · rw [e] at a; cases a; exact ⟨rfl, rfl⟩
  · rw [a] at e; cases e
  · rw [e] at a; cases a
  · rw [e] at a; cases a; exact ⟨rfl, rfl⟩
theorem ex_two (Q : Holding toy → Finset ℕ → Prop) : (∃ h D', K.Whole 0 w r l h D' ∧ Q h D') ↔ K.Whole 0 w r l (held 5) D ∧ Q (held 5) D :=
  ⟨fun ⟨_, _, a, b⟩ => by obtain ⟨rfl, rfl⟩ := made_eq hk ht a.1; exact ⟨a, b⟩, fun a => ⟨_, _, a⟩⟩
theorem ex_one (Q : Holding toy → Prop) : (∃ h, K.Whole 0 w r l h D ∧ Q h) ↔ K.Whole 0 w r l (held 5) D ∧ Q (held 5) :=
  ⟨fun ⟨_, a, b⟩ => by obtain ⟨rfl, -⟩ := made_eq hk ht a.1; exact ⟨a, b⟩, fun a => ⟨_, a⟩⟩
end
end Common.Threshold.Rounds.Records
