import Gyre.Party.Bridge.Proof.DeliverClaimsNeat
import Gyre.Reshare.Proof.Program
/-! # Plans of the code's tasks, with resharing: short vectors, single challenges and few openings in a use -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Party.Bridge (Width su)
open Gyre.Reshare (moveRest gifts)
variable {p : Setup} {S : Type}

/-- The nodes of a resharing. It opens nothing, and its one vector goes out after the lock. -/
theorem marks_moveRest (v : List S) (V : View p) : marks (moveRest v) V = (moveRest v, false, 0) ∨
    marks (moveRest v) V = (.echo (.tell v .stop), true, 0) ∨ marks (moveRest v) V = (.tell v .stop, true, 0) ∨
    ∃ l, marks (moveRest v) V = (.stop, l, 0) := by
  induction V using List.reverseRecOn with
  | nil => exact .inl rfl
  | append_singleton V e ih =>
    rw [marks_append]
    rcases ih with h | h | h | ⟨l, h⟩ <;> rw [h] <;> cases e <;>
      simp [advance, arrive, moveRest, Plan.pre, Plan.settle, shownAt, Plan.front]
theorem marks_stop (V : View p) : marks (.stop : Plan S) V = (.stop, false, 0) := by
  induction V using List.reverseRecOn with
  | nil => rfl
  | append_singleton V e ih => rw [marks_append, ih]; cases e <;> rfl
/-- The same for the program of a resharing. -/
theorem marks_reshare (Γ H E n) (s1 : Vec 5 Fq) (τ a) (c : Reshare.Committee p) (V : View p) :
    let y := marks (Reshare.program Γ H E n s1 τ (.reshare a c)) V; let v := gifts c s1 τ
    y = (moveRest v, false, 0) ∨ y = (.echo (.tell v .stop), true, 0) ∨ y = (.tell v .stop, true, 0) ∨ ∃ l, y = (.stop, l, 0) := by
  rw [Reshare.program_reshare]
  split_ifs
  · exact marks_moveRest ..
  · exact .inr (.inr (.inr ⟨_, marks_stop V⟩))
theorem tame_program (Γ H E n) (s1 : Vec 5 Fq) (τ) (k : Reshare.Kind p) : Tame (Reshare.program Γ H E n s1 τ k) := by
  cases k with
  | keygen c => exact tame_programIn Γ H E n s1 τ (.keygen : Engine.Task p)
  | sign a w B => exact tame_programIn Γ H E n s1 τ (.sign a.plain w B)
  | reshare a c =>
    rw [Reshare.program_reshare]; split_ifs
    · exact ⟨nofun, .inr rfl, trivial⟩
    · trivial
/-- A program begins at its first node, with no lock and no opening. -/
theorem arrive_program (Γ H E n) (s1 : Vec 5 Fq) (τ) (k : Reshare.Kind p) :
    arrive (Reshare.program Γ H E n s1 τ k) false 0 = (Reshare.program Γ H E n s1 τ k, false, 0) := by
  cases k with
  | keygen c => exact arrive_programIn E Γ H n s1 τ (.keygen : Engine.Task p)
  | sign a w B => exact arrive_programIn E Γ H n s1 τ (.sign a.plain w B)
  | reshare a c => rw [Reshare.program_reshare]; split_ifs <;> rfl
/-- What plans of the code's tasks meet: vectors are short but for the gifts of a resharing, few challenges follow one another, and few
openings make one use. -/
def Neat [Width] (p : Setup) : Prop := ∀ H E n (s1 : Vec 5 Fq) τ (kind : Reshare.Kind p) (V : View p), (∀ a w B, kind = .sign a w B → w < 8 ∧ B ≤ 64) →
  let y := marks (Reshare.program su H E n s1 τ kind) V
  ((y.1.front.1 = 4 → ∀ a c, kind ≠ .reshare a c) → y.1.front.2.1.length ≤ 2 ^ 24) ∧ y.2.2 ≤ 3 ∧
    (∀ e : Event p, (advance y e).1.front.1 = 7 → (∃ o, e = .shown o) ∧ (y.1.pre e).front.1 = 7 ∧ y.2.1 = true) ∧ (y.1.front.1 = 4 → y.2.1 = true) ∧
    ∀ W : View p, (∀ e ∈ W, ∃ γ, e = .coin γ) →
    (marks (Reshare.program su H E n s1 τ kind) (V ++ W)).1.front.1 = 1 → W.length < 60
theorem neat [Width] : Neat p := fun H E n s1 τ kind V h => by
  have old (task : Engine.Task p) (h : ∀ a w B, task = .sign a w B → w < 8 ∧ B ≤ 64) := Bridge.neat H E n s1 τ task V h
  simp only [Engine.program_eq] at old
  cases kind with
  | keygen c => exact (old .keygen nofun).imp_left fun a _ => a
  | sign a w B => exact (old (.sign a.plain w B) fun _ _ _ e => by cases e; exact h _ _ _ rfl).imp_left fun a _ => a
  | reshare a c =>
    refine and_assoc.1 (and_assoc.1 (and_assoc.1 ⟨?_, fun W _ node => ?_⟩))
    · rcases marks_reshare su H E n s1 τ a c V with k | k | k | ⟨l, k⟩ <;> rw [k] <;>
        refine ⟨⟨⟨fun s => ?_, Nat.zero_le _⟩, fun e => ?_⟩, ?_⟩ <;>
        first | exact Nat.zero_le _ | exact absurd rfl (s rfl a c) | exact fun _ => rfl | (intro h; cases h; done) |
          (cases e <;> simp [advance, arrive, moveRest, Plan.pre, Plan.settle, Plan.front])
    · rcases marks_reshare su H E n s1 τ a c (V ++ W) with k | k | k | ⟨l, k⟩ <;> rw [k] at node <;> cases node
end Gyre.Party.Many
