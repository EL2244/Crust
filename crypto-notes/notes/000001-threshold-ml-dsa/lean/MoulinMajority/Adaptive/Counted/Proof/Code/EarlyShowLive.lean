-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.EarlyShowLive`.
import MoulinMajority.Adaptive.Static.Proof.Packed.Base
import Moulin.Counted.PhiKept
import MoulinMajority.Adaptive.Counted.Proof.Code.EarlyPad
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
namespace MoulinMajority.Adaptive.Code.Early
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {E : Library} {v w : Val} {c c' c'' d g : Code} {a b j k m m' m'' n s N : ℕ}
variable {β : ℕ} {r : Broadcast G} {t : Task G} {c₁ c₂ : Code} {m₁ m₂ : ℕ}

def chosen : _root_.Cost.Rep (Finset ℕ) := fun s w => many (upto 63) 64 (s.sort (· ≤ ·)) w
theorem chosen_of {S : Finset ℕ} (h : S ⊆ range 64) : chosen S (code S) :=
  (many_code (r := upto 63) fun x e => ⟨rfl, by have := h ((mem_sort _).1 e); rw [mem_range] at this; omega⟩).le (by
    have := card_le_card h; rwa [card_range, ← length_sort (· ≤ ·)] at this)
section
variable [h : Ev E v r (common β) c m]
scoped instance evSum' : Ev E v r.sum vals (.comp (placeCode 0) c) (m + (2 * 0 + 1) + 1) :=
  h.place 0 fun _ ⟨_, _, _, _, _, _, _, _, _, e, u⟩ => e ▸ u.1
scoped instance evAudited : Ev E v r.audited chosen (.comp (placeCode 5) c) (m + (2 * 5 + 1) + 1) :=
  h.place 5 fun _ ⟨_, _, _, _, _, _, _, _, _, e, _, _, _, _, _, u, _⟩ => by subst e; exact u.1 ▸ chosen_of u.2
scoped instance evRows : Ev E v r.rows rows (.comp (placeCode 6) c) (m + (2 * 6 + 1) + 1) :=
  h.place 6 fun _ ⟨_, _, _, _, _, _, _, _, _, e, _, _, _, _, _, _, u, _⟩ => e ▸ u
end
scoped instance {S : Finset ℕ} [h : Ev E v S chosen c m] : Ev E v (S.sort (· ≤ ·)) (many (upto 63) 64) c m := h.as fun _ => id
scoped instance {S : Finset ℕ} [Ev E v S chosen c' m'] [h : Ev E v (n ∈ S.sort (· ≤ ·)) (sized b) c m] : Ev E v (n ∈ S) (sized 2) c m :=
  h.test (mem_sort _)
scoped instance {S : Finset ℕ} [Ev E v S chosen c' m'] {p} [h : Ev E v (S.sort (· ≤ ·)).length p c m] : Ev E v #S p c m :=
  length_sort (s := S) (· ≤ ·) ▸ h

theorem live_made : Made 2000 fun g => ∀ (G : Setup) E β (t : Task G) (r : Broadcast G) u₁ u₂, Has view t u₁ → Has (common β) r u₂ →
    Ev E (pair u₁ u₂) (candidateOf t r) (fits (2 ^ 12) (table (sized 8))) g (2 ^ 20) := by
  apply Exists.intro; refine ⟨fun _ E β t r u₁ u₂ h₁ _ => ?_, ?_⟩
  · have h1 := seekAs E (pair u₁ u₂) ((List.range t.candidates).filter (· ∉ r.audited)) (many (sized 8) 64)
    have h2 := fun (z : Held (many (sized 8 : _root_.Cost.Rep ℕ) 64)) => (ev_table_fits (E := E) (v := pair (pair u₁ u₂) z.w) (f := fun k => z.a.getD k 0)
      (r := sized 8) (n := 64) (N := 64) Ev.want (fun i _ => seekAs E _ _ _) fun i l => by
        rw [List.getD_eq_default _ _ (z.ok.1.trans l)]; exact Blank.out).as (r' := fits (2 ^ 12) (table (sized 8)))
        fun _ u => ⟨u.1, u.2.trans (by norm_num)⟩
    exact Ev.le (hold (fun l : List ℕ => fun k => l.getD k 0) h1 h2) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
scoped instance evLive [h₁ : Ev E v t view c₁ m₁] [h₂ : Ev E v r (common β) c₂ m₂] :
    Ev E v (candidateOf t r) (fits (2 ^ 12) (table (sized 8))) (.comp live_made.code (.pair c₁ c₂)) (m₁ + m₂ + 2 ^ 20 + 2) :=
  use2 h₁ h₂ fun _ _ p₁ p₂ => live_made.spec G E β t r _ _ ⟨p₁⟩ ⟨p₂⟩
end MoulinMajority.Adaptive.Code.Early
