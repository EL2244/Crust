import MoulinMajority.Sealed.Identify.Statement
import MoulinMajority.Sealed.Witness.Decodes
import MoulinMajority.Proof.Packed.Base
/-! # A code that the coordinator can read -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Shared.Games Moulin.Proof
variable {G : Setup} {V O Q β : Type} {R : Q → Type} {D : Form G V} {dec : Bytes → Inner G}

theorem legible_of (h : D.wire.Undoes dec) (t i) {E : List (Broadcast G) → β → Prop} (all : ∀ past b, E past b) {p : PartySteps G O Q R β}
    (e : Each Narrow p) (past) : Legible D (fun _ _ _ m => some (dec m)) t i E p past := by
  induction p generalizing past with
  | send s k ih => exact ⟨fun o seeds tags _ => ⟨_, rfl, by rw [h _ _ _ _ (e.1 o) rfl]; exact ⟨rfl, rfl, fun _ _ => rfl⟩⟩, fun r l => ih r l (e.2 r l) _⟩
  | ask x k ih => exact fun y => ih y (e y) _
  | done b => exact all _ _
  | fail => trivial
/-- With no packed task, a code that undoes narrow messages is read. -/
theorem reads_of_narrow (hG : G.Ok) (hn : G.n ≤ 128) (h : D.wire.Undoes dec) (plain : ∀ S key K, (Task.batch S key K : Task G).Ok → K.slots = 0) :
    Reads D fun _ _ _ m => some (dec m) := fun S key K i ok _ s k s' k' e e' r l => by
  obtain ⟨n, a, b⟩ := K
  obtain rfl : a = 0 := plain _ _ _ ok
  obtain rfl : b = 0 := ok.2.2.2.2.2.2.elim (·.2) fun u => absurd u.1 (by simp [Task.slots])
  obtain ⟨en, ld⟩ := (decodes G hG hn).2 S key n i ok
  cases e; cases e'
  exact legible_of h _ _ (fun past κ _ word => legible_of h _ _ (fun _ _ => trivial) (ld word _) past) en _
theorem plain_of_small (small : ∀ ρ, #(G.members ρ) < 2 * G.f ρ + 3) (S key K) (ok : (Task.batch S key K : Task G).Ok) : K.slots = 0 := by
  refine ok.2.2.2.2.2.2.elim (·.1) fun u => ?_
  have := card_le_card ok.1; have := small key.committee; have := u.1; have := u.2.1
  simp only [Task.slots, Task.f, Task.parties, Task.committee] at *
  omega
end MoulinMajority.Sealed.Identify
