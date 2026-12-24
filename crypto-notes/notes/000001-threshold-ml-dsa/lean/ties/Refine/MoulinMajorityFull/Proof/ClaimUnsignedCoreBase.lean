import Refine.MoulinMajorityFull.Proof.ClaimUnsignedCoreSpend
import MoulinMajority.Model.Game
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

def _root_.MoulinMajority.Transcript.OpenHead (dd : Transcript G) : Prop := ∃ c ∈ dd.past.head?, c.request.1 ≠ []
def OpenNew (s s' : State G) (P : Tag G → Prop) (Q : ℕ × Transcript G × Bytes × Bytes → Prop) : Prop :=
  (∀ τ ∈ s'.tags, τ.2.1.OpenHead → τ ∈ s.tags ∨ P τ) ∧ ∀ y ∈ s'.sessions, y ∈ s.sessions ∨ Q y
def WaitsClean (s : State G) : Prop := ∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, NoSpend (k r l)

theorem waitsClean_init : WaitsClean (GameState.init (G := G)).2 := fun a h => by simp [GameState.init] at h
theorem OpenNew.refl (s : State G) (P Q) : OpenNew s s P Q := ⟨fun _ h _ => .inl h, fun _ h => .inl h⟩
theorem OpenNew.trans {s s' s'' : State G} {P Q} (h : OpenNew s s' P Q) (h' : OpenNew s' s'' P Q) : OpenNew s s'' P Q :=
  ⟨fun τ hτ ho => (h'.1 τ hτ ho).elim (fun u => h.1 τ u ho) .inr, fun y hy => (h'.2 y hy).elim (h.2 y) .inr⟩
theorem OpenNew.mono {s s' : State G} {P P' Q Q'} (h : OpenNew s s' P Q) (hp : ∀ τ, P τ → P' τ) (hq : ∀ y, Q y → Q' y) :
    OpenNew s s' P' Q' := ⟨fun τ a b => (h.1 τ a b).imp_right (hp τ), fun y a => (h.2 y a).imp_right (hq y)⟩
end Refine.MoulinMajorityFull
