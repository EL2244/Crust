import Common.Channels.Witness.Budget
import Common.Channels.Statement.Apart
/-! # The budgets on channels are met with calls of the hash made, and not below -/
noncomputable section
namespace Common.Channels.Witness
open Common.Threshold
variable {ρ : Rounds ℕ} (a : ρ.At) (Γ : Suite ρ) (e : Γ.Proof) (c : ρ.Cx) (r : Γ.Rnd)
/-- Two calls of `G`, in its own name and in that of a party, and then three steps. -/
def hashing : Adversary (Real (oneCheck a) Γ) Unit := fun w =>
  .ask (.ideal none (.inr (.G c 0 r))) fun _ => .ask (.ideal (some 1) (.inr (.G c 1 r))) fun _ => threeSteps a Γ e e w
/-- The same after a cut. -/
def cutting : Apart.Cutter (oneCheck a) Γ Unit := fun w =>
  .ask (.inr ⊤) fun _ => (hashing a Γ e c r w).via fun x => .ask (.inl x) .ret
/-- Both budgets hold exactly from three steps, two calls and one act on. -/
def Spent : Prop := ∀ (ρ : Rounds ℕ) (a : ρ.At) (Γ : Suite ρ) e c r (n q b : ℕ),
  (Budget (oneCheck a) Γ (hashing a Γ e c r) n q b ↔ 3 ≤ n ∧ 2 ≤ q ∧ 1 ≤ b) ∧
  (Apart.Budget (cutting a Γ e c r) n q b ↔ 3 ≤ n ∧ 2 ≤ q ∧ 1 ≤ b)
theorem spent : Spent := fun ρ a Γ e c r n q b => by
  have acts : (∀ i k x t s, ((oneCheck a).step i k x t s).Calls Sum.isRight b) ↔ 1 ≤ b :=
    ⟨fun h => (h 0 0 (.inr false) () (0 : ρ.D)).1, fun h _ _ x _ _ => by rcases x with _ | _ | _ <;> exact ⟨h, fun _ => trivial⟩⟩
  refine ⟨⟨fun h => ⟨?_, ?_, acts.1 h.acts⟩, fun h => ⟨fun _ => ?_, fun _ => ?_, acts.2 h.2.2⟩⟩,
    ⟨fun h => ⟨?_, ?_, acts.1 h.acts⟩, fun h => ⟨fun _ => ?_, fun _ => ?_, acts.2 h.2.2⟩⟩⟩
  · have := h.steps ((), fun _ => none); simp [hashing, threeSteps, Prog.Calls] at this; omega
  · have := h.hashes ((), fun _ => none); simp [hashing, threeSteps, Prog.Calls] at this; omega
  · simp [hashing, threeSteps, Prog.Calls]; omega
  · simp [hashing, threeSteps, Prog.Calls]; omega
  · have := h.steps ((), fun _ => none); simp [cutting, hashing, threeSteps, Prog.via, Prog.bind, Prog.Calls] at this; omega
  · have := h.hashes ((), fun _ => none); simp [cutting, hashing, threeSteps, Prog.via, Prog.bind, Prog.Calls] at this; omega
  · simp [cutting, hashing, threeSteps, Prog.via, Prog.bind, Prog.Calls]; omega
  · simp [cutting, hashing, threeSteps, Prog.via, Prog.bind, Prog.Calls]; omega
end Common.Channels.Witness
