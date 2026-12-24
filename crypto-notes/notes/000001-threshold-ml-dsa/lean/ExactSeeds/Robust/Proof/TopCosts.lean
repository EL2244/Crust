import ExactSeeds.Robust.Statement.Standard
import ExactSeeds.Robust.Proof.TopCostsFront
/-! The calls and asks of the simulator. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open SlotRuns.Proof (serve_pays aside_calls)

/-- A mark that counts at most `w` on a call to the world and at most `a` on an ask that names no long request. -/
theorem simulated_calls {W : World} {Γ : Profile} {G : Engine Γ} {ρ : Rule} {α : Type} {h n : ℕ} {B : G.Caller ρ W α} {pk}
    (hh : ∀ x, (W.hash x).Calls (fun _ => true) 1) (h₁ : B.Calls (fun | .inl (.inl _) => true | _ => false) h)
    (h₂ : B.Calls Sum.isRight n) (o : W.Q ⊕ Robust.Ask Γ ρ → Bool) (w a : ℕ) (hw : ∀ y, (o (.inl y)).toNat ≤ w)
    (ha : ∀ y, long G.most y = false → (o (.inr y)).toNat ≤ a) :
    (G.simulated ρ W pk B).Calls o (w * h + ((2 + 2 * G.most) * w + (2 * a + (G.most * a + a))) * n) := by
  refine aside_calls _ ?_
  unfold through
  refine (serve_pays (I := fun s : G.Mem ρ × G.Log => Brief s.1.tasks) (fun x s _ i => ?_) h₁ h₂ (.none B 0)
    fun _ _ _ e => absurd e List.not_mem_nil).map
  rcases x with (y | z) | x
  · exact .map ((Prog.Calls.call _).mono (by simpa using hw y)) fun _ => i
  · exact .map (.call_zero rfl _) fun _ => i
  · refine (front_pays (w := w) (a := a) (fun _ => ?_) (fun y => ?_) (cheap_simulator (fun y e => ?_) fun _ => ?_) x i _).mono
      (le_of_eq (by simp))
    · exact .call_zero rfl _
    · refine (Prog.Calls.via (k := w) (fun y => ?_) (hh y)).mono (Nat.mul_one w).le
      exact (Prog.Calls.call _).mono ((hw y).trans (Nat.mul_one w).ge)
    · exact (Prog.Calls.call _).mono (ha y e)
    · exact .call_zero rfl _

theorem costs : Costs := fun W Γ G ρ α B h n pk hh h₁ h₂ =>
  ⟨(simulated_calls hh h₁ h₂ _ 1 0 (fun _ => le_rfl) fun _ _ => le_rfl).mono (le_of_eq (by ring)),
    (simulated_calls hh h₁ h₂ _ 0 1 (fun _ => le_rfl) fun _ _ => le_rfl).mono (le_of_eq (by ring)),
    (simulated_calls hh h₁ h₂ _ 0 0 (fun _ => le_rfl) fun _ e => by simp [e]).mono (le_of_eq (by ring))⟩
end ExactSeeds.Robust.Proof
