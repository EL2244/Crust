import ExactSeeds.SlotRuns.Proof.TopCostsFront
/-! The calls and asks of the simulator. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine
open Approvals (long)

/-- A mark that counts at most `w` on a call to the world and at most `a` on an ask that names no long request. -/
theorem marked {W : World} {Γ : Profile} {G : Engine Γ} {ρ : Rule} {C : Finset G.H} {h n k : ℕ} {B : G.Forger ρ W} {pk}
    (hh : ∀ x, (W.hash x).Calls (fun _ => true) 1) (h₁ : (B pk).Calls (fun | .inl (.inl _) => true | _ => false) h)
    (h₂ : (B pk).Calls Sum.isRight n) (h₃ : (B pk).Calls (fun | .inr (.start _ r _) => k < r.attempts.length | _ => false) 0)
    (o : W.Q ⊕ Protocol.Ask Γ.N ρ → Bool) (w a : ℕ) (hw : ∀ y, (o (.inl y)).toNat ≤ w)
    (ha : ∀ y, long k y = false → (o (.inr y)).toNat ≤ a) :
    (G.toValues ρ W C B pk).Calls o (w * h + ((2 + 2 * k) * w + (2 * a + k * a)) * n) := by
  refine aside_calls _ ?_
  unfold through
  refine (serve_pays (I := fun s : G.Mem ρ × G.Log => Brief k s.1) (fun x s e i => ?_) h₁ h₂ h₃
    fun _ _ _ e => absurd e List.not_mem_nil).map
  rcases x with (y | z) | x
  · exact .map ((Prog.Calls.call _).mono (by simpa using hw y)) fun _ => i
  · exact .map (.call_zero rfl _) fun _ => i
  · refine (front_pays (w := w) (a := a) (fun _ => ?_) (fun y => ?_) (cheap_simulator fun y e => ?_) x ?_ i _).mono
      (le_of_eq (by simp))
    · exact .call_zero rfl _
    · refine (Prog.Calls.via (k := w) (fun y => ?_) (hh y)).mono (Nat.mul_one w).le
      exact (Prog.Calls.call _).mono ((hw y).trans (Nat.mul_one w).ge)
    · exact (Prog.Calls.call _).mono (ha y e)
    · rintro i r l rfl
      simpa using e

theorem costs : Costs := fun W Γ G ρ C h n k B pk hh h₁ h₂ h₃ =>
  ⟨(marked hh h₁ h₂ h₃ _ 1 0 (fun _ => le_rfl) fun _ _ => le_rfl).mono (le_of_eq (by ring)),
    (marked hh h₁ h₂ h₃ _ 0 1 (fun _ => le_rfl) fun _ _ => le_rfl).mono (le_of_eq (by ring)),
    (marked hh h₁ h₂ h₃ _ 0 0 (fun _ => le_rfl) fun _ e => by simp [e]).mono (le_of_eq (by ring))⟩
end ExactSeeds.SlotRuns.Proof
