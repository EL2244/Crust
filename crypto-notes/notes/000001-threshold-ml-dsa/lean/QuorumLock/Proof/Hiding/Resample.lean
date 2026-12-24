import Shared.QueryTrees.Proof.Mean
/-! # Drawing part of a table again -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock
open Shared.QueryTrees

theorem asked_length {I O α : Type} : ∀ (t : Alg I O α) (Q : ℕ) (G : I → O), t.Bound (fun _ => True) Q →
    (t.asked G).length ≤ Q
  | .ret _, _, _, _ => by simp
  | .ask i k, Q, G, h => by
    obtain ⟨Q', rfl, hk⟩ := (Alg.bound_ask.1 h).1 trivial
    simp only [Alg.asked_ask, List.length_cons]
    have := asked_length (k (G i)) Q' G (hk _)
    omega

section unif
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
theorem Ex_involution (φ : X × Y → X × Y) (hφ : Function.Involutive φ) (F : X → ℝ≥0∞) :
    Ex (unif X) F = Ex (unif X) fun x => Ex (unif Y) fun y => F (φ (x, y)).1 := by
  have h1 := Ex_unif_equiv hφ.toPerm fun p : X × Y => F p.1
  rw [Ex_unif_prod, Ex_unif_prod] at h1
  simp only [Ex_const] at h1
  exact h1.symm
end unif

theorem Ex_extend {I J O : Type} [Fintype (I → O)] [Nonempty (I → O)] [Fintype (J → O)] [Nonempty (J → O)]
    (e : J → I) (he : Function.Injective e) (F : (I → O) → ℝ≥0∞) :
    Ex (unif (I → O)) F = Ex (unif (I → O)) fun T => Ex (unif (J → O)) fun U => F (Function.extend e U T) := by
  refine Ex_involution (fun p : (I → O) × (J → O) => (Function.extend e p.2 p.1, p.1 ∘ e)) (fun p => ?_) F
  ext i
  · by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi; simp [he.extend_apply]
    · simp [Function.extend_apply' _ _ _ hi]
  · simp [he.extend_apply]

end QuorumLock
