import MoulinUnaided.Carries.Statement.Active
import MoulinUnaided.Proof.Active.Clash
/-! # Two inputs of streams with one hashed form give a collision of the hash -/
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools collision_eq)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {n : ℕ}

variable {K₀ X : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin Z.n)
  (F₀ : K₀ → Half κ σ (KeyChain.Context (plan T) κ σ X) → Octets 32) (A : PlayerC Q T L n κ σ X (Forgery τ))
theorem clash_leC : collision (.random IdealSigner.Oracle.law) (fun x => pure (flat T x)) (Crossed.toClash (flat T)
    (Crossed.apart (Crossed.judged party F₀ (gameC ((boardC Q T L n).unanswered 4) A)))
    (.inr (.pad, 0, 0, (⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), []))) ≤ collisionsC party F₀ A := by
  rw [collisionsC, collision_eq, collision_eq, toHashC, Functor.map_map]
  refine Env.pr_mono_map _ _ fun x _ h => ?_
  have ex := clash h.1 h.2
  rw [dif_pos ex]
  exact ex.choose_spec.2.2
end MoulinUnaided.Active
