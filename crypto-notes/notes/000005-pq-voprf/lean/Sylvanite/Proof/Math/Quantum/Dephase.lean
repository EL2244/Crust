import Sylvanite.Spec.Lemmas.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Wp
import Sylvanite.Proof.Math.Oracle.Bets
/-!
Lemmas on the random sign `flip`: two flips compose, the trivial flip and a repeated flip change nothing, and a flip
keeps `nsq`.
-/
open ENNReal
namespace Sylvanite.Quantum
variable {B : Type} {β : Type}

theorem flip_flip (θ θ' : B → Bool) (ψ : Vec B) :
    flip θ (flip θ' ψ) = flip (fun b => θ b ^^ θ' b) ψ := by
  funext b; cases h : θ b <;> cases h' : θ' b <;> simp [flip_apply, h, h']

theorem flip_false (ψ : Vec B) : flip (fun _ => false) ψ = ψ := rfl

theorem flip_self (θ : B → Bool) (ψ : Vec B) : flip θ (flip θ ψ) = ψ := by
  simp [flip_flip, flip_false]

variable [Fintype B]

theorem nsq_flip (θ : B → Bool) (ψ : Vec B) : nsq (flip θ ψ) = nsq ψ :=
  Finset.sum_congr rfl fun b _ => by cases h : θ b <;> simp [flip_apply, h]

end Sylvanite.Quantum
