import Ring.Negacyclic
import Ring.Fp
set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind NP
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

/-- A challenge with coefficients in {-1, 0, 1} and n nonzero ones (60, or fewer when SampleInBall is cut
at 384 bytes). -/
def IsChallenge (n : Int) (c : NP Int) : Prop :=
  (∀ j, j < 256 → c.coeff j = -1 ∨ c.coeff j = 0 ∨ c.coeff j = 1) ∧
    sumTo 256 (fun j => (iv (c.coeff j ≠ 0) : Int)) = n

theorem challenge_cc0 {n : Int} {c : NP Int} (h : IsChallenge n c) : (c * c.conj).coeff 0 = n := by
  rw [← ip_eq, ← h.2]
  apply sumTo_congr; intro j hj
  rcases h.1 j hj with e | e | e <;> rw [e] <;> rfl

end Sig
