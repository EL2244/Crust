import Faest.Proof.SepCalls
import Test.Toy
/-! The attack of the separation exists for the scheme of `Test/Toy.lean`. -/
namespace Faest.Pins

/-- Some program makes the attack's uses of the cipher as calls. -/
theorem attack_exists : ∃ A, toy.IsAttack 1 0 A := ⟨_, Sep.Calls.isAttack 0⟩

end Faest.Pins
