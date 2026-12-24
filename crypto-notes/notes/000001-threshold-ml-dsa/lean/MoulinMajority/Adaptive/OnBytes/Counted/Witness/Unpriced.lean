import MoulinMajority.Adaptive.OnBytes.Counted.Proof.Join
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
/-! # No result of a program depends on the prices -/
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
theorem unpriced : Unpriced := fun _ k D S y η y' η' => ⟨runs_unpriced k D S y η y' η', funext₂ fun _ _ => by
  unfold Kem.runs
  rw [Cost.Unpriced.layer_eq (E := library k D S y η) (E' := library k D S y' η') rfl rfl], fun _ _ _ _ _ => carried k D S y η y' η'⟩
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
