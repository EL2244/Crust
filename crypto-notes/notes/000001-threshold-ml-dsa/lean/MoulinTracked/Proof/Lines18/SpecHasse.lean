import MoulinTracked.Proof.Lines18.Spec

namespace MoulinTracked.Proof.Lines18

def FourColumns : Prop :=
  ∀ i j k l : Fin H, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → |∑ c, U c i * U c j * U c k * U c l| ≤ 1643

end MoulinTracked.Proof.Lines18
