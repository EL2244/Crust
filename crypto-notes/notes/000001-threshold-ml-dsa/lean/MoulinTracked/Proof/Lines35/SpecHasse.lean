import MoulinTracked.Proof.Lines35.Spec

namespace MoulinTracked.Proof.Lines35

def FourColumns : Prop :=
  ∀ i j k l : Fin H, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → |∑ c, U c i * U c j * U c k * U c l| ≤ 1650

end MoulinTracked.Proof.Lines35
