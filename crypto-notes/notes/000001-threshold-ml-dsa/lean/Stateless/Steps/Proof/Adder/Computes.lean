import Stateless.Steps.Proof.Adder.Wires
import Stateless.Steps.Proof.Adder.Output
/-! # The adder computes the top bits of the sum -/
namespace Stateless.Steps

/-- **Computes.** -/
theorem computes : Computes := fun k plan iA iB r stA stB =>
  output_of_meets k plan ((order k plan).meets iA iB r stA stB) _ _ fun i o e => by simp only [Circuit.eta, e]
end Stateless.Steps
