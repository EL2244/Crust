import MoulinMajority.Sealed.Adaptive.Moves.Same.Proof.Controls
/-! # The theorems on the machines of key runs on bytes under falls and those of the static game -/
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
theorem sameStep : SameStep := sameStep_holds
theorem sameTest : SameTest := sameTest_holds
theorem oneToOne : OneToOne := oneToOne_holds
theorem met : Met := met_holds
theorem noFill : NoFill := noFill_holds
theorem otherName : OtherName := otherName_holds
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same
