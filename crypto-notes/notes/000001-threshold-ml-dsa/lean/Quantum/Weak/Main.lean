import Quantum.Weak.Proof.PairsTop
import Quantum.Weak.Proof.LuckTop
import Quantum.Weak.Proof.Thin
import Quantum.Weak.Proof.LuckTwoTop
import Quantum.Weak.Proof.SharpTop
import Quantum.Weak.Proof.Steps
/-! # One-way to hiding by weak tests: the theorems -/
namespace Quantum.Weak
theorem main : Claim := ⟨counts, ends, pairwise, last, walk, luck, thin, luckTwo, thinTwo⟩
theorem sharpWalk : SharpClaim := sharpClaim
theorem userSteps : StepsClaim := stepsClaim
end Quantum.Weak
