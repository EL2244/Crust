import Quantum.Hybrid.Proof.Rule
import Quantum.Hybrid.Proof.Chain
import Quantum.Hybrid.Proof.Binding
/-! # The rules for quantum and classical queries hold -/
namespace Quantum.Hybrid
theorem main : Claim :=
  ⟨Common.Walk.collideHybrid, shape, collision, Common.Walk.LinkRun.hashChainHybrid, Extract.Induct.bindingHybrid⟩
end Quantum.Hybrid
