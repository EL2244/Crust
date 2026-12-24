import Moulin.Proof.Signer.U.Spec
noncomputable section
namespace Moulin.Proof.Firm
open Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Common (Sends)
open Shared.Gauss (selfTarget)
def solved (C : Caps) (κ : ℕ) (B : Caller) : ℝ := let D := (toCore C).run ((toOne C κ).run B)
  3.82 * (Chain.mlwe ((toKey C).run D) + selfTarget ((toSis C).run D)) + Shared.GamesMoulin.Strong.msis ((toShort C).run D)
end Moulin.Proof.Firm
