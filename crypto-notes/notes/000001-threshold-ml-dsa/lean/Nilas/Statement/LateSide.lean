import Nilas.Statement.Sent
import Nilas.Statement.Side
/-! # Approval at Answer with a chain's vote keys as identity keys

`Nilas.SideBound` for the wins of `Nilas.Statement.Count` and `Nilas.Statement.Sent`. The limits that `Nilas.Statement.Side` states hold here too. -/
noncomputable section
namespace Nilas.Count
open Common ShortLived
/-- The classical claim at the vote keys: each identity key's term becomes the vote key's forgery plus a collision. `Covers` gives
the whole verifier. -/
def SideBound : Prop := ∀ (P : Params) (S : Consensus.Suite) (W : Widths) (eS μ : ℝ) (n q qS U w : ℕ)
  (𝒜 : Leak.Adversary P (sideScheme S)), (signer P).Fit W eS μ → Leak.Moves P (sideScheme S) 𝒜 qS U w →
  (∀ i, (𝒜 i).Calls Leak.Call.isOracle q) →
  chance P (sideScheme S) n 𝒜 ≤ classicalSide P (sideScheme S) W eS μ n q qS U w 0 𝒜 -
      ∑ p ∈ Finset.range n, (sideScheme S).euf (Env.random fun _ => unif Out) (Leak.toEuf P (sideScheme S) n p 𝒜) +
      ∑ p ∈ Finset.range n, (S.euf (toVoteKey S (Leak.toEuf P (sideScheme S) n p 𝒜)) +
        S.coll (sideFinder S (Leak.toEuf P (sideScheme S) n p 𝒜)))
end Nilas.Count
namespace Nilas.Sent
open Common ShortLived
/-- The same for the responses that left. -/
def SideBound : Prop := ∀ (P : Params) (S : Consensus.Suite) (W : Widths) (eS μ : ℝ) (n q qS U w : ℕ)
  (𝒜 : Leak.Adversary P (sideScheme S)), (signer P).Fit W eS μ → Leak.Moves P (sideScheme S) 𝒜 qS U w →
  (∀ i, (𝒜 i).Calls Leak.Call.isOracle q) →
  chance P (sideScheme S) n 𝒜 ≤ Count.classicalSide P (sideScheme S) W eS μ n q qS U w 0 𝒜 -
      ∑ p ∈ Finset.range n, (sideScheme S).euf (Env.random fun _ => unif Out) (Leak.toEuf P (sideScheme S) n p 𝒜) +
      ∑ p ∈ Finset.range n, (S.euf (toVoteKey S (Leak.toEuf P (sideScheme S) n p 𝒜)) +
        S.coll (sideFinder S (Leak.toEuf P (sideScheme S) n p 𝒜)))
end Nilas.Sent
