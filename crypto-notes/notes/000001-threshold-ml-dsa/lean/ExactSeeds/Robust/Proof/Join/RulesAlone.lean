import ExactSeeds.Robust.Proof.Join.RelRules
import ExactSeeds.Robust.Proof.RulesGrow
import ExactSeeds.Robust.Proof.RulesStep
/-! # The state on which one party applies the rules -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup

variable {Γ : Profile}
/-- The state on which a party applies the rules. -/
def alone (reqs : List (BatchReq Γ.N)) (p : Local Γ) : Robust.State Γ (Held noRule) :=
  { Robust.State.start (Held.empty noRule) with batches := reqs.map (⟨·, true, false, false⟩), party := fun _ => p }
/-- `c t₀` from the request and the first reply. -/
abbrev hints (H : Bytes → Out) (a : Rho × Mat) (s : Pair) : Request Γ → Option Reply → ℕ → Vec 6 ℤ :=
  Robust.Proof.hintOf H (a, image a.2 s)
end ExactSeeds.Robust.Join.Proof
