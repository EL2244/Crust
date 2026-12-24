import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Proof.Costs.KeyBase
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common Rime.Estimates.Keygen
theorem weighs_each {Q α : Type} {R : Q → Type} {ω : Q → ℕ} {k n : ℕ} {f : Fin k → Prog Q R α} (h : ∀ i, Weighs ω (f i) n) :
    Weighs ω (each k f) (k * n) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine Weighs.mono (n := n + (k * n + 0)) ?_ (le_of_eq (by ring))
    exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
end Rime.Estimates.Costs
