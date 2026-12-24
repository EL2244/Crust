import Sylvanite.Spec.QuantumExp
import Sylvanite.Spec.Math.Quantum.Peek
import Sylvanite.Spec.Math.Quantum.LazyInst
import Sylvanite.Spec.Math.Quantum.PrfPwClaims
/-! `Comp.Amort`: the weight of a program's calls plus a function of its result is bounded. -/
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Suite Seeding Bridge Function
open Sylvanite.Comp hiding pure

/-- The weight of the calls plus `φ` of the result is bounded. -/
inductive Comp.Amort {Q α : Type} {R : Q → Type} (w : Q → ℕ) (φ : α → ℕ) : Comp Q R α → ℕ → Prop
  | pure (a n) : φ a ≤ n → Amort w φ (.pure a) n
  | query (q k n m) : (∀ r, Amort w φ (k r) n) → w q + n ≤ m → Amort w φ (.query q k) m
  | sample {β : Type} (p : PMF β) (k n) : (∀ b, Amort w φ (k b) n) → Amort w φ (.sample p k) n

end Sylvanite
