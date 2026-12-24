import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Model.Signing
import Rime.Estimates.Proof.Rest
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
noncomputable section
namespace Rime.Estimates.Costs
open Classical Finset Function Shared.Games Common Quantum
variable {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type}
def Billed (L : Layer I R α I' R' α') (o : Q → Bool) (price : Q → L.σ → ℕ) : Prog Q R α → L.σ → ℕ → Prop
  | .ret _, _, _ => True
  | .draw p k, s, n => ∀ b ∈ p.support, Billed L o price (k b) s n
  | .ask x k, s, n => if o x then ∀ r, Billed L o price (k r) s n else
      price x s ≤ n ∧ Law.Spends (fun _ => false) (L.host x s) 0 fun r _ => Billed L o price (k r.1) r.2 (n - price x s)
def Bills (L : Layer I R α I' R' α') (o : Q → Bool) (price : Q → L.σ → ℕ) (A : I → Prog Q R α) (n : ℕ) : Prop :=
  ∀ i, Law.Spends (fun _ => false) (L.first i) 0 fun y _ => Billed L o price (A y.1) y.2 n
def costFlags {ρ : Row} {W : World ρ.n} : Masked.Req ρ W → ℕ
  | .offer => 1 | .commit .. => 2 * ρ.K + 4 | .reveal .. => 2 * ρ.K + 6 | .sign .. => 20 * ρ.K + 2 * ρ.n + 5
  | .answer .. => 2 * ρ.K + 4 * ρ.n + 7
end Rime.Estimates.Costs
