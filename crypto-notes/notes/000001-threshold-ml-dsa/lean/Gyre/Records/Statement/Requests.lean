import Gyre.Records.Statement.Reader
/-! # What the solvers for the identity signatures and the KEM ask

The solvers `forger` and `distinguisher` run the adversary once, beside the parties with typed inputs. The counts follow from the number of moves alone. -/
noncomputable section
namespace Gyre.Records.Typed
open Common
open Gyre.Engine (Setup Suite)

/-- Against `a` moves, a forger of an identity key asks for at most `(p.N + 1) a` signatures, and a distinguisher of the KEM for at most `p.N a`
decapsulations. -/
def Requests (Γ : Suite) : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc mat H E (𝒜 : Adversary p π)
  (NG N a : ℕ), (∀ k, (𝒜 k).Calls Sum.isRight a) → let B := client enc mat Γ H E NG N 𝒜
  (∀ i vk, (forger p.C B i vk).Calls Sum.isRight ((p.N + 1) * a)) ∧ ∀ t l x, (distinguisher p.C B t l x).Calls Sum.isRight (p.N * a)
end Gyre.Records.Typed
