import Rime.Proof.Bound.Statement
import Rime.Witness.Live.Spec
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Common
def Passes : Prop := (∀ ℓ ∈ lines, ∀ W, 0 < Core.passRate (Open.setting ℓ W)) ∧ ∀ ρ ∈ allowed, ∀ W, 0 < Core.passRate (Masked.setting ρ W)
def MetBy {G : Setting} (T : Signer G) : Prop := 1 ≤ G.W.qG ∧ 1 ≤ G.W.qS ∧ ∃ (C' : PieceSet G) (ld : Party G), Fit C' ld ∧ ∀ c,
  ∃ (A : Foe T) (h N : ℕ), A.Caps Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls Call.isOra (A.shadow i) (h + 1)) ∧
    Sends Call.isOra A.shadow N ∧ 0 < (game T c).chance A.shadow
def Met : Prop := (∃ x : Choice, x.Ok) ∧ ∀ z ∈ Live.sizes,
  (∃ ℓ ∈ lines, ℓ.t = z.1 ∧ ℓ.n = z.2.1 ∧ ∃ W : World ℓ.n, #W.C = z.2.2 ∧ MetBy (Open.signer ℓ W)) ∧
  ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W : World ρ.n, #W.C = z.2.2 ∧ MetBy (Masked.signer ρ W)
end Rime.Bound
