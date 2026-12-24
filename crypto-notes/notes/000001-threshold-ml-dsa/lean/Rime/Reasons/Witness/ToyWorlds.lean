import Rime.Reasons.Statement.Claims
import Rime.Witness.Statement
/-! # Rime with reasons: the frame of the witnesses

The frame is that of Rime.Witness.Statement, with whole streams of both hashes as one more face. -/
open Rime.Model
noncomputable section
namespace Rime.Reasons.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen

/-- At each row, for each corrupt set of fewer than T parties and each honest party h, some world meets the premises of
the bounds, and P holds there on typed points, on bytes, on both hashes and on whole streams, for each setting of the
extra tests. Binds and Live.Sound are premises of no bound. Binds says that a signature fits one context and message,
so that its check can fail. Live.Sound says that the KEM opens its own ciphertexts, so that honest private messages
pass. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n), Face (signer ρ W) → Tests → Prop) : Prop :=
  ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C → ∃ W : World ρ.n, W.C = C ∧ W.h = h ∧
    Live.Scheme.Binds W.identity ∧ Live.Sound W ∧ (∃ U dl, Bound.Fit (G := setting ρ W) U dl) ∧ (Witness.counts ρ).Under W ∧
    (∃ w : Encoding.Wire (setting ρ W), Wired w) ∧ Readers fun Φ _ _ => ∀ x, P ρ W Φ x
end Rime.Reasons.Witness
