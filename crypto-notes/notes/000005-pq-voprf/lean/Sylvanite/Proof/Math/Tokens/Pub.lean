import Sylvanite.Spec.Math.Tokens.Pub
import Sylvanite.Proof.Math.Tokens.Lib
import Sylvanite.Proof.Math.Tokens.Vault
/-!
`Tie` states that the unlinkability game on byte strings (`plain`) equals the game on handles over the vault. `U` is
the longest list that the machine can hold.
-/
open ENNReal
namespace Sylvanite.Tok.Pub
open Final Final.Model Final.Scheme Client Vault

variable {L : Lib} {N A W : Type}

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R} {pd : ℕ → Bytes} (U : ℕ)

/-- The game on byte strings is the game on handles over the real vault. -/
def Tie (M : Model Q R) (pd : ℕ → Bytes) : Prop := ∀ (k : Kind) (lim : ℕ∞) (b : Bool) (A : MAdv M Leak pd Bool),
  S.withClients lim (Prod.fst <$> wrap (plain U k b) A { wallets := fun _ => [] }) =
    S.withClients lim (toVerif S b (toVault U k A))

end Sylvanite.Tok.Pub
