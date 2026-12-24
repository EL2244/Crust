import Sylvanite.Spec.Math.Tokens.Machine
import Sylvanite.Spec.Tokens.Wire
/-!
`Next.map` applies maps to the nonces, authenticators and stored wallets in a step of the client machine, the model of
code/tokens/src/{accept,machine}.rs.
-/
namespace Sylvanite.Tok.Client

variable {L : Lib} {N A W : Type}

variable {N' A' W' : Type} (f : N → N') (g : A → A') (h : W → W')

def Next.map (x : Next L N A W) : Next L N' A' W' := (x.1, x.2.1.map f g, x.2.2.map f g h)

end Sylvanite.Tok.Client
