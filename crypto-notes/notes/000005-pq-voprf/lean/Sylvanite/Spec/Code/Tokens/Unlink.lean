import Sylvanite.Spec.Code.Tokens.UnlinkTie
import Sylvanite.Spec.Lemmas.Code.Tokens.Bytes
import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
import Sylvanite.Spec.Lemmas.Math.Final.ClientLim
import Sylvanite.Spec.Tokens.Ideal
/-!
Helpers for unlinkability of tokens: the adversary together with the clients, and the verifiability environment for
it.
-/
open Aeneas Aeneas.Std ENNReal
namespace Sylvanite.Impl.Tok.Un
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme Vault

variable {Q : Type} {R : Q → Type} {Leak : Type} (S : Scheme Q R Leak) {M : Model Q R}

/-- The adversary together with the clients, whose secrets are left to the vault. -/
noncomputable def opened (k : Kind) (A : M.Adv UQ (UQ.Ans Leak) Bool) : VAdv M Leak Bool :=
  Pub.toVault Usize.max k (toModel A)

noncomputable def toVerifR (k : Kind) (b : Bool) (A : M.Adv UQ (UQ.Ans Leak) Bool) : Env M Leak Bool :=
  toVerif S b (opened k A)

end Sylvanite.Impl.Tok.Un
