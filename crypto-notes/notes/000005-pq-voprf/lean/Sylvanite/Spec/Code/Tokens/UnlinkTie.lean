import Sylvanite.Spec.Lemmas.Code.Tokens.UnlinkTie
/-!
The translation of an adversary of the unlinkability game on the Rust into one on the model: `back`, `trans` and
`toModel`.
-/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Un
open Sylvanite.Tok Sylvanite.Tok.Client Cl Final Final.Model Final.Scheme

/-- The inverse of the view. -/
noncomputable def back : BAction → machine.Action := Function.invFun actionV

variable {Q : Type} {R : Q → Type} {Leak : Type} {M : Model Q R}

abbrev Ans (Leak : Type) := Pub.MQ.Ans (L := L) Leak

/-- Queries go through the views, and answers come back through the inverse. -/
noncomputable def trans : ∀ q : UQ, Unit → Pub.MAdv M Leak pd (q.Ans Leak × Unit)
  | .new cfg i, u => if val (accept.config_ok cfg) = some true then
      (·, u) <$> call (RG := Ans Leak) (.new (cfgV cfg) i) else pure (false, u)
  | .start n op field origin now, u => (fun r => (r.map back, u)) <$>
      call (RG := Ans Leak) (.start n op.val (bytesV field.val) (bytesV origin.val) now.val)
  | .step n ev fault, u => (fun r => ((r.1, r.2.map back), u)) <$> call (RG := Ans Leak) (.step n (eventV ev) fault)
  | .reveal j, u => (·, u) <$> call (RG := Ans Leak) (.reveal j)
  | .pair j j', u => (·, u) <$> call (RG := Ans Leak) (.pair j j')

noncomputable def toModel {α} (A : M.Adv UQ (UQ.Ans Leak) α) : Pub.MAdv M Leak pd α := Prod.fst <$> wrap trans A ()

end Sylvanite.Impl.Tok.Un
