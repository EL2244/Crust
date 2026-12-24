import Sylvanite.Spec.Final.Claims
import Sylvanite.Spec.Final.RedForger
import Sylvanite.Spec.Final.RedGuess
import Sylvanite.Spec.Final.RedLeak
import Sylvanite.Spec.Final.RedPassword
import Sylvanite.Spec.Final.RedVia
/-! The reductions of the claims, as compositions of the wrappers in this directory. -/
namespace Sylvanite.Final
open Model Scheme Bridge
variable {Z : Suite} {Leak Leak' Q : Type} {R : Q → Type}

/-- For adversaries that expect the leakage `f l`. -/
noncomputable def Reductions.seeing (red : Reductions Z Leak) (f : Leak → Leak') : Reductions Z Leak' where
  omu u A := red.omu u (Model.seeing (Srv.relabel f) A)
  prf u A := red.prf u (Model.seeing (Srv.relabel f) A)
  pw u g p A := red.pw u g p (Model.seeing (Pw.relabel f) A)

/-- The reductions run on `pre A`. -/
noncomputable def Reductions.after (red : Reductions Z Leak)
    (pre : ∀ {G : Type} {RG : G → Type} {α : Type}, Rom.Adv G RG α → Rom.Adv G RG α) :
    Reductions Z Leak where
  omu u A := red.omu u (pre A)
  prf u A := red.prf u (pre A)
  pw u g p A := red.pw u g p (pre A)

variable (ι : ∀ q : Bytes ⊕ Q, Comp Bytes (RB Bytes Block) (SumR (RB Bytes Block) R q))

/-- An adversary on strings, in the model that also has the queries `Q`. -/
noncomputable def typedAdv {G α} {RG : G → Type} (A : Rom.Adv G RG α) : (Rom.via ι).Adv G RG α :=
  upA ι (fun b => Comp.ask (R := SumR (RB Bytes Block) R) (.inl b)) A

variable (S : Scheme (Bytes ⊕ Q) (SumR (RB Bytes Block) R) Leak) (L : S.Last) (X : S.ClientSim)
  (E : S.Echo X) (n : ∀ q : Bytes ⊕ Q, Comp (Bytes ⊕ Q) (SumR (RB Bytes Block) R) (SumR _ R q))
  (base : OneAdv (Rom.via ι) Leak → Z.OmuAdv)

/-- From a forger against `u` keys to one against a single key, which `base` turns into a typed forger. -/
noncomputable def manyKeys (u : ℕ) (F : (Rom.via ι).Adv Srv (Srv.Ans Leak) Forgery) : Z.OmuAdv :=
  base (S.fresh.guess (u - 1 + 1) F)

/-- The reductions of the claims: each wraps the typed adversary, through `S.forger` for `prf` and `pw`, and ends with
`manyKeys`; `n` asks the last queries in their string form. -/
noncomputable def reductions : Reductions Z Leak where
  omu u A := manyKeys ι S base u (typedAdv ι A)
  prf u A := manyKeys ι S base u (S.forger L X E u (typedAdv ι A))
  pw u g p A := manyKeys ι S base u (S.forger L X E u (rewrite n (pwPrf X g p (typedAdv ι A))))

end Sylvanite.Final
