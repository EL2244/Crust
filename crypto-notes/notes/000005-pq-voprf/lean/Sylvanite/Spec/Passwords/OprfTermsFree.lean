import Sylvanite.Spec.Passwords.OprfTermsQ
/-! The OPRF's term in the quantum claims about games that make no honest key. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Uc Quantum

/-- The bound of `QForeignLit`. It depends on the counts only. With verifiability (`v`) every response may be a try. -/
noncomputable def qfreeOprf {Leak : Type} (M : Reg Bytes) (κ : Numbers) (v : Bool) : Oprf (Qrom M) Leak where
  fits := qfits
  err _ _ n g t := let h := qlight n g; let n := { n with key := 0 }
    spread (κ.qinnerLite n.start (withKeys n h) t + if v then κ.qtries n.finish else 0) (qextract (withKeys n h)) +
      κ.qouterLite n h t

end Sylvanite.Pw
