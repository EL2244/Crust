import Oracle.Subst
namespace Threshold.Orc
open Skel
/-- Each call is answered at once (inl) or passed on under another name (inr). -/
def pass {X X' A : Type} (f : X → A ⊕ X') (x : X) : Prog X' A A := (f x).elim .ret (.ask · .ret)
abbrev tr {X X' A α : Type} (f : X → A ⊕ X') : Prog X A α → Prog X' A α := LazyTools.subst (pass f)
end Threshold.Orc
