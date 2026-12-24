import Sylvanite.Spec.Final.QClaims
/-! Counts of calls in any oracle model. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme
variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak : Type}

/-- `Within` of Claims.lean, for any oracles. -/
def Spent {G : Type} {RG : G → Type} {α : Type} (A : M.Adv G RG α) (s : G → List Srv)
    (c : G → List (Cli Unit)) (n : Count) : Prop :=
  Model.Hashes A n.hash ∧
  (∀ p ∈ [(Srv.wKey, n.key), (Srv.wUpkeep, n.upkeep), (Srv.wEval, n.eval), (Srv.wValue, n.value),
    (Srv.wCheck, n.check), (Srv.wSession, n.session), (Srv.wFinish, n.close)],
    Calls A (fun q => ((s q).map p.1).sum) p.2) ∧
  ∀ p ∈ [(Cli.wLoad, n.load), (Cli.wStart, n.start), (Cli.wFinish, n.finish)],
    Calls A (fun q => ((c q).map p.1).sum) p.2

end Sylvanite.Final
