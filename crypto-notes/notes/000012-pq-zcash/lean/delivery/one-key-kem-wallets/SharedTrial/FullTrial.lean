import SharedTrial.FastScan
/-! A full trial for every account that passes the first stage loses no row and adds none. -/
namespace LedgerRules.ChainCircuits.PD
open List Safe PS
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {X : PD W} (on : ∀ c, P.off c = false)
include on
theorem gated_eq (ik ad : W) (pkOf prs e) : (if X.pre o (List.length prs) ad e ik then X.recv o P ik pkOf ad prs e else none) = X.recv o P ik pkOf ad prs e := by
  cases h : X.recv o P ik pkOf ad prs e with
  | none => simp
  | some g => simp [(recv_pre on h).2]
end LedgerRules.ChainCircuits.PD
#print axioms LedgerRules.ChainCircuits.PD.gated_eq
