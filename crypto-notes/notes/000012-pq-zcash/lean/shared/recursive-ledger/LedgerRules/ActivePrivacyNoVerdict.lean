import LedgerRules.ActivePrivacyClauses
import LedgerRules.DeliveryNoVerdict
/-! Active privacy on the class that reads no verdict of honest code, deliveries included. -/
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv.DeliverySim
def inFree (g : CoreLeakView.Dial) (x : List Ev) : Bool := CoalitionObjects.inWild g x || DeliveryRuns.inWildD g x
theorem free_K {P : Par} {two : Bool} (hP : P.Ok) (hv : P.vt = .empty) (hl : two = true → P.lag = 0) (hw : P.win.toNat < 2 ^ 63) (R mde dc) [Lives P two R] [Rich P] :
    Active (design P two R) mde (dialOf P two R) dc (inFree (dialOf P two R)) :=
  have d := dial_ok (two := two) hP hv R; have dl := dial_all hl hw R
  have an := @Bool.and_eq_true_iff
  (Follows.or (follows_of d (fun _ h => (an.1 h).1) fun _ _ => CoalitionObjects.obeys_wild d dl)
    ⟨fun _ h => (an.1 (an.1 h).1).1, fun _ _ p h => (DeliveryRuns.fol_wildD d dl p h).imp_right (·.1)⟩).active d hl dc
end LedgerRules.Criterion
#print axioms LedgerRules.Criterion.free_K
