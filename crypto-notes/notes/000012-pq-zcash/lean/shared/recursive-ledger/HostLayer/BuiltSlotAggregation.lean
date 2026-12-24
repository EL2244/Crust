import HostLayer.BuiltSlotObjects
import LedgerRules.AggRunBuiltSlot
import LedgerRules.EmptyAskRunBuilt
/-! agg is LOST on the instantiated slot where pool packs show leaves (standard dials). -/
namespace LedgerRules.HostCore.OwnFileObjects
open LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.SortingForm LedgerRules.ChainCircuits.Late
open Boxed (ord)
variable (mde : Mode) (priv : Bool)
theorem agg_A : ¬ Meets (objA .stdFour (hB .stdFour false 13 8 16384) priv) mde .agg :=
  (duties_blt (Sw.quadOk ⟨false, false, true, true⟩ true 16384) ord).elim fun l _ =>
    (kept (dkN_law stdFour_ok priv) (devN_law stdFour_ok (dkN_law stdFour_ok priv)) (by decide) (Fast.lost_ofQ l Fast.runB mde)).2
theorem agg_own : ¬ Meets (@objN ⟨true⟩ .stdFour (hB .stdFour false 13 8 16384) priv) mde .agg := letI : ChainCircuits.Stream := ⟨true⟩
  (duties_blt (Sw.quadOk ⟨false, false, true, true⟩ true 16384) ord).elim fun l _ => upNode stdFour_ok priv (aggNQ l Fast.runNB)
end LedgerRules.HostCore.OwnFileObjects
#print axioms LedgerRules.HostCore.OwnFileObjects.agg_A
#print axioms LedgerRules.HostCore.OwnFileObjects.agg_own
