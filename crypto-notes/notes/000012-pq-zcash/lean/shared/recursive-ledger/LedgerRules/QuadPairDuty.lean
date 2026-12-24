import LedgerRules.VirtualPairDuty
import LedgerRules.BuiltSlotLaws
/-! The pair duty for the 4-ary history slot and the built slot. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} {two cv : Bool} {d m K : Nat}
theorem hQuad_pair (hP : P.Ok) (hl : two = true → P.lag = 0) : PairOnce o P (hQuad P two cv d m K) := fun r =>
  let ⟨_, r', _⟩ := runQuad_hist o hP hl r; hGap_pair o two hP hl r'
theorem hB_pair (hP : P.Ok) (hl : two = true → P.lag = 0) : PairOnce o P (hB P two d m K) := fun r =>
  hQuad_pair _ hP hl (BuiltLaws.dn r.dn)
#print axioms hQuad_pair
#print axioms hB_pair
end LedgerRules.ChainCircuits
