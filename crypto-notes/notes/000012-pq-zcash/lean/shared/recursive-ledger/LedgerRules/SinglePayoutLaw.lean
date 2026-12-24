import LedgerRules.LaneInstance
/-! 'one' on LaneInstance: no input, one payout, not a mint; it meets the law of pressF_pay. -/
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
variable {W E : Type} [DecidableEq W] (c : Cf W E)
def one (x : (reads c).Sec) : Bool := x.2.2.vin == 0 && x.2.2.ins.isEmpty && x.2.2.outs.length == 1 && x.2.2.outs.all (!isMint ·)
theorem one_law (y : (reads c).Sec) (h : one c y) : (reads c).vin y = 0 ∧ ∀ m v, (reads c).mints m v y = [] := by
  simp only [one, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1.1, fun m v => List.map_eq_nil_iff.2 (List.filter_eq_nil_iff.2 fun a u => ?_)⟩
  obtain ⟨_, _, u⟩ := List.mem_flatMap.1 u
  obtain ⟨k, e, _⟩ := mem_mints u
  have : a.2 ∈ y.2.2.outs := by have := List.mem_of_getElem? e; unfold item at this; split at this <;> simpa [Item.outs, Sec.tx] using this
  simpa using h.2 _ this
#print axioms one_law
end LedgerRules.ChainCircuits.TransparentLane
