import MoulinProg.ShipCalls
/-! The type check for secrets on the program with Keccak linked, procedure by procedure. -/
namespace Threshold.MoulinProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JPf
theorem typedL0 : (part 4 linkL 0).all (okAt usedAt) = true := by decide +kernel
theorem typedL1 : (part 4 linkL 1).all (okAt usedAt) = true := by decide +kernel
theorem typedL2 : (part 4 linkL 2).all (okAt usedAt) = true := by decide +kernel
theorem typedL3 : (part 4 linkL 3).all (okAt usedAt) = true := by decide +kernel
theorem topsL : JCode.shipped.all (fun p => okHere usedAt p.body (p.head.env true) && (p.head.env true).arr 1 && (p.head.env true).arr 4 &&
    (p.head.env true).arr 5) = true := by decide +kernel
theorem linked_checked : JCode.shipped.all (·.entryChecked) = true := List.all_eq_true.2 fun p hp => by
  have h := List.all_eq_true.1 topsL p hp
  simp only [Bool.and_eq_true] at h
  simp only [Proc.entryChecked, Proc.checked, Bool.and_eq_true]
  exact ⟨⟨⟨ok_of (fun p hp => calls_in p (List.mem_append_left _ hp)) (all_parts typedL0 typedL1 typedL2 typedL3) _
    (calls_in p (List.mem_append_right _ hp)) _ h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩
end Threshold.MoulinProg
