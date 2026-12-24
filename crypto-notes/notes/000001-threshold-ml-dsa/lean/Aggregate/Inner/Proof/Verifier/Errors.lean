import Aggregate.Inner.Statement.Errors


namespace Aggregate.Iop.Inner

instance codeOkDecidable (c : Code) : Decidable c.Ok := by unfold Code.Ok; infer_instance
instance widthsDecidable (P : Pins) : Decidable P.Widths := by unfold Pins.Widths; infer_instance
instance pinsOkDecidable (P : Pins) : Decidable P.Ok := by unfold Pins.Ok; infer_instance

def meets (P : Pins) : Bool := decide P.Ok && (P.lines (2 ^ 256)).all fun x => decide (x ≤ 1 / 2 ^ 218)

theorem meets_iff (P : Pins) :
    meets P = true ↔ P.Ok ∧ ∀ x ∈ P.lines (2 ^ 256), x ≤ 1 / 2 ^ 218 := by
  simp only [meets, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]

theorem pins_meet : [pins8, pins10, pins12].all meets = true := by decide +kernel

theorem lines_ok : LinesStmt := fun P hP => (meets_iff P).1 (List.all_eq_true.1 pins_meet P hP)

end Aggregate.Iop.Inner
