import Small.GlueInA
/-! The first part of the entry. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir

/-- What the proof needs of the registers. -/
structure Conv (T : Target) : Prop where
  stored : ∀ r ∈ stored T, r ≠ T.sp ∧ r < 32 ∧ (r ∉ T.free ∨ r ∈ 30 :: T.args)
  regs : T.fp ≠ T.sp ∧ T.fp < 32 ∧ T.sp < 32 ∧ T.sp ≠ 30 ∧ T.fp ≠ 30 ∧ T.fp ≠ 0 ∧ T.sp ≠ 0 ∧ T.sp ∉ T.free ∧ 0 ∈ T.free ∧
    (T.pushes = false → 30 ∈ T.free)
  first : arg T 0 < 32 ∧ arg T 0 ≠ T.fp ∧ arg T 0 ≠ T.sp ∧ arg T 1 < 32 ∧ arg T 1 ≠ T.sp ∧
    T.args[0]? = some (arg T 0) ∧ T.args[1]? = some (arg T 1)
  rest : ∀ r ∈ T.args.drop 2, r < 32 ∧ r ≠ T.fp ∧ r ≠ T.sp ∧ r ≠ 0
  len : 6 ≤ T.args.length ∧ T.args.length ≤ 8 ∧ (Small.stored T).length ≤ 16
  pace : 8 ≤ pace T ∧ (over T = 8 ∧ T.pushes = true ∧ pace T * (Small.stored T).length = 80 ∨
    over T = 0 ∧ T.pushes = false ∧ pace T * (Small.stored T).length = 256)
theorem Two.conv {T : Target} (h : Two T) : Conv T := by
  rcases h with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

end Small
