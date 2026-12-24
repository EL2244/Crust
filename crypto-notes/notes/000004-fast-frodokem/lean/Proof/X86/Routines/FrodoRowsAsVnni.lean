import Proof.X86.Routines.FrodoRowsAs5
import Proof.X86.Routines.FrodoRowsAsVnniLaid

/-!
# `frodo_rows_as_vnni`: `_CORRECT` and `_SAFE`

The lists of products of this variant, in the program of `Proof/X86/Routines/FrodoRowsAs5.lean`.
-/

namespace FrodoAsm.X86

/-- The first sixteen columns, where the dimension is no multiple of 32. -/
private theorem odd_pass : as5_pass frodo_as5v_odd V512 16 := by
  rintro ⟨r, z, zf, m, ev⟩
  rw [file16_eta r, file32_eta z]
  simp only [as5_forall, wlanes, Nat.reduceMul, Nat.reduceAdd, List.forall_mem_cons, as5_four]
  wide_eval frodo_as5v_odd [as5_total_256 (sz := V512) (by decide), List.cons_append,
    List.nil_append, true_and, and_true, Nat.reduceEqDiff, false_imp_iff, List.not_mem_nil,
    implies_true]

/-- A step of 32 columns. -/
private theorem step_pass : as5_pass frodo_as5v_step V512 32 := by
  rintro ⟨r, z, zf, m, ev⟩
  rw [file16_eta r, file32_eta z]
  simp only [as5_forall, wlanes, Nat.reduceMul, Nat.reduceAdd, List.forall_mem_cons, as5_four]
  wide_eval frodo_as5v_step [as5_total_512, List.cons_append, List.nil_append, true_and,
    and_true, false_imp_iff, List.not_mem_nil, implies_true]

private theorem both :
    rows_as_correct frodo_rows_as_vnni_mc high_zero ∧ rows_as_safe frodo_rows_as_vnni_mc :=
  as5_statements odd_pass step_pass frodo_rows_as_vnni_mc_bridge frodo_rows_as_vnni_ok (by decide)

/-- A call writes the product of the rows and `S`. -/
theorem FRODO_ROWS_AS_VNNI_SUBROUTINE_CORRECT :
    rows_as_correct frodo_rows_as_vnni_mc high_zero := both.1

theorem FRODO_ROWS_AS_VNNI_SUBROUTINE_SAFE : rows_as_safe frodo_rows_as_vnni_mc := both.2

end FrodoAsm.X86
