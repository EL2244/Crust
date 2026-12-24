import Proof.X86.Routines.FrodoRowsSa5
import Proof.X86.Routines.FrodoRowsSaVnniLaid

/-!
# `frodo_rows_sa_vnni`: `_CORRECT` and `_SAFE`

The lists of the inner loops are passes as `Proof/X86/Routines/FrodoRowsSa5.lean` has them.
-/

namespace FrodoAsm.X86

theorem sa5v_rows :
    sa5_row frodo_sa5v_row_ymm V512 2 ∧ sa5_row frodo_sa5v_row_zmm V512 4 := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  all_goals
    refine and_assoc.1 (and_assoc.1 (and_assoc.1 (and_assoc.1 ⟨?_,
      fun i h h' => wide_run_keeps_gpr (by revert i; decide +kernel) v,
      fun j h => wide_run_keeps_vec (by revert j; decide +kernel) v⟩)))
    obtain ⟨r, z, zf, m, ev⟩ := v
    rw [file16_eta r, file32_eta z]
    simp only [frodo_sa5v_row_ymm, frodo_sa5v_row_zmm, sa5_out, sa5_sum, sa5_store, Nat.reduceAdd,
      Nat.reduceMul, Nat.reduceEqDiff, ite_true, ite_false]
    wide_eval id [sa5_load_eq, List.cons_append, List.nil_append, and_self]

/-- A call adds the product by eight rows. -/
theorem FRODO_ROWS_SA_VNNI_SUBROUTINE_CORRECT :
    rows_sa_correct frodo_rows_sa_vnni_mc 8 high_zero :=
  (sa5_statements frodo_rows_sa_vnni_mc_bridge frodo_rows_sa_vnni_ok (by decide) sa5v_rows.1
    sa5v_rows.2).1

theorem FRODO_ROWS_SA_VNNI_SUBROUTINE_SAFE : rows_sa_safe frodo_rows_sa_vnni_mc 8 :=
  (sa5_statements frodo_rows_sa_vnni_mc_bridge frodo_rows_sa_vnni_ok (by decide) sa5v_rows.1
    sa5v_rows.2).2

end FrodoAsm.X86
