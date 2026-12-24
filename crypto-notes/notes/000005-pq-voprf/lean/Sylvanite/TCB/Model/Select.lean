import Aeneas
/-! The selection of code/ct. Proved of its code in TCB/Ct/Holds.lean. -/
open Aeneas Aeneas.Std Result

def sylvanite_ct.if_top_bit64 (t x : Std.U64) : Result Std.U64 := ok (if 2 ^ 63 ≤ t.val then x else 0#u64)
@[step] theorem sylvanite_ct.if_top_bit64_spec (t x : Std.U64) :
    sylvanite_ct.if_top_bit64 t x ⦃ r => r.val = if 2 ^ 63 ≤ t.val then x.val else 0 ⦄ := by
  simp only [sylvanite_ct.if_top_bit64, WP.spec_ok]; split <;> rfl
