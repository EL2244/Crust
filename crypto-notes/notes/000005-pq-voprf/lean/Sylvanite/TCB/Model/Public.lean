import Aeneas
/-! The declassification marks of code/ct change nothing. Proved of its code in TCB/Ct/Holds.lean. -/
open Aeneas Aeneas.Std Result

def sylvanite_ct.public64 (x : Std.U64) : Result Std.U64 := ok x
@[step] theorem sylvanite_ct.public64_spec (x : Std.U64) : sylvanite_ct.public64 x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.public64]

def sylvanite_ct.public_bool (x : Bool) : Result Bool := ok x
@[step] theorem sylvanite_ct.public_bool_spec (x : Bool) : sylvanite_ct.public_bool x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.public_bool]

def sylvanite_ct.public_slice {T : Type} (_x : Slice T) : Result Unit := ok ()
@[step] theorem sylvanite_ct.public_slice_spec {T : Type} (x : Slice T) :
    sylvanite_ct.public_slice x ⦃ _ => True ⦄ := by
  simp [sylvanite_ct.public_slice]
