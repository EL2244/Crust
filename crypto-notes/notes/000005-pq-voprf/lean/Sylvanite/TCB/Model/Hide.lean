import Aeneas
/-! The optimisation barriers on references of code/ct change nothing. Proved of its code in TCB/Ct/Holds.lean. -/
open Aeneas Aeneas.Std Result

def sylvanite_ct.hide_ref {T : Type} (x : T) : Result T := ok x
@[step] theorem sylvanite_ct.hide_ref_spec {T : Type} (x : T) : sylvanite_ct.hide_ref x ⦃ r => r = x ⦄ := by
  simp [sylvanite_ct.hide_ref]

def sylvanite_ct.keep {T : Type} (_x : Slice T) : Result Unit := ok ()
@[step] theorem sylvanite_ct.keep_spec {T : Type} (x : Slice T) : sylvanite_ct.keep x ⦃ _ => True ⦄ := by
  simp [sylvanite_ct.keep]
