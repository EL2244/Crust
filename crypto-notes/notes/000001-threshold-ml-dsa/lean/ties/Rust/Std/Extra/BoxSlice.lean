import Aeneas
/-! # From and Clone of boxed slices -/
open Aeneas Aeneas.Std Result
/-- A boxed slice from a slice is a copy of its items. -/
def BoxSlice.Insts.CoreConvertFromShared0Slice.from {T : Type} (inst : core.clone.Clone T) (s : Slice T) :
    Result (Slice T) := Slice.clone inst.clone s
/-- A boxed slice's clone copies each item. -/
def BoxSlice.Insts.CoreCloneClone.clone {T A : Type} (inst : core.clone.Clone T) (_ : core.clone.Clone A) (s : Slice T) :
    Result (Slice T) := Slice.clone inst.clone s
