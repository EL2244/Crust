def Control.Nat : Type 1 := PUnit
instance : Add Control.Nat := ⟨fun a _ => a⟩
instance : OfNat Control.Nat 1 := ⟨PUnit.unit⟩
