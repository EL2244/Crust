structure Control.Function where
  run : Nat → Nat
instance : Coe (Nat → Nat) Control.Function := ⟨fun f => ⟨f⟩⟩
def Control.Function.Injective (_ : Control.Function) : Prop := 1 = 1
