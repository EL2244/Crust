structure Control.Mid
instance Control.a {n : Nat} : CoeHead (Fin n) Control.Mid := ⟨fun _ => ⟨⟩⟩
instance (priority := high) Control.b : CoeTail Control.Mid Int := ⟨fun _ => 0⟩
