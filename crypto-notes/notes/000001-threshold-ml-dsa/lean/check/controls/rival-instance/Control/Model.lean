structure Control.Box where n : Nat
instance Control.plus : Add Control.Box := ⟨fun a b => ⟨a.n + b.n⟩⟩
