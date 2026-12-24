namespace Control
@[instance_reducible] def Count : Type := Nat
instance (priority := high) : Add (no_index Count) := ⟨fun a _ => a⟩
end Control
