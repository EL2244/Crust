namespace Control
@[instance_reducible] def Whole : Type := Int
instance : CoeTail (Fin 5) (no_index Whole) := ⟨fun _ => (0 : Int)⟩
end Control
