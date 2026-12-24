namespace Control
abbrev Cast (n : Nat) := CoeT Nat n Int
scoped instance (priority := high) c (n : Nat) : Cast n := ⟨0⟩
end Control
