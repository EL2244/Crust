import Aeneas

/-! Types whose values the translated code only passes on: three guards, and the choice of a Keccak permutation. -/

abbrev cpu.DitGuard := Unit
abbrev secret.Operation := Unit
abbrev frodo.kernel.SteadyMultiply := Unit
abbrev keccak.Keccak := Nat
