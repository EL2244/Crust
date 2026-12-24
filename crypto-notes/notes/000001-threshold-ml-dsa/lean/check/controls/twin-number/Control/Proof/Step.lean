def Control.Claim (n : Nat) : Prop := n < 9 → n < 18446744073709551621
theorem Control.step (n : Nat) : Control.Claim n := fun h => by omega
