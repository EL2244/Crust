/-! The switches of the mutated game (see build.py). -/
initialize activeMutants : List String ← do pure (((← IO.getEnv "MUTANT").getD "").splitOn ",")
/-- The corrupt party of Party.lean, and the length and position of the bits that it flips. -/
initialize cheat : List Nat ← do pure ((((← IO.getEnv "CHEAT").getD "9").splitOn ",").map String.toNat!)
def cheatOn (i : Nat) (m : List Bool) : List Bool :=
  if cheat.getD 0 9 = i ∧ cheat.getD 1 0 = m.length then m.modify (cheat.getD 2 0) (!·) else m
def mutant (name : String) : Bool := activeMutants.contains name
