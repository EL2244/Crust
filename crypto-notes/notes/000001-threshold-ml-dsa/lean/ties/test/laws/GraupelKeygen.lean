import Refine.GraupelKeygen.Statement.Table
/-! Prints the primes of the claims and the rows of the table. The file code/graupel/keygen/laws/values.txt holds them. -/
open Refine.GraupelKeygen

example : List.ofFn Graupel.Keygen.Checks.prime = Graupel.chainPrimes := by decide +kernel

def main : IO Unit := do
  IO.println (" ".intercalate (Graupel.chainPrimes.map toString))
  for s in shapes do
    IO.println (" ".intercalate (label s.kind :: (s.number :: s.count :: s.primes).map toString))
