import GradedParts
/-! The circuits of the graded tower and the seal; build with --unit shared/recursive-ledger.
gradedcircuits text NAME FILE : writes the operations of circuit NAME for the compiler: V (item hashed), W (V in the eight-word form), S (wide signer, spread rule).
gradedcircuits check NAME CIRCUIT EXPANDED ADVICE : runs the test of the circuit file. -/
open CompiledCircuits LedgerRules.ChainCircuits Advice.WalletParts Advice.GradedParts

def circuit (c : Cfg) : String → Circuit
  | "S" => circuitSpread c
  | "W" => circuitWide c
  | _ => circuitV c

def main (args : List String) : IO UInt32 := do
  let c := { Cfg.stdFourW with branch := 2 }
  match args with
  | ["text", name, file] => (circuit c name).write file; pure 0
  | ["check", name, cf, xf, af] =>
    let c0 ← IO.FS.readBinFile cf; let ex ← IO.FS.readBinFile xf
    let l := (circuit c name).advice (← IO.FS.readBinFile af)
    let (p, L) :: g :: gs := l | throw (.userError "advice")
    let m := Advice.ChildMap.map c g; let e := Advice.ChildMap.arithmetic c g m
    let (test, r) := match name with
      | "S" => ("checkS", c.checkS c0 ex p L (g :: gs) (advOf l))
      | "W" => ("checkCWide", c.checkCWide c0 ex p L g (advOf (l ++ [(anP, anL)])) m e)
      | _ => ("checkC", c.checkC c0 ex p L g (advOf l) m e)
    IO.println s!"{test}: {r}"
    pure (if r then 0 else 1)
  | _ => throw (.userError "gradedcircuits text NAME FILE | check NAME CIRCUIT EXPANDED ADVICE")
