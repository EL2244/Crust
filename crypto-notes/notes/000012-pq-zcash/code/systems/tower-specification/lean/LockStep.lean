import Advice.ChildMap
import TowerChecks.PlainFromModel
/-! lockstep text FILE | check CIRCUIT EXPANDED ADVICE : the circuit of V with the virtual actions LOCK and STEP, as the program circuits treats V.
lockstep outer C AGE FILE : V without the history proof's verifier, for groups of C, with the slot empty if AGE is 0. -/
open CompiledCircuits Advice.WalletParts

def main (args : List String) : IO UInt32 := do
  let c : Cfg := { Kit.c4 with age := 16, dv := 3 }
  match args with
  | ["text", file] => (circuitV c).write file; pure 0
  | ["outer", groups, age, file] => (circuitV0 { c with C := groups.toNat!, age := age.toNat! } 34).write file; pure 0
  | ["check", cf, xf, af] =>
    let c0 ← IO.FS.readBinFile cf; let ex ← IO.FS.readBinFile xf
    let l := (circuitV c).advice (← IO.FS.readBinFile af)
    let [(p, L), g] := l | throw (.userError "advice")
    let m := Advice.ChildMap.map c g
    let r := c.checkC c0 ex p L g (advOf l) m (Advice.ChildMap.arithmetic c g m)
    IO.println s!"checkC: {r}"
    pure (if r then 0 else 1)
  | _ => throw (.userError "lockstep text FILE | outer C AGE FILE | check CIRCUIT EXPANDED ADVICE")
