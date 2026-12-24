import Advice.ChildMap
import TowerChecks.PlainFromModel
/-! circuits text NAME FILE : writes the operations of circuit NAME for the compiler: S, V or V0 (V with its ports left free).
circuits check NAME CIRCUIT EXPANDED ADVICE : runs the test of the circuit file, part by part and whole. -/
open CompiledCircuits Advice.WalletParts

def timed (name : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  IO.println s!"{name}: {r}"
  IO.eprintln s!"{name}: {(← IO.monoMsNow) - t0} ms"
  (← IO.getStdout).flush
  pure r

def circuit (c : Cfg) : String → Circuit
  | "S" => circuitS c
  | "V" => circuitV c
  | _ => circuitV0 c 34

def main (args : List String) : IO UInt32 := do
  let c := Kit.c4
  match args with
  | ["text", name, file] => (circuit c name).write file; pure 0
  | ["check", name, cf, xf, af] =>
    let c0 ← IO.FS.readBinFile cf; let ex ← IO.FS.readBinFile xf
    let l := (circuit c name).advice (← IO.FS.readBinFile af)
    let (p, L) :: gs := l | throw (.userError "advice")
    let a := advOf l
    let _ ← timed "loads" fun _ => loads c0 (parse ex) 8192
    let r ← if name.startsWith "S" then do
        let _ ← timed "sound" fun _ => (c.R .s).checkG c.cv c.G ex 8192 p L gs
        let _ ← timed "complete" fun _ => (c.R .s).full c.cv c.G ex 8192 p (gs.map (·.1)) a
        timed "check" fun _ => c.check .s c0 ex p L gs a
      else if let [g] := gs then do
        let _ ← timed "sound" fun _ => c.cut.R.checkL c.cv [c.H] ex 8192 p L gs
        let _ ← timed "complete" fun _ => c.cut.R.fullL c.cv ex 8192 p [(c.H, g.1)] a
        let m := Advice.ChildMap.map c g; let e := Advice.ChildMap.arithmetic c g m; let T := table (parse ex) 8192; let i := index T
        unless ← timed "checkAsk" fun _ => HiddenChild.checkAsk c.child T (parse ex).NB i.find (p.port.map (·.2)) m e.1 e.2 do
          let show' := fun (l : List (Nat × TowerField.T)) => toString (l.map fun e => (e.1 / 256, e.1 % 256, e.2.c0.toNat))
          let z := Advice.ChildMap.missing c T i.find m e
          IO.println s!"{z.length} rows missing"
          for r in z.take 40 do IO.println s!"missing {r.ps.map fun x => (show' x.1, show' x.2)} = {show' r.c}"
        timed "checkC" fun _ => c.checkC c0 ex p L g a m e
      else do
        let s ← timed "sound" fun _ => c.cut.R.check c.cv ex 8192 (p.port.map (·.2)) p L
        let t ← timed "complete" fun _ => c.cut.R.fullL c.cv ex 8192 p [] a
        pure (s && t)
    pure (if r then 0 else 1)
  | _ => throw (.userError "circuits text NAME FILE | check NAME CIRCUIT EXPANDED ADVICE")
