import Module
/-! check five|eight DIR: runs the test of the registry on the files in DIR. -/
open Module CompiledCircuits LedgerRules.BackendDecider
def main (x : List String) : IO UInt32 := do
  let R := regOf x[0]!; let dir := x[1]!
  let k ← IO.FS.readBinFile s!"{dir}/k"; let b ← readCircuits R dir; let key ← readKey dir; let (d, a) ← readAdvice cfg R dir
  let small := x[0]! = "five"
  let r := if small then cfg.rec5 k b d key else rec8 cfg k b d a key
  IO.println s!"{if small then "rec5" else "rec8"} {r}"
  if !r then
    IO.println s!"key {regKey k (reg R b) == ws4 key}, circuits that fail {R.ids.filter fun i => !(if small then cfg.one5 b d i else one8 cfg b d a i)}"
  pure (if r then 0 else 1)
