import Module
/-! export five|eight DIR: writes DIR/p.ID, the statements of each circuit as op lists. -/
open Module Tools
def main (a : List String) : IO Unit := do
  let R := regOf a[0]!
  for i in R.ids do
    let l := parts cfg R i
    for p in l do
      if p.ports.length ≠ p.stm.port.length then throw (IO.userError s!"id {i} part {p.name}: {p.stm.port.length} ports")
    IO.FS.writeBinFile s!"{a[1]!}/p.{i}" (putParts l)
