import tools.CappedParts
/-! ExportCapped DIR: writes DIR/p.ID, the application constraints of each circuit as op lists. -/
open Tools
def main (a : List String) : IO Unit := do
  for i in CompiledCircuits.Cfg.ids7 do
    let l := parts net i
    for p in l do
      if p.ports.length ≠ p.stm.port.length then throw (IO.userError s!"id {i} part {p.name}: {p.stm.port.length} ports")
    let b := putParts l
    IO.FS.writeBinFile s!"{a.head!}/p.{i}" b
    IO.println s!"id {i}: {l.map (·.name)}, {b.size} bytes"
