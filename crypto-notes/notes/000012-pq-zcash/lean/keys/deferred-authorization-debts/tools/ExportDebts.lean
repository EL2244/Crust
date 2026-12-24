import tools.DebtParts
/-! ExportDebts DIR debts|alone [K..]: reads DIR/sizes and writes DIR/p.ID for the ids whose relations differ from the recursive design's.
    With numbers, it writes instead DIR/without-K/p.ID for the steps with debts, where they have a check numbered K, without it. -/
open Tools
def main (a : List String) : IO Unit := do
  let debts := a[1]! = "debts"; let z ← readWith sizes s!"{a.head!}/sizes"
  for k in (a.drop 2).map String.toNat! do
    IO.FS.createDirAll s!"{a.head!}/without-{k}"
    for i in [9, 11, 12, 13, 22, 20] do
      let b := putParts (parts z true i k)
      if b.size ≠ (putParts (parts z true i)).size then IO.FS.writeBinFile s!"{a.head!}/without-{k}/p.{i}" b
  if a.length > 2 then return
  for i in ids debts do
    let l := parts z debts i
    for p in l do
      if p.ports.length ≠ p.stm.port.length then throw (IO.userError s!"id {i} part {p.name}: {p.stm.port.length} ports")
    IO.FS.writeBinFile s!"{a.head!}/p.{i}" (putParts l)
