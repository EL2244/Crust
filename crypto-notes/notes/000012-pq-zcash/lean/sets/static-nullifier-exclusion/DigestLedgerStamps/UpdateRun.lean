import CheckRun.CircuitFile
import DigestLedgerStamps.UpdateNodeSoundness
/-! Runs the checker of unode_sound, which contains that of upd_sound, on exported update circuits. Arguments: files. -/
open TowerField RowChecker Leaf CircuitFile ClearedLeafRows.SharedGadgets

/-- Parameters: shard digits, depth, pairs an item, copies, pairs a copy, items, id, zero words of the accumulator,
first block and length of a copy, and the accumulator's value. -/
def checkUpdate (f : File) : Except String String := do
  let p := f.params; let R := tableK f.g; let m := index R; let find := finder m
  let (c, d, per, k, r, ni, id, nz, tb, len) := (p[0]!, p[1]!, p[2]!, p[3]!, p[4]!, p[5]!, p[6]!, p[7]!, p[8]!, p[9]!)
  let jump s nh := if s = k * r then f.zb + 1 else if s % r = 0 then tb + s / r * len else nh
  let ix it q := (it % (k / per) * per + q) * r + it / (k / per)
  let outs it := 256 * (f.zb + (it + 1) * ((per + 15) / 16 + 1)) + 184
  let lg := if ni = 1 then 0 else (ni - 1).log2 + 1
  let (_, s) ← checkN ⟨"test", 0, 0, 0, 0, fun _ => 0⟩ f.o f.zb f.cap R f.fresh find c d per (k * r) ni jump ix outs lg id nz
    ((p.extract 10).toList.map (.ofNat 64))
  pure s!"{ni} items of {2 * per} keys to depth {d}, {f.rows} constraints, {coverage R find s.used}"

def main (args : List String) : IO Unit := args.forM fun path => do report path (checkUpdate (← load file path))
