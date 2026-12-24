import ChainFile
import Authority.ApprovalTables.Plain
/-! rename CHAIN FILES OUT: after files were edited, the names and digests that they now have. It writes OUT/empty.ch, with no block, and the files under their new names. -/
open ByteValidator hiding IO
open Native
def main (a : List String) : IO Unit := do
  let [p, d, out] := a | throw (.userError "usage")
  let f ← readChain p; let g ← getOracle; let mut pb := zero 32
  let mut head := (← IO.FS.readBinFile p) |> fun b => String.fromUTF8! (b.extract 0 ((b.findIdx? (· == 10)).getD 0))
  for z in f.brs do
    let l ← branchFiles d z.bd; let x := fun i => l.getD i .empty; let b := Br0.of (x 0) (x 1) (x 2) (x 3) (x 4) (x 5); let r := (z.rules.getD · 0)
    let c : Cfg := ⟨f.pid, r 0, r 1, r 2, r 3, ⟨0, [], 0, 0⟩, []⟩; let dg := fun ro s => ((dig g 1 (role ro) s).map (·.1)).getD []; let f0 := (b.k.f0 g).getD []
    let bd := dg "br" (zf 32 f.pid ++ pb ++ le 4 z.t0 ++ le 1 1 ++ le 1 b.k.ns ++ b.Ks.flatMap (le 2) ++ b.rules.flatMap (le 8) ++ f0 ++ zero 32)
    let b := {b with k := {b.k with bd := bd}}
    let k := {b.k with ty := zf 64 (b.Ks.zipIdx.flatMap fun (s : Nat × Nat) => dg "id" (b.tyS c s.1 ++ dg "pm" (toS (b.k.tabB s.2)))), aty := dg "ty a" (b.atS c)}
    let m := toS (x 0); let o := s!"{out}/{hex bd}"; IO.FS.createDirAll o
    IO.FS.writeBinFile (o ++ "/m") (pack (m.take 176 ++ bd ++ k.ty ++ k.aty ++ ((k.fdOf (.raw f0)).eval g).getD [] ++ m.drop 336))
    for (n, i) in ["tabs", "full0", "pair0", "full1", "pair1"].zipIdx 1 do IO.FS.writeBinFile s!"{o}/{n}" (x i)
    head := head.replace (hex z.bd) (hex bd); pb := bd
  IO.FS.writeFile (out ++ "/empty.ch") (head ++ "\n")
