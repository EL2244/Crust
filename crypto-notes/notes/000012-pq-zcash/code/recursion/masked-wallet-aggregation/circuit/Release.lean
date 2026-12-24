import Advice.Leaf
import Advice.Child
import GradedParts
import LedgerRules.SealStandardRow
/-! release IMAGE ADVICE [PART ..] : runs the parts of Cfg.relY at stdSeal on a seal's circuit files, each on its own, and then the whole test.
ADVICE is a folder with the advice for the programs (adv.V.leaf, adv.S.leaf) and for the circuits (adv.V, adv.S). -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum CompiledCircuits Advice

def timed (name : String) (f : Unit → Bool) : IO Bool := do
  let t0 ← IO.monoMsNow
  let r ← IO.lazyPure f
  IO.println s!"{name}: {r}"
  IO.eprintln s!"{name}: {(← IO.monoMsNow) - t0} ms"
  (← IO.getStdout).flush
  pure r

def main (args : List String) : IO UInt32 := do
  let file :: dir :: want := args | throw (.userError "release IMAGE ADVICE [PART ..]")
  let m ← IO.FS.readBinFile file
  let I := opn m
  let c := Cfg.stdSeal
  let v := Leaf.lane (I.kx 0).P (I.shpX 0) (sec m 7) (← readAdv dir "V.leaf")
  let s := Leaf.lane (I.kx 1).P (I.shpX 1) (sec m 18) (← readAdv dir "S.leaf")
  let f := fun (j : ℕ) => if j = 0 then v.1 else s.1
  let aL := fun (j : ℕ) => if j = 0 then v.2 else s.2
  let x ← GradedParts.advice c dir true
  let h ← Child.advice c m dir x
  let d : CompiledCircuits.AdC := ⟨x.p, x.p', x.L, x.L', x.gh, h.g, x.gs, x.x, x.x', h.μ⟩
  let names := ["lift", "count"] ++ (["V", "S"].flatMap fun (j : String) => ["c2", "c3", "c4", "c5"].map fun (k : String) => j ++ "." ++ k) ++ ["t2", "u3"] ++ (List.range I.nf).map fun i => s!"format{i}"
  let parts : List (String × (Unit → Bool)) := names.zip (I.partsX I.crt aL (I.tX f)) ++
    [("hdSeal", fun (_ : Unit) => I.hdSeal), ("disjSeal", fun _ => I.disjSeal), ("margins", fun _ => Cfg.marginsX I), ("headQ", fun _ => c.headQ m),
     ("checkS", fun _ => c.checkS (sec m 17) (sec m 18) d.p' d.L' d.gs d.a'), ("checkCWide", fun _ => c.checkCWide (sec m 6) (sec m 7) d.p d.L d.g d.a d.μ d.e),
     ("relY", fun _ => c.relY d m f I.crt aL I.fd)]
  let mut ok := true
  for x in parts do
    if want.isEmpty || want.contains x.1 then ok := (← timed x.1 x.2) && ok
  IO.Process.exit (if ok then 0 else 1)
