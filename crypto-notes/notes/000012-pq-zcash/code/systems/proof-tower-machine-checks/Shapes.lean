import Advice.Common
/-! shapes IMAGE : prints TowerChecks/LevelTable.lean, the shapes of the block and batch formats of this circuit file with their certificates. -/
open TowerProofs TowerProofs.ByteImages TowerProofs.ByteImages.FTwoLanes TowerProofs.SliceQuantum ReferenceVerifier Advice

def entry (f : Fmt) (c : List LvC) : String :=
  let lv := f.lv.map fun q => s!"⟨{q.fb}, {q.nco}, {q.lk}, {q.t}, {q.gq}, {q.gf}, {q.np}⟩"
  let c := c.map fun c => s!"⟨{c.X}, {c.R}, {c.nv}, {c.n}, {c.k}, {c.t}, {c.gq}, {c.gf}, {c.mn}, {c.md}, {c.a0}, {c.d}, {c.D}, {c.N}, {c.th}⟩"
  s!"⟨{f.X}, {f.LN}, {f.mf}, {lv},\n    [{",\n     ".intercalate c}]⟩"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (.userError "shapes IMAGE")
  let I := opn (← IO.FS.readBinFile file)
  let tops := (List.range' I.ns (I.nf - I.ns)).map fun i => let c := levels I (1 + i); entry (I.tl I.R.P c i).f (c.1.getLeft?.toList ++ c.2)
  let (.inr u, c) := levels I 0 | throw (.userError "the batch's first level has pins")
  IO.println "import TowerProofs.ListedLevels"
  IO.println "/-! The shapes of the tower's block and batch formats, with their certificates. Printed by code/systems/proof-tower-machine-checks/Shapes.lean. -/"
  IO.println s!"namespace Kit\ndef topShapes : List TowerProofs.Shape := [\n  {",\n  ".intercalate tops}]"
  IO.println s!"/-- with the certificates of all levels but the first -/\ndef batchShape : TowerProofs.Shape :=\n  {entry (fmtK (sec I.m 3)) c}"
  IO.println s!"def batchFirst : TowerProofs.UdC := ⟨{", ".intercalate ([u.X, u.R, u.nv, u.n, u.k, u.t, u.gq, u.gf, u.a0, u.d, u.G, u.e, u.u, u.th, u.s].map toString)}⟩\nend Kit"
