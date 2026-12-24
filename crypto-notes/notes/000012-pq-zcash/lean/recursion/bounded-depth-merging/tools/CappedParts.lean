import RecursiveVerifier.ClosedBlockTest
import tools.PartFile
/-! The application constraints of the seven circuits, as the statements that capOk looks for: one list of parts an id. -/
namespace Tools
open CompiledCircuits CompiledCircuits.Cfg LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.RecursiveRows.CappedTexts List
/-- the test network of the recursive design -/
def net : CompiledCircuits.Cfg := { net := 1, C := 4, lgE := 12, L := 0, lag := 511, dI := 25, room := 65536, dH := 32, maxN := 4095, pid := 0, branch := 1, one := 1, D := 0, pend := 0, own := 0, win := 2, age := 0, dv := 3, two := 0, K := 16384, dQuad := 13, m := 8, ts := 1, r := 16, d := 4, sc := 3 }
variable (c : CompiledCircuits.Cfg)
/-- n signature checks -/
def sigs (n : Nat) : List Part := (range n).flatMap fun n => let q := names (1200 + 8 * n) 8
  [rel s!"row{n}" ((rowR.moved free false).stm c.cv) (names (1100 + 4 * n) 4 ++ q), rel s!"sig{n}" c.G q]
/-- ports: the own root, then the children's -/
def parts (i : Nat) : List Part := let F := names 0 (4 + 4 * (c.ndC i).kids.length); let app := fun (R : Rel Ck) n => rel "app" (R.stm c.cv) (F ++ names 1100 (4 * n)) :: sigs c n
  if i = 1 then let s := (c.cut.R.moved free false).stm c.cv; let q := names 2000 (s.port.length - 4); let t := HiddenChild.text c.child; let y := MaskedVerifierText.walk t t.sp [] []
    [rel "file" s (F ++ q), ⟨"calls", 1, false, ⟨[], [], []⟩, [], y.1, y.2.1⟩, ⟨"pure", 2, false, HiddenChild.pureS c.child, q, [], []⟩, ⟨"whole", 3, false, c.H, q, [], []⟩]
  else if i = 2 then app (gR c.d 1 false c.os7) 2 else if i = 3 then app (mgR c.P) 0 else if i = 4 then app (rlCapR c.P c.d 1 13) 1
  else if i = 5 then app (yeR c.P 4) 0 else if i = 6 then app (myR c.P 1800) 0 else []
end Tools
