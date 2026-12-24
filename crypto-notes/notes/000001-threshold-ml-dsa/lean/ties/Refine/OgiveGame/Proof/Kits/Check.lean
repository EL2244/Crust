import Refine.OgiveGame.Proof.Kits.Fast
import Ogive.Proof.Circuit.Forms
/-! # The test that the kernel runs on both programs -/
namespace Refine.Ogive.Play.Kit
open _root_.Ogive.Wires _root_.Ogive.Ints.Kit

/-- Both programs have the same forms and layers, where the digits of N in base 32 are the layers. -/
def equal (t : Tally) (x : Outputs × Circuit) (N : ℕ) : Bool :=
  t.rands == x.2.rands && t.rands ≤ 255 && t.gates ≤ 768 &&
  t.dots.reverse.map (fun d => (d.1.map fun y => (t.form y.1, t.form y.2), d.2)) ==
    x.2.gates.zipIdx.map (fun G => (G.1.map fun p => (form p.1, form p.2), look N G.2)) &&
  t.masks.map t.form == x.1.r.map (form <| .rand ·) && t.verdicts.map t.form == x.1.b.map form &&
  x.2.gates.all (·.all fun p => fits p.1 && fits p.2) && x.1.r.all (fits <| .rand ·) && x.1.b.all fits &&
  x.2.gates.zipIdx.all fun p => look N p.2 == Gate.most (look N) p.1 + 1
theorem equal_three : equal (Fast.kit 3 6 2 ⟨0, fun _ => 0, fun _ => 0, 0, 0, [], [], []⟩).2 ((_root_.Ogive.Wires.Kit 3 6 2 thr3 alias3).run ⟨0, []⟩)
    0x6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad5ab5a6718b906311cc62e2f6ad26520c410842194a4520c418c6307b9ac5a92841cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4141cc520c4110421 := by
  decide +kernel
theorem equal_four : equal (Fast.kit 4 7 2 ⟨0, fun _ => 0, fun _ => 0, 0, 0, [], [], []⟩).2 ((_root_.Ogive.Wires.Kit 4 7 2 thr4 alias4).run ⟨0, []⟩)
    0x1bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef7bdef77bded7b5ad5ad359ce0a5290a421063120e736717b569331483104210843294a4520c418c63183dcd62d49420e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e6290620a0e629062088420882110421 := by
  decide +kernel
theorem table_three : aliasTable 3 = (thr3, alias3) := by decide +kernel
theorem table_four : aliasTable 4 = (thr4, alias4) := by decide +kernel
end Refine.Ogive.Play.Kit
