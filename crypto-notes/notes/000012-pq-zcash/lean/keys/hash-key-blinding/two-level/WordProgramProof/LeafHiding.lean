import HidingJoin.LeafHidingShapes
import WordProgramProof.EndTheorem
/-! L meets the premises of the hiding theorems for a leaf (hide_img, hideL): they read Lf.Ok alone, so okE needs no further part. -/
namespace TowerProofs.SlotPrograms
open SliceQuantum CellTableRel
theorem OkS.hid {V S k R r lab} (o : OkS V S k R r lab) : let l := lfL S k.PL; ∀ j2 ≤ 24, Lf.Hid o.L j2 (mkMin j2 (np l.nl.cb l.nl.NI) l.nl.ZN l.nl.t (8 * l.nl.CX)) ∧ Lf.Hid o.L j2 (mkAll l.nl.ZN (8 * l.nl.CX)) := fun _ => Lf.hid _
#print axioms OkS.hid
end TowerProofs.SlotPrograms
