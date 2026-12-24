import Refine.MoulinMajorityFull.Proof.CircuitPure
import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedProgLandLaterBase
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
open MoulinMajority
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool}
  {mw ms : Prog} {c c' : packed.program.Packed} {to_s to_w clear : Slice field.Fp}

  {vals : List field.Fp}
  {latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)}

abbrev msAfter (t : MoulinMajority.Task G) (seat : Bool) (to_s to_w clear : Slice field.Fp) (c : packed.program.Packed)
    (latV : alloc.vec.Vec (packed.program.Ends × Usize × Usize × Usize)) (mw ms : Prog) (vals : List field.Fp) : Prog :=
  (laterModels t seat to_s.val to_w.val clear.val (covOf c.in_transit) (laterOf latV) (mw.land (vals.map fpOf)) ms
    (laterOf latV).length).2

end Refine.MoulinMajorityFull.Packed
