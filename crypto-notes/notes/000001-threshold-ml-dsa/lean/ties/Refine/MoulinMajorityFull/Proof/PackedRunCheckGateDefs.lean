import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.CheckField
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.FieldWide
import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.Round
import Refine.MoulinMajorityFull.Proof.Slots
import Refine.MoulinMajorityFull.Proof.StreamHash
import Rust.MoulinMajorityFull.Types.PackedCheck
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Model.PackedSteps
import MoulinMajority.Proof.Packed.SizeForms
open MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std moulin_majority_full Moulin.Proof MoulinMajority
variable {G : Setup}

structure FoldedIs (fd : packed.check.Folded) (t : MoulinMajority.Task G) (y : Course) (v : Dealt) (pt : ℕ) (keeps : Bool) : Prop where
  x : Check.Tab Check.Is4 (show alloc.vec.Vec Kp from fd.x).val ((plan t).k2 + 1) (c₃ t y v pt).x
  y' : Check.Tab Check.Is4 (show alloc.vec.Vec Kp from fd.y).val ((plan t).k2 + 1) (c₃ t y v pt).y
  kept : keeps = true → Check.Tab Check.Is4 (show alloc.vec.Vec Kp from fd.xk).val ((plan t).k2 + 1) (c₃' t y v).x ∧
    Check.Tab Check.Is4 (show alloc.vec.Vec Kp from fd.yk).val ((plan t).k2 + 1) (c₃' t y v).y ∧
    Check.Tab Check.Is4 (show alloc.vec.Vec Kp from fd.z).val 1 fun _ => (c₃' t y v).z
  plain : keeps = false → (show alloc.vec.Vec Kp from fd.z).val = []
end Refine.MoulinMajorityFull.Packed
