-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.All`.
import MoulinMajority.Adaptive.Static.Proof.Packed.AlgKron
import MoulinMajority.Adaptive.Static.Proof.Packed.ProgTop
import MoulinMajority.Adaptive.Static.Proof.Programs.BatchAll
import MoulinMajority.Adaptive.Static.Proof.Programs.MakeTop
import MoulinMajority.Adaptive.Static.Proof.Programs.Planned
import MoulinMajority.Adaptive.Static.Proof.Programs.Programs
import MoulinMajority.Adaptive.Static.Proof.Programs.Solve
import MoulinMajority.Adaptive.Static.Proof.Programs.Traced
open MoulinMajority.Adaptive.Packed
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive

theorem planned : Planned := planned_of shapeMake Prog.shapeBatch
theorem programs : ProgramLaws :=
  programs_of (programsMake solves lawSolved traced) (Prog.programsBatch solves lawSolved traced)
    (Prog.programs sizes shapes kinds kron)
end MoulinMajority.Adaptive
