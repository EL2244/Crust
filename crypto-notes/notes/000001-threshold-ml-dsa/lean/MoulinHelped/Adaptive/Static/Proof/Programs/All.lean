-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.All`.
import MoulinHelped.Adaptive.Static.Proof.Packed.AlgKron
import MoulinHelped.Adaptive.Static.Proof.Packed.ProgTop
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchAll
import MoulinHelped.Adaptive.Static.Proof.Programs.MakeTop
import MoulinHelped.Adaptive.Static.Proof.Programs.Planned
import MoulinHelped.Adaptive.Static.Proof.Programs.Programs
import MoulinHelped.Adaptive.Static.Proof.Programs.Solve
import MoulinHelped.Adaptive.Static.Proof.Programs.Traced
open MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive

theorem planned : Planned := planned_of shapeMake Prog.shapeBatch
theorem programs : ProgramLaws :=
  programs_of (programsMake solves lawSolved traced) (Prog.programsBatch solves lawSolved traced)
    (Prog.programs sizes shapes kinds kron)
end MoulinHelped.Adaptive
