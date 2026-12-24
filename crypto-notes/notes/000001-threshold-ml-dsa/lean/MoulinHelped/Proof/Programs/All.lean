import MoulinHelped.Proof.Packed.AlgKron
import MoulinHelped.Proof.Packed.ProgTop
import MoulinHelped.Proof.Programs.BatchAll
import MoulinHelped.Proof.Programs.MakeTop
import MoulinHelped.Proof.Programs.Planned
import MoulinHelped.Proof.Programs.Programs
import MoulinHelped.Proof.Programs.Solve
import MoulinHelped.Proof.Programs.Traced
open MoulinHelped.Packed
noncomputable section
namespace MoulinHelped

theorem planned : Planned := planned_of shapeMake Prog.shapeBatch
theorem programs : ProgramLaws :=
  programs_of (programsMake solves lawSolved traced) (Prog.programsBatch solves lawSolved traced)
    (Prog.programs sizes shapes kinds kron)
end MoulinHelped
